module

public import VerifiedGarbage.Proof.Framework.X86_64.RegFree
public import VerifiedGarbage.Proof.Framework.X86_64.FramedRun
public import VerifiedGarbage.Proof.Framework.X86_64.Framed
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubPaths
public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.UpperLock
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Scratch
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch

/-!
# Frame records in the functions a function calls (x86-64)

`recordCalls d c` (`Impl/Frame/X86_64.lean`) gives each function `c` calls
that calls another and is `plain` (opens no frame, names neither `rsp` nor
`rbp`) a frame record of 8 bytes, `framedP`. Run with the records, such a
function runs 8 bytes lower for each of them, and so do the functions it
calls; nothing else changes, but for the bytes below the stack pointer: the
records, and return addresses stored elsewhere. The proof follows the code
without the records (the source) and builds the run of the code with them
(the target), from states that agree but for those bytes, which the source
finds as a ghost `α` says, and for the unknowns, which it is given so that it
ends with the bytes its caller expects (`Sim₀` at the code's own level,
`SimP` in the records' functions).
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Frame.X86_64
open VG.X86_64.Scrub (execBlock_unknowns branch_ne call_callEntry_rsp push_rsp_addrs push_unknowns)

/-! ## Bytes below the stack pointer the code finds otherwise -/

/-- Bytes that hold something else. -/
abbrev Ghost := Addr → Option (BitVec 8)

/-- `m`, with the bytes `α` says. -/
def ov (α : Ghost) (m : Mem) : Mem := fun x => (α x).getD (m x)

/-- `α` says bytes from `lo` to below `p` only. -/
def Supp (lo : Nat) (p : Addr) (α : Ghost) : Prop := ∀ x, α x ≠ none → lo ≤ x.toNat ∧ x.toNat < p.toNat

/-- No region `s` permits holds a byte from `lo` to below `p`. -/
def Clr (lo : Nat) (p : Addr) (s : State) : Prop :=
  ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ (lo ≤ x.toNat ∧ x.toNat < p.toNat)

theorem ov_none (m : Mem) : ov (fun _ => none) m = m := rfl

theorem ov_eq {α : Ghost} {m : Mem} {x : Addr} (h : α x = none) : ov α m x = m x := by
  simp only [ov, h, Option.getD_none]

theorem ov_read {α : Ghost} {m : Mem} {a : Addr} {n : Nat}
    (h : ∀ x, (x - a).toNat < n → α x = none) : (ov α m).read a n = m.read a n := by
  refine Mem.read_congr fun i hi => ov_eq (h _ ?_)
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem Supp.none {lo : Nat} {p : Addr} {α : Ghost} (h : Supp lo p α) {x : Addr} (hx : p.toNat ≤ x.toNat) :
    α x = none := by
  by_contra hn
  exact absurd (h x hn).2 (Nat.not_lt.mpr hx)

theorem Supp.none_lo {lo : Nat} {p : Addr} {α : Ghost} (h : Supp lo p α) {x : Addr} (hx : x.toNat < lo) :
    α x = Option.none := by
  by_contra hn
  exact absurd (h x hn).1 (Nat.not_le.mpr hx)

theorem Clr.congr {lo : Nat} {p : Addr} {s s' : State} (h : Clr lo p s) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr) :
    Clr lo p s' := by
  unfold Clr; rw [hr, hw]; exact h

theorem Clr.mono {lo lo' : Nat} {p p' : Addr} {s : State} (h : Clr lo p s) (hl : lo ≤ lo') (hp : p'.toNat ≤ p.toNat) :
    Clr lo' p' s := fun r hr x hx hx' => h r hr x hx ⟨by omega, by omega⟩

/-- `s` with the bytes `α` says and other unknowns. -/
def State.gh (s : State) (α : Ghost) (U : Nat → BitVec 64) : State := { s with mem := ov α s.mem, unknowns := U }

/-- The words the unknowns are to be where a frame of `n` bytes at `a` is
released, for the bytes `β` says to end up as it says, and the others as `W`
says. -/
def mixU (β : Ghost) (a : Addr) (n : Nat) (W V : Nat → BitVec 64) : Nat → BitVec 64 := fun j =>
  if j < n / 4 then
    if j % 2 = 0 then Mem.read (fun x => if (β x).isSome then 1
      else (W (2 * ((x - a).toNat / 8))).extractLsb' (8 * ((x - a).toNat % 8)) 8) (a + BitVec.ofNat 64 (8 * (j / 2))) 8
    else Mem.read (fun x => (β x).getD
      ((W (2 * ((x - a).toNat / 8) + 1)).extractLsb' (8 * ((x - a).toNat % 8)) 8)) (a + BitVec.ofNat 64 (8 * (j / 2))) 8
  else V (j - n / 4)

theorem mixU_tail (β : Ghost) (a : Addr) (n : Nat) (W V : Nat → BitVec 64) :
    (fun m => mixU β a n W V (m + n / 4)) = V := by
  funext m
  simp only [mixU, show ¬ (m + n / 4 < n / 4) by omega, ite_false, Nat.add_sub_cancel]

/-- `β` below `a`. -/
def Ghost.below (β : Ghost) (a : Addr) : Ghost := fun x => if x.toNat < a.toNat then β x else none

theorem Ghost.below_none {β : Ghost} {a x : Addr} (h : a.toNat ≤ x.toNat) : β.below a x = none :=
  ite_eq_right (Nat.not_lt.mpr h)

theorem lose_mix {β : Ghost} {m : Mem} {a : Addr} {n : Nat} {W V : Nat → BitVec 64} (hn : n % 8 = 0)
    (ha : a.toNat + n < 2 ^ 64) (hβ : ∀ x, β x ≠ none → x.toNat < a.toNat + n) :
    lose (ov (β.below a) m) a n (mixU β a n W V) = ov β (lose m a n W) := by
  funext x
  simp only [lose]
  by_cases hx : (x - a).toNat < n
  · have hax : ¬ x.toNat < a.toNat := by bv_omega
    have hq : 2 * ((x - a).toNat / 8) + 1 < n / 4 := by omega
    have he : a + BitVec.ofNat 64 (8 * ((x - a).toNat / 8)) + BitVec.ofNat 64 ((x - a).toNat % 8) = x := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have h8 : (x - a).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [hx, ite_true, mixU, Nat.lt_of_succ_lt hq, hq, Nat.mul_mod_right,
      show (2 * ((x - a).toNat / 8) + 1) % 2 = 1 by omega, Nat.one_ne_zero, ite_false,
      Nat.mul_div_cancel_left _ (show 0 < 2 by decide),
      show (2 * ((x - a).toNat / 8) + 1) / 2 = (x - a).toNat / 8 by omega]
    rw [Mem.extractLsb'_read _ _ h8, Mem.extractLsb'_read _ _ h8, he]
    simp only [ov, Ghost.below, hax, ite_false, Option.getD_none]
    cases e : β x with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none, lose, hx, ite_true]
    | some b =>
      simp only [Option.isSome_some, ite_true, Option.getD_some]
      exact ite_eq_right (by decide)
  · simp only [hx, ite_false, ov, Ghost.below]
    by_cases h : x.toNat < a.toNat
    · simp only [h, ite_true, lose, hx, ite_false]
    · have : β x = none := by
        by_contra hb
        have := hβ x hb
        exact hx (by bv_omega)
      simp only [h, ite_false, this, lose, hx]

/-- `mixU`'s unknowns leave in a frame the bytes `β` says. -/
theorem lose_mix_some {β : Ghost} {a : Addr} {n : Nat} {W V : Nat → BitVec 64} (hn : n % 8 = 0)
    (ha : a.toNat + n < 2 ^ 64) (hβ : ∀ x, β x ≠ none → x.toNat < a.toNat + n) (m : Mem) {x : Addr} (hx : (x - a).toNat < n)
    (hx' : β x ≠ none) : lose m a n (mixU β a n W V) x = (β x).getD 0 := by
  have h := congrFun (lose_mix (m := m) (W := W) (V := V) hn ha hβ) x
  have h₁ : ov (β.below a) m x = m x := ov_eq (Ghost.below_none (by bv_omega))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hx'
  simp only [ov, hb, Option.getD_some] at h ⊢
  rw [← h]
  simp only [lose, hx, ite_true]
  split
  · exact h₁.symm
  · rfl

/-! ## Blocks run with the ghost -/

/-- The bytes from `lo` to below `p`. -/
def strip (lo : Nat) (p : Addr) : Region := ⟨BitVec.ofNat 64 lo, p.toNat - lo⟩

theorem strip_contains {lo : Nat} {p x : Addr} (hlo : lo ≤ p.toNat) :
    (strip lo p).Contains x 1 ↔ lo ≤ x.toNat ∧ x.toNat < p.toNat := by
  have hp := p.isLt
  simp only [strip, Region.Contains]
  bv_omega

theorem Clr.clear {lo : Nat} {p : Addr} {s : State} (h : Clr lo p s) (hlo : lo ≤ p.toNat) : Clear (strip lo p) s :=
  fun r hr x hx hx' => h r hr x hx ((strip_contains hlo).mp hx')

theorem gh_patch {lo : Nat} {p : Addr} {α : Ghost} (hα : Supp lo p α) (hlo : lo ≤ p.toNat) (s : State) (U : Nat → BitVec 64) :
    s.gh α U = s.patch (strip lo p) (ov α s.mem) U := by
  simp only [State.gh, State.patch]
  congr 1
  funext x
  simp only [overlay]
  split
  · rfl
  · rename_i hx
    exact ov_eq (by
      by_contra hn
      exact hx ((strip_contains hlo).mpr (hα x hn)))

/-- A block runs from `s` with the bytes `α` says, apart from the regions it
accesses, as from `s`. -/
theorem execBlock_gh {lo : Nat} {p : Addr} {α : Ghost} (hα : Supp lo p α) (hlo : lo ≤ p.toNat) {s : State}
    (hc : Clr lo p s) (is : List Instr) (U : Nat → BitVec 64) :
    execBlock isa is (s.gh α U) = (execBlock isa is s).map fun q => (q.1.gh α U, q.2) := by
  rw [gh_patch hα hlo, execBlock_F (H := strip lo p) (F := State.patch (strip lo p) (ov α s.mem) U)
    (fun i _ s hs => ⟨exec_patch hs i, fun _ => addrs_patch hs⟩) (hc.clear hlo)]
  cases h : execBlock isa is s with
  | none => rfl
  | some q =>
    obtain ⟨s₁, t⟩ := q
    obtain ⟨-, hw, hf⟩ := execBlock_regions h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [gh_patch hα hlo s₁ U]
    simp only [State.patch]
    congr 1
    funext x
    simp only [overlay]
    split
    · rename_i hx
      simp only [ov]
      rw [hf x fun r hr hr' => hc r (List.mem_append_right _ hr) x hr' ((strip_contains hlo).mp hx)]
    · rfl

/-! ## The state of the code without the records -/

/-- `τ` as the code without frame records has it: with the stack pointer `p`,
the frame pointer `g`, the bytes `α` says and other unknowns. -/
def State.src (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) : State :=
  ((τ.gh α U).setReg .rsp p).setReg .rbp g

theorem src_gpr (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) (r : Reg) :
    (τ.src p g α U).gpr r = if r = .rbp then g else if r = .rsp then p else τ.gpr r := rfl

@[simp] theorem src_rd (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    (τ.src p g α U).rd = τ.rd := rfl
@[simp] theorem src_wr (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    (τ.src p g α U).wr = τ.wr := rfl
@[simp] theorem src_mem (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    (τ.src p g α U).mem = ov α τ.mem := rfl
@[simp] theorem src_unknowns (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    (τ.src p g α U).unknowns = U := rfl
@[simp] theorem src_syms (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    (τ.src p g α U).syms = τ.syms := rfl

/-- States that agree on what `State.src` keeps. -/
theorem eq_src {σ τ : State} {p g : BitVec 64} {α : Ghost} {U : Nat → BitVec 64} (h₁ : σ.gpr .rsp = p) (h₂ : σ.gpr .rbp = g)
    (h₃ : σ.unknowns = U) (h₄ : σ.mem = ov α τ.mem) (h₅ : ∀ r, r ≠ .rsp → r ≠ .rbp → σ.gpr r = τ.gpr r)
    (h₆ : { σ with gpr := τ.gpr, mem := τ.mem, unknowns := τ.unknowns } = τ) : σ = τ.src p g α U := by
  have : σ.gpr = fun r => if r = .rbp then g else if r = .rsp then p else τ.gpr r := by
    funext r
    by_cases hb : r = .rbp
    · rw [ite_eq_left hb, hb, h₂]
    · rw [ite_eq_right hb]
      by_cases hs : r = .rsp
      · rw [ite_eq_left hs, hs, h₁]
      · rw [ite_eq_right hs, h₅ r hs hb]
  rw [← h₆]
  simp only [State.src, State.gh, State.setReg]
  rw [← h₄, ← h₃]
  cases σ
  simp only at this ⊢
  rw [this]

/-- `State.gh` as a `State.patch` of every byte. -/
theorem gh_full (s : State) (α : Ghost) (U : Nat → BitVec 64) :
    s.gh α U = s.patch ⟨0, 2 ^ 64⟩ (ov α s.mem) U := by
  simp only [State.gh, State.patch]
  congr 1
  funext x
  have := x.isLt
  simp only [overlay, Region.Contains]
  rw [ite_eq_left (by bv_omega)]

theorem setReg_gh (s : State) (α : Ghost) (U : Nat → BitVec 64) (r : Reg) (x : BitVec 64) :
    (s.gh α U).setReg r x = (s.setReg r x).gh α U := rfl

/-- A block that names neither `rsp` nor `rbp` runs from `τ.src` as from `τ`. -/
theorem execBlock_src {lo : Nat} {p g : BitVec 64} {α : Ghost} (hα : Supp lo p α) (hlo : lo ≤ p.toNat) {τ : State}
    (hc : Clr lo p τ) {is : List Instr} (hi : ∀ i ∈ is, plainI i = true) (U : Nat → BitVec 64) :
    execBlock isa is (τ.src p g α U) = (execBlock isa is τ).map fun q => (q.1.src p g α U, q.2) := by
  have hq : ∀ {q : Reg}, q = .rsp ∨ q = .rbp → ∀ (x : BitVec 64), (∀ i ∈ is, i.regFree q = true) →
      ∀ s : State, execBlock isa is (s.setReg q x) = (execBlock isa is s).map fun r => (r.1.setReg q x, r.2) :=
    by
      intro q hq x h s
      refine execBlock_F (H := ⟨0, 0⟩) (F := fun s => s.setReg q x) (fun i hi s _ => ⟨exec_setQ hq (h i hi),
        fun _ _ => addrs_setQ (h i hi)⟩) (s := s) (fun _ _ _ _ h => by simp [Region.Contains] at h)
  have h₁ : ∀ i ∈ is, i.regFree .rsp = true := fun i h => by
    have := hi i h; simp only [plainI, Bool.and_eq_true] at this; exact this.1
  have h₂ : ∀ i ∈ is, i.regFree .rbp = true := fun i h => by
    have := hi i h; simp only [plainI, Bool.and_eq_true] at this; exact this.2
  rw [State.src, hq (.inr rfl) g h₂, hq (.inl rfl) p h₁, execBlock_gh hα hlo hc]
  cases execBlock isa is τ with
  | none => rfl
  | some q => rfl

theorem addrs_src {p g : BitVec 64} {α : Ghost} {i : Instr} (hi : plainI i = true) (τ : State) (U : Nat → BitVec 64) :
    addrs i (τ.src p g α U) = addrs i τ := by
  simp only [plainI, Bool.and_eq_true] at hi
  rw [State.src, addrs_setQ hi.2, addrs_setQ hi.1, gh_full]
  exact addrs_patch_of (by cases i <;> first | rfl | cases hi.1)

/-! ## Code with frame records in the functions it calls -/

/-- `c'` is `c` with some of the functions called that are `plain` in a frame
that holds their frame record. -/
inductive Recs : Prog isa → Prog isa → Prop
  | block (is) : Recs (.block is) (.block is)
  | seq {a a' b b'} : Recs a a' → Recs b b' → Recs (.seq a b) (.seq a' b')
  | ite {c t t' e e'} : Recs t t' → Recs e e' → Recs (.ite c t e) (.ite c t' e')
  | loop {b b' c} : Recs b b' → Recs (.loop b c) (.loop b' c)
  | call {n b b'} : Recs b b' → Recs (.call n b) (.call n b')
  | callRec {n b b'} : plain b = true → Recs b b' → Recs (.call n b) (.call n (framedP b'))
  | frame {i b b' k} : Recs b b' → Recs (.frame i b k) (.frame i b' k)
  | icall {i n b b' x x'} : Recs b b' → Recs x x' → Recs (.icall i n b x) (.icall i n b' x')
  | icallRec {i n b b' x x'} : plain b = true → Recs b b' → Recs x x' →
      Recs (.icall i n b x) (.icall i n (framedP b') x')

theorem Recs.refl : ∀ c : Prog isa, Recs c c
  | .block _ => .block _
  | .seq a b => .seq (Recs.refl a) (Recs.refl b)
  | .ite _ t e => .ite (Recs.refl t) (Recs.refl e)
  | .loop b _ => .loop (Recs.refl b)
  | .call _ b => .call (Recs.refl b)
  | .frame _ b _ => .frame (Recs.refl b)
  | .icall _ _ b x => .icall (Recs.refl b) (Recs.refl x)

theorem recordWith_recs {f : Prog isa → Prog isa} (hf : ∀ b, plain b = true → Recs b (f b)) (skip : List String) :
    ∀ c, Recs c (recordWith f skip c)
  | .block _ => .block _
  | .seq a b => .seq (recordWith_recs hf skip a) (recordWith_recs hf skip b)
  | .ite _ t e => .ite (recordWith_recs hf skip t) (recordWith_recs hf skip e)
  | .loop b _ => .loop (recordWith_recs hf skip b)
  | .frame _ b _ => .frame (recordWith_recs hf skip b)
  | .call n b => by
    simp only [recordWith]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact .callRec h.1.2 (hf b h.1.2)
    · exact .call (recordWith_recs hf skip b)
  | .icall _ n b x => by
    simp only [recordWith]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact .icallRec h.1.2 (hf b h.1.2) (recordWith_recs hf skip x)
    · exact .icall (recordWith_recs hf skip b) (recordWith_recs hf skip x)

theorem recordCalls_recs (skip : List String) : ∀ (d : Nat) (c : Prog isa), Recs c (recordCalls d c skip)
  | 0, c => Recs.refl c
  | d + 1, c => recordWith_recs (fun b _ => recordCalls_recs skip d b) skip c

/-- `framedP c` names `rsp` only as its frame's push and pop do, and as
`mov rbp, rsp`. -/
theorem framedP_spSafe {c : Prog isa} (h : SpSafe c) : SpSafe (framedP c) := by
  intro i hi
  simp only [framedP, instrs] at hi
  simp at hi
  rcases hi with rfl | rfl | hi | rfl
  · rfl
  · rfl
  · exact h i hi
  · rfl

theorem Recs.spSafe {c c' : Prog isa} (h : Recs c c') (hs : SpSafe c) : SpSafe c' := by
  induction h with
  | block => exact hs
  | seq _ _ ih₁ ih₂ =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact ih₁ (fun j hj => hs j (List.mem_append_left _ hj)) i hi
    · exact ih₂ (fun j hj => hs j (List.mem_append_right _ hj)) i hi
  | ite _ _ ih₁ ih₂ =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact ih₁ (fun j hj => hs j (List.mem_append_left _ hj)) i hi
    · exact ih₂ (fun j hj => hs j (List.mem_append_right _ hj)) i hi
  | loop _ ih => exact ih hs
  | call _ ih => exact ih hs
  | callRec _ _ ih => exact framedP_spSafe (ih hs)
  | frame _ ih =>
    intro i hi
    simp only [instrs] at hi
    simp at hi
    rcases hi with rfl | hi | rfl
    · exact hs _ (by simp [instrs])
    · exact ih (fun j hj => hs j (by simp [instrs, hj])) i hi
    · exact hs _ (by simp [instrs])
  | icall _ _ ih₁ ih₂ =>
    intro i hi
    simp only [instrs, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hi) | hi
    · exact hs _ (by simp [instrs])
    · exact ih₁ (fun j hj => hs j (by simp [instrs, hj])) i hi
    · exact ih₂ (fun j hj => hs j (by simp [instrs, hj])) i hi
  | icallRec _ _ _ ih₁ ih₂ =>
    intro i hi
    simp only [instrs, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hi) | hi
    · exact hs _ (by simp [instrs])
    · exact framedP_spSafe (ih₁ (fun j hj => hs j (by simp [instrs, hj]))) i hi
    · exact ih₂ (fun j hj => hs j (by simp [instrs, hj])) i hi

theorem depth_framedP (c : Prog isa) : (framedP c).x86_64Depth = c.x86_64Depth + 8 := by
  simp only [framedP, Code.x86_64Depth, Instr.frameBytes, List.length_singleton]
  omega

/-! ## What the runs say -/

/-- `β` says every byte from `a` to below `p`, between the stack pointers of
the code with and without the records: what the code without them stores
there, its return addresses, the other's never does. -/
def Tot (a p : Addr) (β : Ghost) : Prop := ∀ x : Addr, a.toNat ≤ x.toNat → x.toNat < p.toNat → β x ≠ none

/-- What the runs of `plain` code `c` from `σ₀`'s stack pointer with the trace
`t` say of `c'`, in the function of a record: from the stack pointer `a`,
below `σ₀`'s, with room above `lo` for its calls, it has one trace `t'`, and
uses `k` unknowns; and for unknowns `W`, there are unknowns and bytes below
the stack pointer with which `c` runs as `c'` does with `W`, but for the
bytes `β` and the unknowns `V` that it is to end with. -/
def SimP (c c' : Prog isa) (σ₀ : State) (t : List Leak) : Prop :=
  ∀ (lo : Nat) (a : Addr), lo + c'.x86_64Depth ≤ a.toNat → a.toNat + 8 ≤ (σ₀.gpr .rsp).toNat →
    ∃ t' k, ∀ (f g : BitVec 64) (W V : Nat → BitVec 64) (β : Ghost), Supp lo (σ₀.gpr .rsp) β → Tot a (σ₀.gpr .rsp) β →
      ∃ U α, Supp lo (σ₀.gpr .rsp) α ∧ Tot a (σ₀.gpr .rsp) α ∧ ∀ τ σ', τ.gpr .rsp = a → τ.gpr .rbp = f →
        τ.unknowns = W → Clr lo (σ₀.gpr .rsp) τ → (∀ n ∈ UpperLock.inames c, σ₀.syms n = τ.syms n) →
        Exec isa c (τ.src (σ₀.gpr .rsp) g α U) t σ' →
        ∃ τ', Exec isa c' τ t' τ' ∧ σ' = τ'.src (σ₀.gpr .rsp) g β V ∧ τ'.unknowns = (fun m => W (m + k)) ∧
          τ'.gpr .rbp = f ∧ τ'.gpr .rsp = a

/-- The same at the code's own level: from `σ₀`'s stack pointer. -/
def Sim₀ (c c' : Prog isa) (σ₀ : State) (t : List Leak) : Prop :=
  ∀ lo : Nat, lo + c'.x86_64Depth ≤ (σ₀.gpr .rsp).toNat →
    ∃ t' k, ∀ (f : BitVec 64) (W V : Nat → BitVec 64) (β : Ghost), Supp lo (σ₀.gpr .rsp) β →
      ∃ U α, Supp lo (σ₀.gpr .rsp) α ∧ ∀ τ σ', τ.gpr .rsp = σ₀.gpr .rsp → τ.gpr .rbp = f → τ.unknowns = W →
        Clr lo (σ₀.gpr .rsp) τ →
        (∀ n ∈ UpperLock.inames c, σ₀.syms n = τ.syms n) → Exec isa c (τ.gh α U) t σ' →
        ∃ τ', Exec isa c' τ t' τ' ∧ σ' = τ'.gh β V ∧ τ'.unknowns = (fun m => W (m + k))

/-- Two runs of code from the same stack pointer, whose functions called
indirectly have the same addresses, one of whose traces is a prefix of the
other's continued, have the same trace (`Exec.unknowns_agree`, whatever their
unknowns). -/
theorem Exec.trace_prefix {c : Prog isa} {s₁ s₁' : State} {t₁ : List Leak} (e₁ : Exec isa c s₁ t₁ s₁') :
    ∀ {s₂ s₂' : State} {t₂ : List Leak} (r₁ r₂ : List Leak), Exec isa c s₂ t₂ s₂' → SpSafe c →
      (∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) → s₁.gpr .rsp = s₂.gpr .rsp →
      t₁ ++ r₁ = t₂ ++ r₂ → t₁ = t₂ := by
  induction e₁ with
  | block h₁ =>
    intro _ _ _ r₁ r₂ e₂ hc _ hsp ht
    cases e₂ with
    | block h₂ =>
      exact (List.append_inj ht (execBlock_unknowns h₁ h₂).1).1
  | seq x₁ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hc hf hsp ht
    simp only [UpperLock.inames, List.mem_append] at hf
    cases e₂ with
    | seq a₂ b₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      have hc₁ : SpSafe _ := fun i hi => hc i (List.mem_append_left _ hi)
      have hc₂ : SpSafe _ := fun i hi => hc i (List.mem_append_right _ hi)
      obtain rfl := ih₁ _ _ a₂ hc₁ (fun n hn => hf n (.inl hn)) hsp ht
      obtain rfl := ih₂ _ _ b₂ hc₂ (fun n hn => by rw [Exec.syms x₁, Exec.syms a₂]; exact hf n (.inr hn))
        (by rw [Exec.rsp hc₁ x₁, Exec.rsp hc₁ a₂, hsp]) (List.append_cancel_left ht)
      rfl
  | iteT _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hc hf hsp ht
    simp only [UpperLock.inames, List.mem_append] at hf
    cases e₂ with
    | iteT _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain rfl := ih _ _ a₂ (fun i hi => hc i (List.mem_append_left _ hi)) (fun n hn => hf n (.inl hn)) hsp ht
      rfl
    | iteF _ _ => exact absurd ht branch_ne
  | iteF _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hc hf hsp ht
    simp only [UpperLock.inames, List.mem_append] at hf
    cases e₂ with
    | iteT _ _ => exact absurd ht.symm branch_ne
    | iteF _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain rfl := ih _ _ a₂ (fun i hi => hc i (List.mem_append_right _ hi)) (fun n hn => hf n (.inr hn)) hsp ht
      rfl
  | loopExit _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hc hf hsp ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih ([.branch false] ++ r₁) ([.branch false] ++ r₂) b₂ hc hf hsp ht
      rfl
    | loopNext b₂ _ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih _ _ b₂ hc hf hsp ht
      exact absurd (List.append_cancel_left ht).symm branch_ne
  | @loopNext body _ _ _ _ _ _ x₁ _ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hc hf hsp ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih₁ _ _ b₂ hc hf hsp ht
      exact absurd (List.append_cancel_left ht) branch_ne
    | loopNext b₂ _ n₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain rfl := ih₁ _ _ b₂ hc hf hsp ht
      have ht' := List.append_cancel_left ht
      simp only [List.cons_append, List.cons.injEq, true_and] at ht'
      obtain rfl := ih₂ _ _ n₂ hc (fun n hn => by rw [Exec.syms x₁, Exec.syms b₂]; exact hf n hn)
        (by rw [Exec.rsp (c := body) hc x₁, Exec.rsp (c := body) hc b₂, hsp]) ht'
      rfl
  | @call _ _ s₀ _ s₂ _ _ hc₁ _ hr ih =>
    intro s₀' _ _ r₁ r₂ e₂ hc hf hsp ht
    cases e₂ with
    | @call _ _ _ _ s₂' _ _ hc₂ b₂ hr₂ =>
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ht
      have hl : (List.map Leak.addr (isa.callAddrs s₀)).length =
          (List.map Leak.addr (isa.callAddrs s₀')).length := by
        simp only [List.length_map]; rfl
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      obtain rfl := ih _ _ b₂ hc (fun n hn => by
        rw [UpperLock.call_syms hc₁, UpperLock.call_syms hc₂]; exact hf n hn)
        (by rw [call_callEntry_rsp hc₁, call_callEntry_rsp hc₂, hsp]) ht'
      have hl' : (List.map Leak.addr (isa.retAddrs s₂)).length =
          (List.map Leak.addr (isa.retAddrs s₂')).length := by
        simp only [List.length_map]; rfl
      have h₃ := (List.append_inj (List.append_cancel_left ht') hl').1
      rw [h₀, h₃]
  | @frame i j _ s₀ _ s₂ _ _ hp _ hq ih =>
    intro s₀' _ _ r₁ r₂ e₂ hc hf hsp ht
    cases e₂ with
    | @frame _ _ _ _ _ s₂' _ _ hp₂ b₂ hq₂ =>
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map]; exact addrs_length i s₀ s₀'
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      have hsp₁ := push_rsp_addrs hp hp₂ hsp h₀
      obtain rfl := ih _ _ b₂ (fun x hx => hc x (by simp [instrs, hx]))
        (fun n hn => by rw [push_syms hp, push_syms hp₂]; exact hf n hn) hsp₁ ht'
      have hl' : (List.map Leak.addr (isa.addrs j s₂)).length = (List.map Leak.addr (isa.addrs j s₂')).length := by
        simp only [List.length_map]; exact addrs_length j s₂ s₂'
      have h₃ := (List.append_inj (List.append_cancel_left ht') hl').1
      rw [h₀, h₃]
  | @icall i _ _ _ s₀ _ s₂ _ _ hi₁ hc₁ _ hr₁ ih =>
    intro s₀' _ _ r₁ r₂ e₂ hc hf hsp ht
    have hn := hf _ (List.mem_cons_self ..)
    cases e₂ with
    | @icall _ _ _ _ _ _ s₂' _ _ hi₂ hc₂ x₂ hr₂ =>
      simp only [List.append_assoc, List.cons_append] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map]; exact addrs_length i s₀ s₀'
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      simp only [List.cons.injEq] at ht'
      obtain ⟨ha, ht'⟩ := ht'
      have hl₂ : (List.map Leak.addr (isa.callAddrs s₀)).length =
          (List.map Leak.addr (isa.callAddrs s₀')).length := by
        simp only [List.length_map]; rfl
      obtain ⟨h₁, ht''⟩ := List.append_inj ht' hl₂
      obtain rfl := ih _ _ x₂ (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_left _ hi)))
        (fun m hm => by
        rw [UpperLock.call_syms hc₁, UpperLock.call_syms hc₂]; exact hf m (by simp [UpperLock.inames, hm]))
        (by rw [call_callEntry_rsp hc₁, call_callEntry_rsp hc₂, hsp]) ht''
      have hl' : (List.map Leak.addr (isa.retAddrs s₂)).length =
          (List.map Leak.addr (isa.retAddrs s₂')).length := by
        simp only [List.length_map]; rfl
      have h₃ := (List.append_inj (List.append_cancel_left ht'') hl').1
      rw [h₀, ha, h₁, h₃]
    | icallNext hi₂ hne₂ x₂ =>
      exfalso
      obtain ⟨a₂, rest, hi₂', ht₂⟩ := UpperLock.icall_trace x₂
      rw [hi₂] at hi₂'; cases hi₂'
      rw [ht₂] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₂
      rw [← ht.1, hn]
  | icallNext hi₁ hne₁ x₁ ih =>
    intro _ _ _ r₁ r₂ e₂ hc hf hsp ht
    cases e₂ with
    | icallNext hi₂ hne₂ x₂ =>
      exact ih _ _ x₂ (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_right _ hi)))
        (fun m hm => hf m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) hsp ht
    | icall hi₂ hc₂ x₂ hr₂ =>
      exfalso
      obtain ⟨a₁, rest, hi₁', ht₁⟩ := UpperLock.icall_trace x₁
      rw [hi₁] at hi₁'; cases hi₁'
      rw [ht₁] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₁
      rw [ht.1]; exact (hf _ (List.mem_cons_self ..)).symm


/-! ## Blocks, sequences, branches and loops -/

theorem exec_keepQ {q : Reg} (hq : q = .rsp ∨ q = .rbp) {i : Instr} (hi : i.regFree q = true) {s s' : State}
    (h : exec i s = some s') : s'.gpr q = s.gpr q := by
  have := exec_setQ (s := s) (x := s.gpr q) hq hi
  rw [setReg_self, h, Option.map_some, Option.some.injEq] at this
  rw [this]; simp only [State.setReg, ite_true]

theorem execBlock_keepQ {q : Reg} (hq : q = .rsp ∨ q = .rbp) {is : List Instr} (hi : ∀ i ∈ is, i.regFree q = true)
    {s s' : State} {t : List Leak} (h : execBlock isa is s = some (s', t)) : s'.gpr q = s.gpr q :=
  execBlock_keep (fun s : State => s.gpr q) (fun hi he => exec_keepQ hq hi he) hi h

theorem eval_gh (c : Cond) (s : State) (α : Ghost) (U : Nat → BitVec 64) : eval c (s.gh α U) = eval c s := by
  rw [gh_full]; exact eval_patch c

theorem eval_src (c : Cond) (s : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    eval c (s.src p g α U) = eval c s := by
  rw [State.src, eval_setQ, eval_setQ, eval_gh]

@[simp] theorem gh_gpr (s : State) (α : Ghost) (U : Nat → BitVec 64) : (s.gh α U).gpr = s.gpr := rfl
@[simp] theorem gh_rd (s : State) (α : Ghost) (U : Nat → BitVec 64) : (s.gh α U).rd = s.rd := rfl
@[simp] theorem gh_wr (s : State) (α : Ghost) (U : Nat → BitVec 64) : (s.gh α U).wr = s.wr := rfl
@[simp] theorem gh_syms (s : State) (α : Ghost) (U : Nat → BitVec 64) : (s.gh α U).syms = s.syms := rfl
@[simp] theorem gh_unknowns (s : State) (α : Ghost) (U : Nat → BitVec 64) : (s.gh α U).unknowns = U := rfl

theorem execBlock_unk {is : List Instr} {s s' : State} {t : List Leak} (h : execBlock isa is s = some (s', t)) :
    s'.unknowns = s.unknowns :=
  (execBlock_unknowns h h).2.1

theorem Sim₀.block {is : List Instr} {σ₀ : State} {t : List Leak} : Sim₀ (.block is) (.block is) σ₀ t := by
  intro lo hlo
  refine ⟨t, 0, fun _ W V β hβ => ⟨V, β, hβ, fun τ σ' h₁ _ h₂ h₃ _ e => ?_⟩⟩
  cases e with
  | block h =>
    rw [execBlock_gh hβ (by simp only [Code.x86_64Depth] at hlo; omega) h₃] at h
    obtain ⟨⟨τ', t'⟩, e', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨τ', .block e', rfl, by rw [execBlock_unk e', h₂]; rfl⟩

theorem SimP.block {is : List Instr} (hi : ∀ i ∈ is, plainI i = true) {σ₀ : State} {t : List Leak} :
    SimP (.block is) (.block is) σ₀ t := by
  intro lo a hlo ha
  refine ⟨t, 0, fun f g W V β hβ hT => ⟨V, β, hβ, hT, fun τ σ' h₁ h₂ h₃ h₄ _ e => ?_⟩⟩
  have hi₁ : ∀ i ∈ is, i.regFree .rsp = true := fun i h => by
    have := hi i h; simp only [plainI, Bool.and_eq_true] at this; exact this.1
  have hi₂ : ∀ i ∈ is, i.regFree .rbp = true := fun i h => by
    have := hi i h; simp only [plainI, Bool.and_eq_true] at this; exact this.2
  cases e with
  | block h =>
    rw [execBlock_src hβ (by simp only [Code.x86_64Depth] at hlo; omega) h₄ hi] at h
    obtain ⟨⟨τ', t'⟩, e', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨τ', .block e', rfl, by rw [execBlock_unk e', h₃]; rfl, by rw [execBlock_keepQ (.inr rfl) hi₂ e', h₂],
      by rw [execBlock_keepQ (.inl rfl) hi₁ e', h₁]⟩

theorem Sim₀.seq {a a' b b' : Prog isa} {σ₀ σ₁ : State} {t₁ t₂ : List Leak} (ha : Sim₀ a a' σ₀ t₁) (hb : Sim₀ b b' σ₁ t₂)
    (e₁ : Exec isa a σ₀ t₁ σ₁) (hsa : SpSafe a) (hna : noFp a = true) : Sim₀ (.seq a b) (.seq a' b') σ₀ (t₁ ++ t₂) := by
  have hsp := Exec.rsp hsa e₁
  have hsy := Exec.syms e₁
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t₁', k₁, h₁⟩ := ha lo (by omega)
  obtain ⟨t₂', k₂, h₂⟩ := hb lo (by rw [hsp]; omega)
  rw [hsp, hsy] at h₂
  refine ⟨t₁' ++ t₂', k₁ + k₂, fun f W V β hβ => ?_⟩
  obtain ⟨U₂, α₂, hα₂, h₂⟩ := h₂ f (fun m => W (m + k₁)) V β hβ
  obtain ⟨U₁, α₁, hα₁, h₁⟩ := h₁ f W U₂ α₂ hα₂
  refine ⟨U₁, α₁, hα₁, fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : t₁ ++ t₂ = T at e
  cases e with
  | seq x y =>
    simp only [UpperLock.inames, List.mem_append] at hS
    obtain rfl := Exec.trace_prefix e₁ _ _ x hsa (fun n hn => hS n (.inl hn)) (by rw [gh_gpr, hτ]) ht
    obtain rfl := List.append_cancel_left ht
    obtain ⟨τm, x', rfl, hWm⟩ := h₁ τ _ hτ hf hW hC (fun n hn => hS n (.inl hn)) x
    have hr := Exec.rdwr x'
    obtain ⟨τ', y', rfl, hW'⟩ := h₂ τm σ' (by rw [← gh_gpr τm α₂ U₂, Exec.rsp hsa x, gh_gpr, hτ])
      (by rw [← gh_gpr τm α₂ U₂, Exec.fp hna x, gh_gpr, hf]) hWm
      (hC.congr hr.1 hr.2) (fun n hn => by rw [Exec.syms x', hS n (.inr hn)]) y
    exact ⟨τ', .seq x' y', rfl, by rw [hW']; funext m; rw [Nat.add_assoc, Nat.add_comm k₂]⟩

@[simp] theorem src_gpr_rsp (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    (τ.src p g α U).gpr .rsp = p := rfl
@[simp] theorem src_gpr_rbp (τ : State) (p g : BitVec 64) (α : Ghost) (U : Nat → BitVec 64) :
    (τ.src p g α U).gpr .rbp = g := rfl

theorem plain_seq {a b : Prog isa} (h : plain (.seq a b) = true) : plain a = true ∧ plain b = true := by
  simpa only [plain, Bool.and_eq_true] using h

theorem SimP.seq {a a' b b' : Prog isa} {σ₀ σ₁ : State} {t₁ t₂ : List Leak} (ha : SimP a a' σ₀ t₁) (hb : SimP b b' σ₁ t₂)
    (e₁ : Exec isa a σ₀ t₁ σ₁) (hsa : SpSafe a) : SimP (.seq a b) (.seq a' b') σ₀ (t₁ ++ t₂) := by
  have hsp := Exec.rsp hsa e₁
  have hsy := Exec.syms e₁
  intro lo A hlo hA
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t₁', k₁, h₁⟩ := ha lo A (by omega) hA
  obtain ⟨t₂', k₂, h₂⟩ := hb lo A (by omega) (by rw [hsp]; exact hA)
  rw [hsp, hsy] at h₂
  refine ⟨t₁' ++ t₂', k₁ + k₂, fun f g W V β hβ hT => ?_⟩
  obtain ⟨U₂, α₂, hα₂, hT₂, h₂⟩ := h₂ f g (fun m => W (m + k₁)) V β hβ hT
  obtain ⟨U₁, α₁, hα₁, hT₁, h₁⟩ := h₁ f g W U₂ α₂ hα₂ hT₂
  refine ⟨U₁, α₁, hα₁, hT₁, fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : t₁ ++ t₂ = T at e
  cases e with
  | seq x y =>
    simp only [UpperLock.inames, List.mem_append] at hS
    obtain rfl := Exec.trace_prefix e₁ _ _ x hsa (fun n hn => hS n (.inl hn)) rfl ht
    obtain rfl := List.append_cancel_left ht
    obtain ⟨τm, x', rfl, hWm, hfm, hAm⟩ := h₁ τ _ hτ hf hW hC (fun n hn => hS n (.inl hn)) x
    have hr := Exec.rdwr x'
    obtain ⟨τ', y', rfl, hW', hf', hA'⟩ := h₂ τm σ' hAm hfm hWm
      (hC.congr hr.1 hr.2) (fun n hn => by rw [Exec.syms x', hS n (.inr hn)]) y
    exact ⟨τ', .seq x' y', rfl, by rw [hW']; funext m; rw [Nat.add_assoc, Nat.add_comm k₂], hf', hA'⟩

theorem Sim₀.iteT {c : Cond} {th el th' el' : Prog isa} {σ₀ : State} {t : List Leak}
    (h : Sim₀ th th' σ₀ t) : Sim₀ (.ite c th el) (.ite c th' el') σ₀ (.branch true :: t) := by
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, h⟩ := h lo (by omega)
  refine ⟨.branch true :: t', k, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h f W V β hβ
  refine ⟨U, α, hα, fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : Leak.branch true :: t = T at e
  cases e with
  | iteT hc' x =>
    simp only [List.cons.injEq, true_and] at ht; subst ht
    simp only [UpperLock.inames, List.mem_append] at hS
    obtain ⟨τ', x', rfl, hW'⟩ := h τ σ' hτ hf hW hC (fun n hn => hS n (.inl hn)) x
    exact ⟨τ', .iteT ((eval_gh c τ α U).symm.trans hc') x', rfl, hW'⟩
  | iteF _ _ => exact absurd ht branch_ne

theorem Sim₀.iteF {c : Cond} {th el th' el' : Prog isa} {σ₀ : State} {t : List Leak}
    (h : Sim₀ el el' σ₀ t) : Sim₀ (.ite c th el) (.ite c th' el') σ₀ (.branch false :: t) := by
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, h⟩ := h lo (by omega)
  refine ⟨.branch false :: t', k, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h f W V β hβ
  refine ⟨U, α, hα, fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : Leak.branch false :: t = T at e
  cases e with
  | iteF hc' x =>
    simp only [List.cons.injEq, true_and] at ht; subst ht
    simp only [UpperLock.inames, List.mem_append] at hS
    obtain ⟨τ', x', rfl, hW'⟩ := h τ σ' hτ hf hW hC (fun n hn => hS n (.inr hn)) x
    exact ⟨τ', .iteF ((eval_gh c τ α U).symm.trans hc') x', rfl, hW'⟩
  | iteT _ _ => exact absurd ht.symm branch_ne

theorem SimP.iteT {c : Cond} {th el th' el' : Prog isa} {σ₀ : State} {t : List Leak}
    (h : SimP th th' σ₀ t) : SimP (.ite c th el) (.ite c th' el') σ₀ (.branch true :: t) := by
  intro lo A hlo hA
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, h⟩ := h lo A (by omega) hA
  refine ⟨.branch true :: t', k, fun f g W V β hβ hT => ?_⟩
  obtain ⟨U, α, hα, hT', h⟩ := h f g W V β hβ hT
  refine ⟨U, α, hα, hT', fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : Leak.branch true :: t = T at e
  cases e with
  | iteT hc' x =>
    simp only [List.cons.injEq, true_and] at ht; subst ht
    simp only [UpperLock.inames, List.mem_append] at hS
    obtain ⟨τ', x', rfl, hW', hf', hA'⟩ := h τ σ' hτ hf hW hC (fun n hn => hS n (.inl hn)) x
    exact ⟨τ', .iteT ((eval_src c τ _ g α U).symm.trans hc') x', rfl, hW', hf', hA'⟩
  | iteF _ _ => exact absurd ht branch_ne

theorem SimP.iteF {c : Cond} {th el th' el' : Prog isa} {σ₀ : State} {t : List Leak}
    (h : SimP el el' σ₀ t) : SimP (.ite c th el) (.ite c th' el') σ₀ (.branch false :: t) := by
  intro lo A hlo hA
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, h⟩ := h lo A (by omega) hA
  refine ⟨.branch false :: t', k, fun f g W V β hβ hT => ?_⟩
  obtain ⟨U, α, hα, hT', h⟩ := h f g W V β hβ hT
  refine ⟨U, α, hα, hT', fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : Leak.branch false :: t = T at e
  cases e with
  | iteF hc' x =>
    simp only [List.cons.injEq, true_and] at ht; subst ht
    simp only [UpperLock.inames, List.mem_append] at hS
    obtain ⟨τ', x', rfl, hW', hf', hA'⟩ := h τ σ' hτ hf hW hC (fun n hn => hS n (.inr hn)) x
    exact ⟨τ', .iteF ((eval_src c τ _ g α U).symm.trans hc') x', rfl, hW', hf', hA'⟩
  | iteT _ _ => exact absurd ht.symm branch_ne

theorem Sim₀.loopExit {c : Cond} {b b' : Prog isa} {σ₀ σ₁ : State} {t : List Leak} (h : Sim₀ b b' σ₀ t)
    (e₁ : Exec isa b σ₀ t σ₁) (hs : SpSafe b) : Sim₀ (.loop b c) (.loop b' c) σ₀ (t ++ ([.branch false] : List Leak)) := by
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, h⟩ := h lo hlo
  refine ⟨t' ++ [.branch false], k, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h f W V β hβ
  refine ⟨U, α, hα, fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : t ++ [Leak.branch false] = T at e
  cases e with
  | loopExit x hc' =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS (by rw [gh_gpr, hτ]) ht
    obtain ⟨τ', x', rfl, hW'⟩ := h τ σ' hτ hf hW hC hS x
    exact ⟨τ', .loopExit x' ((eval_gh c τ' β V).symm.trans hc'), rfl, hW'⟩
  | loopNext x _ _ =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS (by rw [gh_gpr, hτ]) ht
    exact absurd (List.append_cancel_left ht).symm branch_ne

theorem Sim₀.loopNext {c : Cond} {b b' : Prog isa} {σ₀ σ₁ : State} {t t₂ : List Leak} (h : Sim₀ b b' σ₀ t)
    (e₁ : Exec isa b σ₀ t σ₁) (hl : Sim₀ (.loop b c) (.loop b' c) σ₁ t₂) (hs : SpSafe b) (hnb : noFp b = true) :
    Sim₀ (.loop b c) (.loop b' c) σ₀ (t ++ .branch true :: t₂) := by
  have hsp := Exec.rsp hs e₁
  have hsy := Exec.syms e₁
  intro lo hlo
  obtain ⟨t₁', k₁, h₁⟩ := h lo (by simpa only [Code.x86_64Depth] using hlo)
  obtain ⟨t₂', k₂, h₂⟩ := hl lo (by rw [hsp]; exact hlo)
  rw [hsp, hsy] at h₂
  refine ⟨t₁' ++ .branch true :: t₂', k₁ + k₂, fun f W V β hβ => ?_⟩
  obtain ⟨U₂, α₂, hα₂, h₂⟩ := h₂ f (fun m => W (m + k₁)) V β hβ
  obtain ⟨U₁, α₁, hα₁, h₁⟩ := h₁ f W U₂ α₂ hα₂
  refine ⟨U₁, α₁, hα₁, fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : t ++ Leak.branch true :: t₂ = T at e
  cases e with
  | loopExit x _ =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS (by rw [gh_gpr, hτ]) ht
    exact absurd (List.append_cancel_left ht) branch_ne
  | loopNext x hc' y =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS (by rw [gh_gpr, hτ]) ht
    have ht' := List.append_cancel_left ht
    simp only [List.cons.injEq, true_and] at ht'; subst ht'
    obtain ⟨τm, x', rfl, hWm⟩ := h₁ τ _ hτ hf hW hC hS x
    have hr := Exec.rdwr x'
    obtain ⟨τ', y', rfl, hW'⟩ := h₂ τm σ' (by rw [← gh_gpr τm α₂ U₂, Exec.rsp hs x, gh_gpr, hτ])
      (by rw [← gh_gpr τm α₂ U₂, Exec.fp hnb x, gh_gpr, hf]) hWm
      (hC.congr hr.1 hr.2) (fun n hn => by rw [Exec.syms x', hS n hn]) y
    exact ⟨τ', .loopNext x' ((eval_gh c τm α₂ U₂).symm.trans hc') y', rfl,
      by rw [hW']; funext m; rw [Nat.add_assoc, Nat.add_comm k₂]⟩

theorem SimP.loopExit {c : Cond} {b b' : Prog isa} {σ₀ σ₁ : State} {t : List Leak} (h : SimP b b' σ₀ t)
    (e₁ : Exec isa b σ₀ t σ₁) (hs : SpSafe b) : SimP (.loop b c) (.loop b' c) σ₀ (t ++ ([.branch false] : List Leak)) := by
  intro lo A hlo hA
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, h⟩ := h lo A hlo hA
  refine ⟨t' ++ [.branch false], k, fun f g W V β hβ hT => ?_⟩
  obtain ⟨U, α, hα, hT', h⟩ := h f g W V β hβ hT
  refine ⟨U, α, hα, hT', fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : t ++ [Leak.branch false] = T at e
  cases e with
  | loopExit x hc' =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS rfl ht
    obtain ⟨τ', x', rfl, hW', hf', hA'⟩ := h τ σ' hτ hf hW hC hS x
    exact ⟨τ', .loopExit x' ((eval_src c τ' _ g β V).symm.trans hc'), rfl, hW', hf', hA'⟩
  | loopNext x _ _ =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS rfl ht
    exact absurd (List.append_cancel_left ht).symm branch_ne

theorem SimP.loopNext {c : Cond} {b b' : Prog isa} {σ₀ σ₁ : State} {t t₂ : List Leak} (h : SimP b b' σ₀ t)
    (e₁ : Exec isa b σ₀ t σ₁) (hl : SimP (.loop b c) (.loop b' c) σ₁ t₂) (hs : SpSafe b) :
    SimP (.loop b c) (.loop b' c) σ₀ (t ++ .branch true :: t₂) := by
  have hsp := Exec.rsp hs e₁
  have hsy := Exec.syms e₁
  intro lo A hlo hA
  obtain ⟨t₁', k₁, h₁⟩ := h lo A (by simpa only [Code.x86_64Depth] using hlo) hA
  obtain ⟨t₂', k₂, h₂⟩ := hl lo A hlo (by rw [hsp]; exact hA)
  rw [hsp, hsy] at h₂
  refine ⟨t₁' ++ .branch true :: t₂', k₁ + k₂, fun f g W V β hβ hT => ?_⟩
  obtain ⟨U₂, α₂, hα₂, hT₂, h₂⟩ := h₂ f g (fun m => W (m + k₁)) V β hβ hT
  obtain ⟨U₁, α₁, hα₁, hT₁, h₁⟩ := h₁ f g W U₂ α₂ hα₂ hT₂
  refine ⟨U₁, α₁, hα₁, hT₁, fun τ σ' hτ hf hW hC hS e => ?_⟩
  generalize ht : t ++ Leak.branch true :: t₂ = T at e
  cases e with
  | loopExit x _ =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS rfl ht
    exact absurd (List.append_cancel_left ht) branch_ne
  | loopNext x hc' y =>
    obtain rfl := Exec.trace_prefix e₁ _ _ x hs hS rfl ht
    have ht' := List.append_cancel_left ht
    simp only [List.cons.injEq, true_and] at ht'; subst ht'
    obtain ⟨τm, x', rfl, hWm, hfm, hAm⟩ := h₁ τ _ hτ hf hW hC hS x
    have hr := Exec.rdwr x'
    obtain ⟨τ', y', rfl, hW', hf', hA'⟩ := h₂ τm σ' hAm hfm hWm
      (hC.congr hr.1 hr.2) (fun n hn => by rw [Exec.syms x', hS n hn]) y
    exact ⟨τ', .loopNext x' ((eval_src c τm _ g α₂ U₂).symm.trans hc') y', rfl,
      by rw [hW']; funext m; rw [Nat.add_assoc, Nat.add_comm k₂], hf', hA'⟩

/-! ## Frames -/

theorem ov_writeW {α : Ghost} {m : Mem} {a : Addr} {v : BitVec 64}
    (h : ∀ x, (x - a).toNat < 8 → α x = none) : (ov α m).writeW a v = ov α (m.writeW a v) := by
  funext x
  simp only [Mem.writeW, Mem.write, ov]
  by_cases hx : (x - a).toNat < 64 / 8
  · simp only [hx, ite_true, h x hx, Option.getD_none]
  · simp only [hx, ite_false]

theorem pushRegs_gh {α : Ghost} {U : Nat → BitVec 64} : ∀ (rs : List Reg) (s : State),
    8 * rs.length ≤ (s.gpr .rsp).toNat → (∀ x : Addr, (s.gpr .rsp).toNat - 8 * rs.length ≤ x.toNat → α x = none) →
    pushRegs (s.gh α U) rs = (pushRegs s rs).gh α U
  | [], _, _, _ => rfl
  | r :: rs, s, hn, hα => by
    rw [List.length_cons] at hn hα
    have hsp := (s.gpr .rsp).isLt
    have hw : ∀ x : Addr, (x - (s.gpr .rsp - 8)).toNat < 8 → α x = none := fun x hx =>
      hα x (by bv_omega)
    let s₁ : State := { s.setReg .rsp (s.gpr .rsp - 8) with mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr r) }
    have e : ({ (s.gh α U).setReg .rsp ((s.gh α U).gpr .rsp - 8) with
        mem := (s.gh α U).mem.writeW ((s.gh α U).gpr .rsp - 8) ((s.gh α U).gpr r) } : State) = s₁.gh α U := by
      simp only [State.gh, ov_writeW hw]; rfl
    have h₁ : s₁.gpr .rsp = s.gpr .rsp - 8 := by simp [s₁, State.setReg]
    have h₂ : (s₁.gpr .rsp).toNat = (s.gpr .rsp).toNat - 8 := by rw [h₁]; bv_omega
    show pushRegs _ rs = (pushRegs s₁ rs).gh α U
    rw [e]
    exact pushRegs_gh rs s₁ (by omega) fun x hx => hα x (by omega)

theorem sub_le_of_lt8 {sp x : Addr} {v : Nat} (hv : v + 8 ≤ sp.toNat)
    (hx : (x - (sp - BitVec.ofNat 64 (v + 8))).toNat < 8) : (sp - BitVec.ofNat 64 (v + 8)).toNat ≤ x.toNat := by
  have := sp.isLt
  bv_omega

/-- Opening a frame, with other bytes and unknowns, none of them in the
frame. -/
theorem push_gh {i : Instr} {τ σ₁ : State} {α : Ghost} {U : Nat → BitVec 64}
    (h : isa.push i (τ.gh α U) = some σ₁) (hα : ∀ x : Addr, (σ₁.gpr .rsp).toNat ≤ x.toNat → α x = none) :
    ∃ τ₁, isa.push i τ = some τ₁ ∧ σ₁ = τ₁.gh α U := by
  have hsp := (τ.gpr .rsp).isLt
  cases i <;> simp only [isa, push, reduceCtorEq] at h ⊢
  case push rs =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨-, -, h₃, -⟩ := pushRegs_eq (τ.gh α U) rs
    refine ⟨_, ite_eq_left hc, ?_⟩
    have hc' : 8 * rs.length ≤ (τ.gpr .rsp).toNat := hc.2.2
    rw [pushRegs_gh rs τ hc' fun x hx => hα x (by
      simp only [h₃, gh_gpr]
      rw [toNat_sub_ofNat hc']; exact hx)]
    rfl
  case subRsp bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    exact ⟨_, ite_eq_left hc, rfl⟩
  case allocDyn r tmp max =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨_, ite_eq_left hc, ?_⟩
    have hv : (τ.gpr r).toNat + 8 ≤ (τ.gpr .rsp).toNat := hc.2.2.2.1
    have hw : ∀ x : Addr, (x - (τ.gpr .rsp - BitVec.ofNat 64 ((τ.gpr r).toNat + 8))).toNat < 8 → α x = none :=
      fun x hx => hα x (by
        simp only [State.setReg, ite_true, gh_gpr]
        exact sub_le_of_lt8 hv hx)
    simp only [State.gh, ov_writeW hw]
    rfl

theorem ov_readW {α : Ghost} {m : Mem} {a : Addr} (h : ∀ x, (x - a).toNat < 8 → α x = none) :
    (ov α m).readW a 64 = m.readW a 64 := by
  simp only [Mem.readW]; rw [ov_read h]

/-- Closing a frame of `n` bytes, with other bytes below it: the unknowns
`mixU` chooses leave in it the bytes `β` says, and as many of them are used
as without. -/
theorem pop_gh {j : Instr} {τ₁ τ₂ σ₁ σ' : State} {β : Ghost} {W V : Nat → BitVec 64} {n : Nat} {f : Region}
    (hs : σ₁.gpr .rsp = τ₁.gpr .rsp) (hw : σ₁.wr = τ₁.wr) (hf : τ₁.wr.head? = some f)
    (hn : (f.base - τ₁.gpr .rsp).toNat + f.len = n) (hn8 : n % 8 = 0) (ha : (τ₁.gpr .rsp).toNat + n < 2 ^ 64)
    (hβ : ∀ x, β x ≠ none → x.toNat < (τ₁.gpr .rsp).toNat + n) (hW : τ₂.unknowns = W)
    (h : isa.pop j σ₁ (τ₂.gh (β.below (τ₁.gpr .rsp)) (mixU β (τ₁.gpr .rsp) n W V)) = some σ') :
    ∃ τ', isa.pop j τ₁ τ₂ = some τ' ∧ σ' = τ'.gh β V ∧ τ'.unknowns = fun m => W (m + n / 4) := by
  subst hW
  have hr : ∀ {k : Nat}, k + 8 ≤ n → (ov (β.below (τ₁.gpr .rsp)) τ₂.mem).readW (τ₁.gpr .rsp + BitVec.ofNat 64 k) 64 =
      τ₂.mem.readW (τ₁.gpr .rsp + BitVec.ofNat 64 k) 64 := fun hk =>
    ov_readW fun x hx => Ghost.below_none (by bv_omega)
  have hl := lose_mix (m := τ₂.mem) (W := τ₂.unknowns) (V := V) hn8 ha hβ
  have hu := mixU_tail β (τ₁.gpr .rsp) n τ₂.unknowns V
  cases j <;> simp only [isa, pop, reduceCtorEq, hs, hw, hf] at h ⊢
  case pop r k =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hc
    cases h₄
    have hn' : 8 * k = n := by rw [← hn, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]
    subst hn'
    have h₂' : τ₂.gpr .rsp = τ₁.gpr .rsp := h₂
    refine ⟨_, ite_eq_left ⟨h₀, h₁, h₂, h₃, rfl⟩, ?_, ?_⟩
    · have e : popReg (τ₂.gh (β.below (τ₁.gpr .rsp)) (mixU β (τ₁.gpr .rsp) (8 * k) τ₂.unknowns V)) r k =
          ({ popReg τ₂ r k with mem := ov (β.below (τ₁.gpr .rsp)) τ₂.mem, unknowns := mixU β (τ₁.gpr .rsp) (8 * k) τ₂.unknowns V } : State) :=
        popReg_withMem r k τ₂ _ _ fun i hi => by rw [h₂']; exact hr (by omega)
      rw [e]
      simp only [State.gh, h₂', hl]
      have hu' : (fun m => mixU β (τ₁.gpr .rsp) (8 * k) τ₂.unknowns V (m + 2 * k)) = V := by
        rw [show 2 * k = 8 * k / 4 by omega]; exact hu
      rw [hu']
    · simp only [Nat.mul_comm 8 k]; funext m; congr 1; omega
  case addRsp bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hc
    cases h₅
    have hn' : bytes = n := by rw [← hn, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]
    subst hn'
    have h₃' : τ₂.gpr .rsp = τ₁.gpr .rsp := h₃
    refine ⟨_, ite_eq_left ⟨h₀, h₁, h₂, h₃, h₄, rfl⟩, ?_, rfl⟩
    simp only [State.gh, h₃', hl, hu]
    rfl
  case freeDyn =>
    obtain ⟨b, v⟩ := f
    simp only at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
    have hn' : v + 8 = n := by rw [← hn, h₁]; simp only; bv_omega
    have h₂' : τ₂.gpr .rsp = τ₁.gpr .rsp := h₂
    have h0 : (ov (β.below (τ₁.gpr .rsp)) τ₂.mem).readW (τ₁.gpr .rsp) 64 = τ₂.mem.readW (τ₁.gpr .rsp) 64 :=
      ov_readW fun x hx => Ghost.below_none (by bv_omega)
    have h₄' := h₄
    simp only [State.gh] at h₄'
    rw [h₂', h0] at h₄'
    refine ⟨_, ite_eq_left ⟨h₁, h₂, h₃, by rw [h₂']; exact h₄'⟩, ?_, by rw [hn']⟩
    simp only [State.gh, h₂', hn', hl, hu]
    rfl

theorem push_rd' {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) : s₁.rd = s.rd := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h <;> split at h <;> cases h
  · exact (pushRegs_eq _ _).1
  all_goals rfl

/-- A frame's push moves `rsp` down by a multiple of 8 bytes. -/
theorem push_mod8 {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ n, n % 8 = 0 ∧ n ≤ (s.gpr .rsp).toNat ∧ s₁.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 n := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case allocDyn =>
    split at h <;> cases h; rename_i hc
    exact ⟨_, by omega_using [hc.2.2.1], hc.2.2.2.1, by simp only [State.setReg, ite_true]⟩
  case subRsp =>
    split at h <;> cases h; rename_i hc
    exact ⟨_, hc.2.2.1, hc.2.2.2, by simp [State.setReg, State.setFlags]⟩
  case push =>
    split at h <;> cases h; rename_i hc
    exact ⟨_, by omega, hc.2.2, (pushRegs_eq _ _).2.2.1⟩

theorem addrs_gh {i : Instr} (hi : i.leaksLoad = false) (s : State) (α : Ghost) (U : Nat → BitVec 64) :
    isa.addrs i (s.gh α U) = isa.addrs i s := by
  rw [gh_full]; exact addrs_patch_of hi

theorem Supp.below {lo : Nat} {p a : Addr} {β : Ghost} (h : Supp lo p β) :
    Supp lo a (β.below a) := fun x hx => by
  unfold Ghost.below at hx
  split at hx
  · exact ⟨(h x hx).1, by assumption⟩
  · exact absurd rfl hx

theorem Supp.mono {lo : Nat} {p a : Addr} {α : Ghost} (h : Supp lo a α) (ha : a.toNat ≤ p.toNat) :
    Supp lo p α := fun x hx => ⟨(h x hx).1, by have := (h x hx).2; omega⟩

theorem push_rbp {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) (hc : Taint.clobbers i .rbp = false) :
    s₁.gpr .rbp = s.gpr .rbp := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case allocDyn r tmp max =>
    split at h <;> cases h
    simp only [State.setReg, State.setFlags, reduceCtorEq, ite_false]
    rw [ite_eq_right (by intro e; subst e; simp [Taint.clobbers] at hc)]
  case subRsp =>
    split at h <;> cases h
    simp [State.setReg, State.setFlags]
  case push rs =>
    split at h <;> cases h
    exact (pushRegs_eq _ _).2.2.2 .rbp (by decide)

theorem Sim₀.frame {i j : Instr} {b b' : Prog isa} {σ₀ σ₁ σ₂ σ₀' : State} {t : List Leak}
    (hp : isa.push i σ₀ = some σ₁) (h : Sim₀ b b' σ₁ t) (e : Exec isa b σ₁ t σ₂)
    (_hq : isa.pop j σ₁ σ₂ = some σ₀') (hs : SpSafe b) (hpf : Taint.clobbers i .rbp = false) :
    Sim₀ (.frame i b j) (.frame i b' j) σ₀
      ((isa.addrs i σ₀).map .addr ++ t ++ (isa.addrs j σ₂).map .addr) := by
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨n, -, hnb, -, hnp, hsp₁, -, -⟩ := push_frameD hp
  obtain ⟨n', hn8, hn'p, hsp₁'⟩ := push_mod8 hp
  obtain rfl : n = n' := by
    have := congrArg BitVec.toNat (hsp₁.symm.trans hsp₁')
    rw [toNat_sub_ofNat hnp, toNat_sub_ofNat hn'p] at this; omega
  have hp₁ : (σ₁.gpr .rsp).toNat = (σ₀.gpr .rsp).toNat - n := by rw [hsp₁, toNat_sub_ofNat hnp]
  obtain ⟨t', k, hin⟩ := h lo (by rw [hp₁]; omega)
  refine ⟨(isa.addrs i σ₀).map .addr ++ t' ++ (isa.addrs j σ₂).map .addr, k + n / 4, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, hin⟩ := hin f W (mixU β (σ₁.gpr .rsp) n (fun m => W (m + k)) V) (β.below (σ₁.gpr .rsp))
    hβ.below
  refine ⟨U, α, hα.mono (by omega), fun τ σ' hτ hf hW hC hS e' => ?_⟩
  generalize ht : (isa.addrs i σ₀).map Leak.addr ++ t ++ (isa.addrs j σ₂).map Leak.addr = T at e'
  cases e' with
  | @frame _ _ _ _ s₁' s₂' _ tb hp' b₂ hq' =>
    rw [List.append_assoc, List.append_assoc] at ht
    replace ht := ht.symm
    have hl : (List.map Leak.addr (isa.addrs i (τ.gh α U))).length =
        (List.map Leak.addr (isa.addrs i σ₀)).length := by
      simp only [List.length_map]; exact addrs_length i _ σ₀
    obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
    have hs₁ := push_rsp_addrs hp' hp (by rw [gh_gpr, hτ]) h₀
    obtain rfl := (Exec.trace_prefix e _ _ b₂ hs (fun m hm => by
      rw [push_syms hp, push_syms hp', gh_syms, hS m (by simpa [UpperLock.inames] using hm)])
      hs₁.symm ht'.symm)
    have h₃ := List.append_cancel_left ht'
    obtain ⟨τ₁, hpτ, rfl⟩ := push_gh hp' fun x hx => hα.none (by rw [hs₁] at hx; exact hx)
    obtain ⟨τ₂, eb, rfl, hW₂⟩ := hin τ₁ s₂' (by rw [← hs₁, gh_gpr]) (by rw [push_rbp hpτ hpf, hf])
      (by rw [push_unknowns hpτ, hW])
      (by
        obtain ⟨n'', k'', -, hk'', hn''p, hsp'', hwr'', -⟩ := push_frameD hpτ
        intro r hr x hx hx'
        rw [push_rd' hpτ, hwr''] at hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | (rfl | hr) | hr
        · exact hC r (List.mem_append_left _ hr) x hx ⟨hx'.1, by omega⟩
        · have e₁ : τ₁.gpr .rsp = σ₁.gpr .rsp := by rw [← hs₁, gh_gpr]
          have e₂ : (τ₁.gpr .rsp).toNat = (τ.gpr .rsp).toNat - n'' := by rw [hsp'', toNat_sub_ofNat hn''p]
          rw [e₁, hp₁, hτ] at e₂
          simp only [Region.Contains] at hx
          rw [e₁] at hx
          have := hx'.2
          bv_omega
        · exact hC r (List.mem_append_right _ hr) x hx ⟨hx'.1, by omega⟩)
      (fun m hm => by rw [push_syms hp, push_syms hpτ, hS m (by simpa [UpperLock.inames] using hm)]) b₂
    have e₁ : τ₁.gpr .rsp = σ₁.gpr .rsp := by rw [← hs₁, gh_gpr]
    obtain ⟨n'', k'', -, hk'', hn''p, hsp'', hwr'', -⟩ := push_frameD hpτ
    have e₂ : (τ₁.gpr .rsp).toNat = (τ.gpr .rsp).toNat - n'' := by rw [hsp'', toNat_sub_ofNat hn''p]
    rw [e₁, hp₁, hτ] at e₂
    obtain rfl : n'' = n := by rw [hτ] at hn''p; omega
    rw [← e₁] at hq'
    obtain ⟨τ', hpop, rfl, hW'⟩ := pop_gh (τ₁ := τ₁) (σ₁ := τ₁.gh α U) (by rw [gh_gpr]) rfl (by rw [hwr'']; rfl)
      (by simp only; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      hn8 (by rw [e₁, hp₁]; omega)
      (fun x hx => by rw [e₁, hp₁]; have := (hβ x hx).2; omega) hW₂ hq'
    refine ⟨τ', ?_, rfl, by rw [hW']; funext m; congr 1; omega⟩
    have hx := Exec.frame hpτ eb hpop
    rwa [← addrs_gh (leaksLoad_push hpτ) τ α U, h₀, ← addrs_gh (leaksLoad_pop hpop) τ₂, h₃] at hx

theorem writeW_readW_hole (sp : Addr) (hv m : Mem) :
    m.writeW (sp - 8) (hv.readW (sp - 8) 64) = overlay (hole sp) hv m := by
  funext x
  simp only [Mem.writeW, Mem.write, overlay, hole_contains]
  split
  · rename_i hx
    have e : hv x = hv (sp - 8 + BitVec.ofNat 64 (x - (sp - 8)).toNat) := congrArg hv (by bv_omega)
    rw [e, ← Mem.extractLsb'_read hv (sp - 8) (n := 8) (by simpa using hx)]
    rfl
  · rfl

theorem Clr.clear_hole {lo : Nat} {p : Addr} {s : State} (h : Clr lo p s) (hlo : lo + 8 ≤ p.toNat) :
    Clear (hole p) s :=
  fun r hr x hx hx' => h r hr x hx (by rw [hole_contains] at hx'; bv_omega)

theorem gh_over (s : State) (H : Region) (m : Mem) (β β' : Ghost) (V : Nat → BitVec 64)
    (h : ov β' s.mem = ov β (overlay H m s.mem)) : s.gh β' V = (s.over H m).gh β V := by
  simp only [State.gh, State.over, State.patch, h]

/-- The memory a call's hole holds in the source: the target's return
address, but where `β` says otherwise. -/
def holeMem (β : Ghost) (sp : Addr) (w : BitVec 64) : Mem := ov β (Mem.writeW (fun _ => 0) (sp - 8) w)

theorem Sim₀.call {n : String} {b b' : Prog isa} {σ₀ σ₁ σ₂ σ₀' : State} {t : List Leak}
    (hc : isa.call σ₀ = some σ₁) (h : Sim₀ b b' σ₁ t) (e : Exec isa b σ₁ t σ₂)
    (_hr : isa.ret σ₁ σ₂ = some σ₀') (hs : SpSafe b) (hs' : SpSafe b') :
    Sim₀ (.call n b) (.call n b') σ₀
      ((isa.callAddrs σ₀).map .addr ++ t ++ (isa.retAddrs σ₂).map .addr) := by
  rw [call_callEntry] at hc; cases hc
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  have hp₁ : (σ₀.callEntry.gpr .rsp).toNat = (σ₀.gpr .rsp).toNat - 8 := by
    rw [State.callEntry_rsp]; bv_omega
  obtain ⟨t', k, hin⟩ := h lo (by rw [hp₁]; omega)
  refine ⟨(isa.callAddrs σ₀).map .addr ++ t' ++ (isa.retAddrs σ₂).map .addr, k + 1, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, hin⟩ := hin f (fun m => W (m + 1)) V (β.below (σ₀.callEntry.gpr .rsp)) hβ.below
  let hv := holeMem β (σ₀.gpr .rsp) (W 0)
  let U₀ : Nat → BitVec 64 := fun m => if m = 0 then hv.readW (σ₀.gpr .rsp - 8) 64 else U (m - 1)
  refine ⟨U₀, α, hα.mono (by omega),
    fun τ σ' hτ hf hW hC hS e' => ?_⟩
  have hCH : Clear (hole (σ₀.gpr .rsp)) τ := hC.clear_hole (by omega)
  generalize ht : (isa.callAddrs σ₀).map Leak.addr ++ t ++ (isa.retAddrs σ₂).map Leak.addr = T at e'
  cases e' with
  | @call _ _ _ s₁' s₂' _ tb hc' b₂ hr' =>
    rw [call_callEntry] at hc'; cases hc'
    rw [List.append_assoc, List.append_assoc] at ht
    replace ht := ht.symm
    have h₀ : (isa.callAddrs (τ.gh α U₀)).map Leak.addr = (isa.callAddrs σ₀).map Leak.addr := by
      simp only [gh_gpr, hτ]
    rw [h₀] at ht
    have ht' := List.append_cancel_left ht
    have hs₁ : ((τ.gh α U₀).callEntry).gpr .rsp = σ₀.callEntry.gpr .rsp := by
      simp only [State.callEntry_rsp, gh_gpr, hτ]
    obtain rfl := (Exec.trace_prefix e _ _ b₂ hs (fun m hm => by
      rw [UpperLock.call_syms (call_callEntry _), UpperLock.call_syms (call_callEntry _), gh_syms,
        hS m (by simpa [UpperLock.inames] using hm)]) hs₁.symm ht'.symm)
    have h₃ := List.append_cancel_left ht'
    -- the source's state after the call, as the target's with the hole overlaid
    have hτ₁ : (τ.gh α U₀).callEntry =
        (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).gh α U := by
      simp only [U₀, State.callEntry, State.gh, State.over, State.patch, hτ, ite_true]
      congr 1
      · rw [writeW_readW_hole]
        funext x
        simp only [ov, overlay, hole_contains, Mem.writeW, Mem.write]
        split
        · rename_i hx
          have := hlo
          rw [hα.none (by rw [State.callEntry_rsp]; bv_omega)]; rfl
        · rfl
    rw [hτ₁] at b₂ hr'
    have hrsp₁ : (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).gpr .rsp = σ₀.callEntry.gpr .rsp := by
      simp only [State.over_gpr, State.callEntry_rsp, hτ]
    obtain ⟨τ₂', eb, rfl, hW₂⟩ := hin (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv) s₂' hrsp₁
      (by rw [State.over_gpr, State.callEntry_gpr _ (by decide), hf])
      (by simp only [State.over_unknowns, State.callEntry, hW])
      ((hC.congr rfl rfl).mono (Nat.le_refl _) (by rw [hp₁]; omega))
      (fun m hm => by
        show σ₀.syms m = τ.syms m
        exact hS m (by simpa [UpperLock.inames] using hm)) b₂
    have hd : b'.x86_64Depth < 2 ^ 64 := by have := (σ₀.gpr .rsp).isLt; omega
    have hB : (below (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv |>.gpr .rsp) b'.x86_64Depth).Disjoint
        (hole (σ₀.gpr .rsp)) := by
      intro x hx hx'
      rw [hrsp₁, State.callEntry_rsp] at hx
      simp only [Region.Contains] at hx
      rw [hole_contains] at hx'
      bv_omega
    have ex := Exec.over (hv := τ.callEntry.mem) eb hs' hd hCH hB
    rw [State.over_over, State.over_self] at ex
    have hsp₂ := Exec.rsp hs' eb
    have hfr := Exec.stackFrame hs' eb hd
    simp only [isa, ret] at hr'
    split at hr' <;> [skip; cases hr']
    cases hr'
    refine ⟨(τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8), ?_, ?_, ?_⟩
    · have hret : isa.ret τ.callEntry (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem) =
          some ((τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8)) := by
        simp only [isa, ret, State.over_gpr, State.over_mem]
        refine ite_eq_left ⟨by rw [hsp₂]; rfl, ?_⟩
        rw [hsp₂, State.over_gpr, State.callEntry_rsp, hτ, overlay_hole_readW, ← hτ]
      have hx := Exec.call (name := n) (call_callEntry τ) ex hret
      have e₂ := Exec.rsp hs e
      have htr : (isa.callAddrs τ).map Leak.addr ++ t' ++
          (isa.retAddrs (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem)).map Leak.addr =
          (isa.callAddrs σ₀).map Leak.addr ++ t' ++ (isa.retAddrs σ₂).map Leak.addr := by
        simp only [State.over_gpr, hτ, hsp₂, e₂, hrsp₁]
      rwa [htr] at hx
    · rw [gh_gpr, setReg_gh]
      apply gh_over
      funext x
      simp only [State.setReg, ov, overlay, Ghost.below]
      by_cases hx : (hole (σ₀.gpr .rsp)).Contains x 1
      · have hnb : ¬ x.toNat < (σ₀.callEntry.gpr .rsp).toNat := by
          rw [hole_contains] at hx; rw [State.callEntry_rsp]; bv_omega
        have hm : τ₂'.mem x = hv x := by
          rw [hfr x (by
            intro r hr
            simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · exact fun hc => hCH r (List.mem_append_right _ hr) x hc hx
            · exact fun hc => hB x hc hx)]
          simp only [State.over_mem, overlay, hx, ite_true]
        simp only [hnb, ite_false, hx, ite_true, Option.getD_none, hm, hv, holeMem, ov]
        congr 1
        rw [hole_contains] at hx
        simp only [State.callEntry, Mem.writeW, Mem.write, hτ, hW, hx, ite_true, show 64 / 8 = 8 from rfl]
      · simp only [hx, ite_false]
        split
        · rfl
        · rename_i hlt
          rw [hβ.none (by rw [hole_contains] at hx; rw [State.callEntry_rsp] at hlt; bv_omega)]
    · funext m
      simp only [State.setReg, State.over_unknowns, hW₂, Nat.add_assoc]


theorem icall_gh {lo : Nat} {p : Addr} {α : Ghost} (hα : Supp lo p α) (hlo : lo ≤ p.toNat) {τ : State}
    (hC : Clr lo p τ) {i : Instr} {U : Nat → BitVec 64} : isa.icall i (τ.gh α U) = isa.icall i τ := by
  rw [gh_patch hα hlo]
  cases i with
  | callm m => exact load64_patch (hC.clear hlo) _
  | _ => rfl

theorem Sim₀.icall {i : Instr} {n : String} {b b' x x' : Prog isa} {σ₀ σ₁ σ₂ σ₀' : State} {t : List Leak}
    (_hi : isa.icall i σ₀ = some (isa.fnAddr σ₀ n)) (hc : isa.call σ₀ = some σ₁) (h : Sim₀ b b' σ₁ t) (e : Exec isa b σ₁ t σ₂)
    (_hr : isa.ret σ₁ σ₂ = some σ₀') (hs : SpSafe b) (hs' : SpSafe b') :
    Sim₀ (.icall i n b x) (.icall i n b' x') σ₀ ((isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) ::
      ((isa.callAddrs σ₀).map .addr ++ t ++ (isa.retAddrs σ₂).map .addr)) := by
  rw [call_callEntry] at hc; cases hc
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  replace hlo : lo + (b'.x86_64Depth + 8) ≤ (σ₀.gpr .rsp).toNat := by omega
  have hp₁ : (σ₀.callEntry.gpr .rsp).toNat = (σ₀.gpr .rsp).toNat - 8 := by
    rw [State.callEntry_rsp]; bv_omega
  obtain ⟨t', k, hin⟩ := h lo (by rw [hp₁]; omega)
  refine ⟨(isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) ::
    ((isa.callAddrs σ₀).map .addr ++ t' ++ (isa.retAddrs σ₂).map .addr), k + 1, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, hin⟩ := hin f (fun m => W (m + 1)) V (β.below (σ₀.callEntry.gpr .rsp)) hβ.below
  let hv := holeMem β (σ₀.gpr .rsp) (W 0)
  let U₀ : Nat → BitVec 64 := fun m => if m = 0 then hv.readW (σ₀.gpr .rsp - 8) 64 else U (m - 1)
  refine ⟨U₀, α, hα.mono (by omega),
    fun τ σ' hτ hf hW hC hS e' => ?_⟩
  have hCH : Clear (hole (σ₀.gpr .rsp)) τ := hC.clear_hole (by omega)
  generalize ht : (isa.addrs i σ₀).map Leak.addr ++ .addr (isa.fnAddr σ₀ n) ::
    ((isa.callAddrs σ₀).map Leak.addr ++ t ++ (isa.retAddrs σ₂).map Leak.addr) = T at e'
  cases e' with
  | icallNext hi₂ hne₂ x₂ =>
    exfalso
    obtain ⟨a₂, rest, hi₂', ht₂⟩ := UpperLock.icall_trace x₂
    rw [hi₂] at hi₂'; cases hi₂'
    rw [ht₂] at ht
    obtain ⟨-, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
    simp only [List.cons.injEq, Leak.addr.injEq] at ht
    apply hne₂
    rw [← ht.1]; show σ₀.syms n = τ.syms n; exact hS n (List.mem_cons_self ..)
  | @icall _ _ _ _ _ s₁' s₂' _ tb hi' hc' b₂ hr' =>
    rw [call_callEntry] at hc'; cases hc'
    simp only [List.append_assoc] at ht
    replace ht := ht.symm
    obtain ⟨hai, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
    simp only [List.cons.injEq] at ht
    obtain ⟨-, ht⟩ := ht
    have h₀ : (isa.callAddrs (τ.gh α U₀)).map Leak.addr = (isa.callAddrs σ₀).map Leak.addr := by
      simp only [gh_gpr, hτ]
    rw [h₀] at ht
    have ht' := List.append_cancel_left ht
    have hs₁ : ((τ.gh α U₀).callEntry).gpr .rsp = σ₀.callEntry.gpr .rsp := by
      simp only [State.callEntry_rsp, gh_gpr, hτ]
    obtain rfl := (Exec.trace_prefix e _ _ b₂ hs (fun m hm => by
      rw [UpperLock.call_syms (call_callEntry _), UpperLock.call_syms (call_callEntry _), gh_syms,
        hS m (by simp [UpperLock.inames, hm])]) hs₁.symm ht'.symm)
    have h₃ := List.append_cancel_left ht'
    -- the source's state after the call, as the target's with the hole overlaid
    have hτ₁ : (τ.gh α U₀).callEntry =
        (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).gh α U := by
      simp only [U₀, State.callEntry, State.gh, State.over, State.patch, hτ, ite_true]
      congr 1
      · rw [writeW_readW_hole]
        funext x
        simp only [ov, overlay, hole_contains, Mem.writeW, Mem.write]
        split
        · rename_i hx
          have := hlo
          rw [hα.none (by rw [State.callEntry_rsp]; bv_omega)]; rfl
        · rfl
    rw [hτ₁] at b₂ hr'
    have hrsp₁ : (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).gpr .rsp = σ₀.callEntry.gpr .rsp := by
      simp only [State.over_gpr, State.callEntry_rsp, hτ]
    obtain ⟨τ₂', eb, rfl, hW₂⟩ := hin (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv) s₂' hrsp₁
      (by rw [State.over_gpr, State.callEntry_gpr _ (by decide), hf])
      (by simp only [State.over_unknowns, State.callEntry, hW])
      ((hC.congr rfl rfl).mono (Nat.le_refl _) (by rw [hp₁]; omega))
      (fun m hm => by
        show σ₀.syms m = τ.syms m
        exact hS m (by simp [UpperLock.inames, hm])) b₂
    have hd : b'.x86_64Depth < 2 ^ 64 := by have := (σ₀.gpr .rsp).isLt; omega
    have hB : (below (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv |>.gpr .rsp) b'.x86_64Depth).Disjoint
        (hole (σ₀.gpr .rsp)) := by
      intro x hx hx'
      rw [hrsp₁, State.callEntry_rsp] at hx
      simp only [Region.Contains] at hx
      rw [hole_contains] at hx'
      bv_omega
    have ex := Exec.over (hv := τ.callEntry.mem) eb hs' hd hCH hB
    rw [State.over_over, State.over_self] at ex
    have hsp₂ := Exec.rsp hs' eb
    have hfr := Exec.stackFrame hs' eb hd
    simp only [isa, ret] at hr'
    split at hr' <;> [skip; cases hr']
    cases hr'
    refine ⟨(τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8), ?_, ?_, ?_⟩
    · have hret : isa.ret τ.callEntry (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem) =
          some ((τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8)) := by
        simp only [isa, ret, State.over_gpr, State.over_mem]
        refine ite_eq_left ⟨by rw [hsp₂]; rfl, ?_⟩
        rw [hsp₂, State.over_gpr, State.callEntry_rsp, hτ, overlay_hole_readW, ← hτ]
      have hit : isa.icall i τ = some (isa.fnAddr τ n) := by
        rw [← icall_gh (hα.mono (by omega)) (by omega) hC]; exact hi'
      have hx := Exec.icall (next := x') hit (call_callEntry τ) ex hret
      have e₂ := Exec.rsp hs e
      have htr : (isa.addrs i τ).map Leak.addr ++ .addr (isa.fnAddr τ n) :: ((isa.callAddrs τ).map Leak.addr ++ t' ++
          (isa.retAddrs (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem)).map Leak.addr) =
          (isa.addrs i σ₀).map Leak.addr ++ .addr (isa.fnAddr σ₀ n) ::
            ((isa.callAddrs σ₀).map Leak.addr ++ t' ++ (isa.retAddrs σ₂).map Leak.addr) := by
        rw [← addrs_gh (leaksLoad_icall hit) τ α U₀, hai]
        have hn : isa.fnAddr τ n = isa.fnAddr σ₀ n := (hS n (List.mem_cons_self ..)).symm
        rw [hn]
        simp only [State.over_gpr, hτ, hsp₂, e₂, hrsp₁]
      rwa [htr] at hx
    · rw [gh_gpr, setReg_gh]
      apply gh_over
      funext x
      simp only [State.setReg, ov, overlay, Ghost.below]
      by_cases hx : (hole (σ₀.gpr .rsp)).Contains x 1
      · have hnb : ¬ x.toNat < (σ₀.callEntry.gpr .rsp).toNat := by
          rw [hole_contains] at hx; rw [State.callEntry_rsp]; bv_omega
        have hm : τ₂'.mem x = hv x := by
          rw [hfr x (by
            intro r hr
            simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · exact fun hc => hCH r (List.mem_append_right _ hr) x hc hx
            · exact fun hc => hB x hc hx)]
          simp only [State.over_mem, overlay, hx, ite_true]
        simp only [hnb, ite_false, hx, ite_true, Option.getD_none, hm, hv, holeMem, ov]
        congr 1
        rw [hole_contains] at hx
        simp only [State.callEntry, Mem.writeW, Mem.write, hτ, hW, hx, ite_true, show 64 / 8 = 8 from rfl]
      · simp only [hx, ite_false]
        split
        · rfl
        · rename_i hlt
          rw [hβ.none (by rw [hole_contains] at hx; rw [State.callEntry_rsp] at hlt; bv_omega)]
    · funext m
      simp only [State.setReg, State.over_unknowns, hW₂, Nat.add_assoc]


theorem Sim₀.icallNext {i : Instr} {n n' : String} {b b' b₁ b₁' x x' : Prog isa} {σ₀ σ₀' : State} {a : Addr}
    {t : List Leak} (hi : isa.icall i σ₀ = some a) (hne : a ≠ isa.fnAddr σ₀ n)
    (h : Sim₀ (.icall i n' b₁ x) (.icall i n' b₁' x') σ₀ t) (e : Exec isa (.icall i n' b₁ x) σ₀ t σ₀') :
    Sim₀ (.icall i n b (.icall i n' b₁ x)) (.icall i n b' (.icall i n' b₁' x')) σ₀ t := by
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, hin⟩ := h lo (by simp only [Code.x86_64Depth]; omega)
  refine ⟨t', k, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, hin⟩ := hin f W V β hβ
  refine ⟨U, α, hα, fun τ σ' hτ hf hW hC hS e' => ?_⟩
  obtain ⟨a₀, rest₀, hi₀, ht₀⟩ := UpperLock.icall_trace e
  rw [hi] at hi₀; cases hi₀
  cases e' with
  | icall hi' _ _ _ =>
    exfalso
    simp only [List.append_assoc] at ht₀
    obtain ⟨-, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht₀
    simp only [List.cons.injEq, Leak.addr.injEq] at ht
    apply hne
    rw [← ht.1]; show τ.syms n = σ₀.syms n; exact (hS n (List.mem_cons_self ..)).symm
  | icallNext hi₂ hne₂ x₂ =>
    obtain ⟨τ', ex, rfl, hu⟩ := hin τ σ' hτ hf hW hC
      (fun m hm => hS m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) x₂
    refine ⟨τ', Exec.icallNext ?_ hne₂ ex, rfl, hu⟩
    rw [← icall_gh hα (by omega) hC]; exact hi₂


/-- The bytes a plain callee's run ends with, between the stack pointers: `β`
below `p`, but what the target's call stored at `a - 8` where `β` says
nothing. -/
def retGhost (β : Ghost) (a p : Addr) (w : BitVec 64) : Ghost := fun x =>
  if (hole a).Contains x 1 then some (holeMem β a w x) else β.below p x

theorem src_over (s : State) (H : Region) (m : Mem) (p g : BitVec 64) (β β' : Ghost) (V : Nat → BitVec 64)
    (h : ov β' s.mem = ov β (overlay H m s.mem)) : s.src p g β' V = (s.over H m).src p g β V := by
  simp only [State.src]; rw [gh_over s H m β β' V h]

/-- What a released record at `a` that held `f` leaves in its bytes. -/
def recBytes (a f : BitVec 64) (W : Nat → BitVec 64) : Mem := lose (Mem.writeW (fun _ => 0) a f) a 8 W

/-- The bytes a recorded callee's run ends with, between the stack pointers:
`retGhost`, but at the record below the return address, what its release
leaves where `β` says nothing. -/
def recGhost (β : Ghost) (a p f w : BitVec 64) (W : Nat → BitVec 64) : Ghost := fun x =>
  if (x - (a - 16)).toNat < 8 then some ((β x).getD (recBytes (a - 16) f W x)) else retGhost β a p w x

/-- The source's bytes on entry to a plain callee: the callee's, but the
return address's hole, whose bytes the source's call stores. -/
def holeOv (P : Addr) (αi : Ghost) : Ghost := fun x => if (hole P).Contains x 1 then some 0 else αi x

theorem holeOv_supp {lo : Nat} {P P' : Addr} {αi : Ghost} (hα : Supp lo P' αi) (hP' : P'.toNat = P.toNat - 8)
    (hlo : lo + 8 ≤ P.toNat) : Supp lo P (holeOv P αi) := fun x hx => by
  simp only [holeOv] at hx
  split at hx
  · rename_i hh; rw [hole_contains] at hh; bv_omega
  · have := hα x hx; omega

theorem holeOv_tot {a a' P P' : Addr} {αi : Ghost} (hT : Tot a' P' αi) (ha : a'.toNat ≤ a.toNat)
    (hP' : P'.toNat = P.toNat - 8) (h8 : 8 ≤ P.toNat) : Tot a P (holeOv P αi) := fun x h₁ h₂ => by
  simp only [holeOv]
  split
  · exact Option.some_ne_none _
  · rename_i hh; rw [hole_contains] at hh
    exact hT x (by omega) (by rw [hP']; bv_omega)

theorem retGhost_supp {lo : Nat} {P P' a : Addr} {β : Ghost} {w : BitVec 64} (hβ : Supp lo P β)
    (hP' : P'.toNat = P.toNat - 8) (hlo : lo + 8 ≤ a.toNat) (haP : a.toNat + 8 ≤ P.toNat) :
    Supp lo P' (retGhost β a P' w) := fun x hx => by
  simp only [retGhost] at hx
  split at hx
  · rename_i hh; rw [hole_contains] at hh; rw [hP']; bv_omega
  · exact hβ.below x hx

theorem retGhost_tot {P P' a a' : Addr} {β : Ghost} {w : BitVec 64} (hT : Tot a P β)
    (hP' : P'.toNat = P.toNat - 8) (ha' : a'.toNat + 8 ≤ a.toNat) (haP : a.toNat + 8 ≤ P.toNat)
    (hin : ∀ x, a'.toNat ≤ x.toNat → x.toNat < a.toNat - 8 → retGhost β a P' w x ≠ none) :
    Tot a' P' (retGhost β a P' w) := fun x h₁ h₂ => by
  by_cases hx : x.toNat < a.toNat - 8
  · exact hin x h₁ hx
  simp only [retGhost]
  split
  · exact Option.some_ne_none _
  · rename_i hh
    rw [hole_contains] at hh
    simp only [Ghost.below, show x.toNat < P'.toNat from h₂, ite_true]
    exact hT x (by bv_omega) (by omega)

/-- The source's memory after a plain callee's call: the target's, after its
call, with the callee's ghost and the source's return address in its hole. -/
theorem entry_mem {lo : Nat} {P P' a : Addr} {αi : Ghost} {m hv : Mem} {w : BitVec 64} (hα : Supp lo P' αi)
    (hP' : P'.toNat = P.toNat - 8) (haP : a.toNat + 8 ≤ P.toNat) (h8 : 8 ≤ a.toNat)
    (hT : ∀ x, (x - (a - 8)).toNat < 8 → αi x ≠ none) :
    (ov (holeOv P αi) m).writeW (P - 8) (hv.readW (P - 8) 64) = ov αi (overlay (hole P) hv (m.writeW (a - 8) w)) := by
  rw [writeW_readW_hole]
  funext x
  simp only [ov, overlay, hole_contains, Mem.writeW, Mem.write]
  split
  · rename_i hx
    rw [hα.none (by rw [hP']; bv_omega)]; rfl
  · rename_i hx
    simp only [holeOv, hole_contains, hx, ite_false]
    split
    · rename_i hx'
      obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.mp (hT x hx')
      simp only [hv', Option.getD_some]
    · rfl

/-- The source's memory after a plain callee returns: the callee's ghost,
with what its call left in the target's return address. -/
theorem exit_mem {lo : Nat} {P P' a : Addr} {β : Ghost} {w : BitVec 64} {m₂ mT : Mem}
    (hβ : Supp lo P β) (hT : Tot a P β) (hP' : P'.toNat = P.toNat - 8) (haP : a.toNat + 8 ≤ P.toNat)
    (h8 : 8 ≤ a.toNat)
    (hmP : ∀ x, (hole P).Contains x 1 → m₂ x = holeMem β P w x)
    (hma : ∀ x, (hole a).Contains x 1 → m₂ x = Mem.writeW (fun _ => 0) (a - 8) w x) :
    ov (retGhost β a P' w) m₂ = ov β (overlay (hole P) mT m₂) := by
  funext x
  simp only [ov, overlay]
  by_cases hxp : (hole P).Contains x 1
  · have hx' := hxp
    rw [hole_contains] at hx'
    have hβx : retGhost β a P' w x = none := by
      simp only [retGhost, hole_contains, show ¬ (x - (a - 8)).toNat < 8 by bv_omega, ite_false]
      exact Ghost.below_none (by rw [hP']; bv_omega)
    rw [hβx, hmP x hxp]
    simp only [hxp, ite_true, Option.getD_none, holeMem, ov]
    obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.mp (hT x (by bv_omega) (by bv_omega))
    simp only [hv', Option.getD_some]
  · simp only [hxp, ite_false]
    by_cases hxa : (hole a).Contains x 1
    · simp only [retGhost, hxa, ite_true, Option.getD_some, holeMem, ov, hma x hxa]
    · simp only [retGhost, hxa, ite_false, Ghost.below]
      split
      · rfl
      · rename_i hlt
        rw [hole_contains] at hxp hxa
        rw [hβ.none (by rw [hP'] at hlt; bv_omega)]

/-- How the source's memory after a call that adds a record relates to the
target's: the record's slot at `a - 16`, the target's return address at `a - 8`,
and the source's at `P - 8`. -/
def RecExit (P a : Addr) (βi β : Ghost) (f w : BitVec 64) (W' : Nat → BitVec 64) : Prop :=
  ∀ (m₂ mT mR : Mem) (R : Region), (∀ x, R.Contains x 1 ↔ (x - (a - 16)).toNat < 16) →
    (∀ x, (hole P).Contains x 1 → m₂ x = holeMem β P w x) →
    (∀ x, (x - (a - 16)).toNat < 8 → mR x = Mem.writeW (fun _ => 0) (a - 16) f x) →
    (∀ x, (hole a).Contains x 1 → mR x = Mem.writeW (fun _ => 0) (a - 8) w x) →
    ov βi m₂ = ov β (lose (overlay R mR (overlay (hole P) mT m₂)) (a - 16) (8 * 1) W')

/-- `exit_mem` for a callee with a record: the record's bytes as its release
leaves them. -/
theorem recExit_mem {lo : Nat} {P P' a : Addr} {β : Ghost} {f w : BitVec 64} {W' : Nat → BitVec 64}
    {m₂ mT mR : Mem} {R : Region} (hβ : Supp lo P β) (hT : Tot a P β) (hP' : P'.toNat = P.toNat - 8)
    (haP : a.toNat + 8 ≤ P.toNat) (h16 : 16 ≤ a.toNat)
    (hR : ∀ x, R.Contains x 1 ↔ (x - (a - 16)).toNat < 16)
    (hmP : ∀ x, (hole P).Contains x 1 → m₂ x = holeMem β P w x)
    (hRs : ∀ x, (x - (a - 16)).toNat < 8 → mR x = Mem.writeW (fun _ => 0) (a - 16) f x)
    (hRa : ∀ x, (hole a).Contains x 1 → mR x = Mem.writeW (fun _ => 0) (a - 8) w x) :
    ov (recGhost β a P' f w W') m₂ = ov β (lose (overlay R mR (overlay (hole P) mT m₂)) (a - 16) (8 * 1) W') := by
  funext x
  simp only [ov]
  by_cases hsl : (x - (a - 16)).toNat < 8
  · simp only [recGhost, hsl, ite_true, Option.getD_some]
    congr 1
    simp only [recBytes]
    refine lose_congr _ _ _ ?_
    rw [show overlay R mR (overlay (hole P) mT m₂) x = mR x from by
      simp only [overlay, (hR x).mpr (by omega), ite_true], hRs x hsl]
  · simp only [lose, show ¬ (x - (a - 16)).toNat < 8 * 1 by omega, ite_false]
    have e := exit_mem (lo := lo) (P' := P') (w := w) (m₂ := fun y => if (hole a).Contains y 1 then
      Mem.writeW (fun _ => 0) (a - 8) w y else m₂ y) (mT := mT) hβ hT hP' haP (by omega)
      (fun y hy => by
        have : ¬ (hole a).Contains y 1 := by rw [hole_contains] at hy ⊢; bv_omega
        simp only [this, ite_false]; exact hmP y hy)
      (fun y hy => by simp only [hy, ite_true])
    have ex := congrFun e x
    simp only [ov] at ex
    by_cases hxa : (hole a).Contains x 1
    · have hr : overlay R mR (overlay (hole P) mT m₂) x = mR x := by
        rw [hole_contains] at hxa
        simp only [overlay, (hR x).mpr (by bv_omega), ite_true]
      rw [hr, hRa x hxa]
      simp only [recGhost, hsl, ite_false, retGhost, hxa, ite_true, Option.getD_some, holeMem, ov]
    · have hr : overlay R mR (overlay (hole P) mT m₂) x = overlay (hole P) mT m₂ x := by
        rw [hole_contains] at hxa
        simp only [overlay, (show ¬ R.Contains x 1 by rw [hR]; bv_omega), ite_false]
      rw [hr]
      simp only [recGhost, hsl, ite_false]
      simp only [hxa, ite_false, overlay] at ex
      simp only [overlay]
      rw [← ex]


theorem RecExit.of {lo : Nat} {P P' a : Addr} {β : Ghost} {f w : BitVec 64} {W' : Nat → BitVec 64}
    (hβ : Supp lo P β) (hT : Tot a P β) (hP' : P'.toNat = P.toNat - 8)
    (haP : a.toNat + 8 ≤ P.toNat) (h16 : 16 ≤ a.toNat) : RecExit P a (recGhost β a P' f w W') β f w W' :=
  fun _ _ _ _ hR hmP hRs hRa => recExit_mem hβ hT hP' haP h16 hR hmP hRs hRa

/-- The bytes below the stack pointer `P'` after a call from a function's top
level, at `P' + 8`, that adds a record: the record's slot, whose bytes the
target loses, and `β`'s below. -/
def recGhost₀ (β : Ghost) (P P' : Addr) (f : BitVec 64) (W : Nat → BitVec 64) : Ghost := fun x =>
  if (x - (P - 16)).toNat < 8 then some ((β x).getD (recBytes (P - 16) f W x)) else β.below P' x

/-- `RecExit` where the source's and the target's return addresses are in the same slot. -/
theorem RecExit.top {lo : Nat} {P P' : Addr} {β : Ghost} {f w : BitVec 64} {W' : Nat → BitVec 64}
    (hβ : Supp lo P β) (hP' : P'.toNat = P.toNat - 8) (h16 : 16 ≤ P.toNat) :
    RecExit P P (recGhost₀ β P P' f W') β f w W' := by
  intro m₂ mT mR R hR hmP hRs hRa
  funext x
  simp only [ov]
  by_cases hsl : (x - (P - 16)).toNat < 8
  · simp only [recGhost₀, hsl, ite_true, Option.getD_some]
    congr 1
    simp only [recBytes]
    refine lose_congr _ _ _ ?_
    rw [show overlay R mR (overlay (hole P) mT m₂) x = mR x from by
      simp only [overlay, (hR x).mpr (by omega), ite_true], hRs x hsl]
  · simp only [lose, show ¬ (x - (P - 16)).toNat < 8 * 1 by omega, ite_false]
    by_cases hxa : (hole P).Contains x 1
    · have hr : overlay R mR (overlay (hole P) mT m₂) x = mR x := by
        rw [hole_contains] at hxa
        simp only [overlay, (hR x).mpr (by bv_omega), ite_true]
      have hnb : β.below P' x = none := by
        rw [hole_contains] at hxa
        simp only [Ghost.below, show ¬ x.toNat < P'.toNat by rw [hP']; bv_omega, ite_false]
      rw [hr, hRa x hxa]
      simp only [recGhost₀, hsl, ite_false, hnb, Option.getD_none, hmP x hxa, holeMem, ov]
    · have hnR : ¬ R.Contains x 1 := by rw [hR]; rw [hole_contains] at hxa; bv_omega
      simp only [overlay, hnR, hxa, ite_false, recGhost₀, hsl, Ghost.below]
      split
      · rfl
      · rename_i hlt
        have hP8 : ¬ (P.toNat - 8 ≤ x.toNat ∧ x.toNat < P.toNat) := fun h => hxa (by rw [hole_contains]; bv_omega)
        rw [hβ.none (by rw [hP'] at hlt; omega)]

theorem SimP.call {n : String} {b b' : Prog isa} {σ₀ σ₁ σ₂ σ₀' : State} {t : List Leak}
    (hc : isa.call σ₀ = some σ₁) (h : SimP b b' σ₁ t) (e : Exec isa b σ₁ t σ₂)
    (_hr : isa.ret σ₁ σ₂ = some σ₀') (hs : SpSafe b) (hs' : SpSafe b') :
    SimP (.call n b) (.call n b') σ₀ ((isa.callAddrs σ₀).map .addr ++ t ++ (isa.retAddrs σ₂).map .addr) := by
  rw [call_callEntry] at hc; cases hc
  intro lo a hlo ha
  simp only [Code.x86_64Depth] at hlo
  have hp₁ : (σ₀.callEntry.gpr .rsp).toNat = (σ₀.gpr .rsp).toNat - 8 := by
    rw [State.callEntry_rsp]; bv_omega
  have ha₁ : (a - 8).toNat = a.toNat - 8 := by bv_omega
  obtain ⟨t', k, hin⟩ := h lo (a - 8) (by rw [ha₁]; omega) (by rw [ha₁, hp₁]; omega)
  refine ⟨[Leak.addr (a - 8)] ++ t' ++ [Leak.addr (a - 8)], k + 1, fun f g W V β hβ hT => ?_⟩
  let βi := retGhost β (a) (σ₀.callEntry.gpr .rsp) (W 0)
  have hβi : Supp lo (σ₀.callEntry.gpr .rsp) βi := fun x hx => by
    simp only [βi, retGhost] at hx
    split at hx
    · rename_i hh; rw [hole_contains] at hh; rw [hp₁]; bv_omega
    · exact hβ.below x hx
  have hTi : Tot (a - 8) (σ₀.callEntry.gpr .rsp) βi := fun x h₁ h₂ => by
    simp only [βi, retGhost]
    split
    · exact Option.some_ne_none _
    · rename_i hh
      rw [hole_contains] at hh
      simp only [Ghost.below, show x.toNat < (σ₀.callEntry.gpr .rsp).toNat from h₂, ite_true]
      exact hT x (by bv_omega) (by omega)
  obtain ⟨U, αi, hα, hTα, hin⟩ := hin f g (fun m => W (m + 1)) V βi hβi hTi
  let hv := holeMem β (σ₀.gpr .rsp) (W 0)
  let U₀ : Nat → BitVec 64 := fun m => if m = 0 then hv.readW (σ₀.gpr .rsp - 8) 64 else U (m - 1)
  let α : Ghost := fun x => if (hole (σ₀.gpr .rsp)).Contains x 1 then some 0 else αi x
  have hαS : Supp lo (σ₀.gpr .rsp) α := fun x hx => by
    simp only [α] at hx
    split at hx
    · rename_i hh; rw [hole_contains] at hh; bv_omega
    · have := hα x hx; omega
  have hαT : Tot a (σ₀.gpr .rsp) α := fun x h₁ h₂ => by
    simp only [α]
    split
    · exact Option.some_ne_none _
    · rename_i hh; rw [hole_contains] at hh
      exact hTα x (by omega) (by rw [hp₁]; bv_omega)
  refine ⟨U₀, α, hαS, hαT, fun τ σ' hτ hf hW hC hS e' => ?_⟩
  have hCH : Clear (hole (σ₀.gpr .rsp)) τ := hC.clear_hole (by omega)
  generalize ht : (isa.callAddrs σ₀).map Leak.addr ++ t ++ (isa.retAddrs σ₂).map Leak.addr = T at e'
  cases e' with
  | @call _ _ _ s₁' s₂' _ tb hc' b₂ hr' =>
    rw [call_callEntry] at hc'; cases hc'
    rw [List.append_assoc, List.append_assoc] at ht
    replace ht := ht.symm
    have ht' := List.append_cancel_left ht
    have hs₁ : ((τ.src (σ₀.gpr .rsp) g α U₀).callEntry).gpr .rsp = σ₀.callEntry.gpr .rsp := by
      simp only [State.callEntry_rsp, src_gpr_rsp]
    obtain rfl := (Exec.trace_prefix e _ _ b₂ hs (fun m hm => by
      rw [UpperLock.call_syms (call_callEntry _), UpperLock.call_syms (call_callEntry _), src_syms,
        hS m (by simpa [UpperLock.inames] using hm)]) hs₁.symm ht'.symm)
    have hτ₁ : (τ.src (σ₀.gpr .rsp) g α U₀).callEntry =
        (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).src (σ₀.callEntry.gpr .rsp) g αi U := by
      refine eq_src (by simp only [State.callEntry_rsp, src_gpr_rsp])
        (by rw [State.callEntry_gpr _ (by decide), src_gpr_rbp])
        (by funext m; simp [State.callEntry, U₀]) ?_
        (fun r h₁ h₂ => by
          rw [State.callEntry_gpr _ h₁, src_gpr, State.over_gpr, State.callEntry_gpr _ h₁, ite_eq_right h₂,
            ite_eq_right h₁])
        rfl
      simp only [State.callEntry_mem, src_gpr_rsp, src_mem, src_unknowns, U₀, ite_true, State.over_mem]
      rw [writeW_readW_hole]
      funext x
      simp only [ov, overlay, hole_contains, Mem.writeW, Mem.write, hτ]
      split
      · rename_i hx
        have := hlo
        rw [hα.none (by rw [hp₁]; bv_omega)]; rfl
      · rename_i hx
        simp only [α, hole_contains, hx, ite_false]
        split
        · rename_i hx'
          obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.mp (hTα x (by bv_omega) (by rw [hp₁]; bv_omega))
          simp only [hv', Option.getD_some]
        · rfl
    rw [hτ₁] at b₂ hr'
    have hrsp₁ : (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).gpr .rsp = a - 8 := by
      simp only [State.over_gpr, State.callEntry_rsp, hτ]
    obtain ⟨τ₂', eb, rfl, hW₂, hf₂, hA₂⟩ := hin (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv) s₂' hrsp₁
      (by rw [State.over_gpr, State.callEntry_gpr _ (by decide), hf])
      (by simp only [State.over_unknowns, State.callEntry, hW])
      ((hC.congr rfl rfl).mono (Nat.le_refl _) (by rw [hp₁]; omega))
      (fun m hm => by
        show σ₀.syms m = τ.syms m
        exact hS m (by simpa [UpperLock.inames] using hm)) b₂
    have hd : b'.x86_64Depth < 2 ^ 64 := by have := (σ₀.gpr .rsp).isLt; omega
    have hB : (below (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv |>.gpr .rsp) b'.x86_64Depth).Disjoint
        (hole (σ₀.gpr .rsp)) := by
      intro x hx hx'
      rw [hrsp₁] at hx
      simp only [Region.Contains] at hx
      rw [hole_contains] at hx'
      bv_omega
    have ex := Exec.over (hv := τ.callEntry.mem) eb hs' hd hCH hB
    rw [State.over_over, State.over_self] at ex
    have hfr := Exec.stackFrame hs' eb hd
    have hkeep : ∀ x, (∀ r ∈ τ.wr, ¬ r.Contains x 1) → ¬ (below (a - 8) b'.x86_64Depth).Contains x 1 →
        τ₂'.mem x = (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).mem x := fun x h₁ h₂ =>
      hfr x (by
        intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h₁ r hr
        · rw [hrsp₁]; exact h₂)
    -- a byte of the frame between the two stack pointers
    have hkeep' : ∀ x, lo ≤ x.toNat → x.toNat < (σ₀.gpr .rsp).toNat → a.toNat - 8 ≤ x.toNat →
        τ₂'.mem x = (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).mem x := fun x h₁ h₂ h₃ =>
      hkeep x (fun r hr hx => hC r (List.mem_append_right _ hr) x hx ⟨h₁, h₂⟩)
        (by simp only [Region.Contains]; bv_omega)
    simp only [isa, ret] at hr'
    split at hr' <;> [skip; cases hr']
    cases hr'
    refine ⟨(τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8), ?_, ?_, ?_, ?_, ?_⟩
    · have hret : isa.ret τ.callEntry (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem) =
          some ((τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8)) := by
        simp only [isa, ret, State.over_gpr, State.over_mem]
        refine ite_eq_left ⟨by rw [hA₂, State.callEntry_rsp, hτ], ?_⟩
        rw [hA₂, State.callEntry_rsp, hτ]
        refine Mem.readW_congr fun j hj => ?_
        have hj8 : j < 8 := by simpa using hj
        have hnh : ¬ (hole (σ₀.gpr .rsp)).Contains (a - 8 + BitVec.ofNat 64 j) 1 := by
          rw [hole_contains]; bv_omega
        simp only [overlay, hnh, ite_false]
        rw [hkeep' _ (by bv_omega) (by bv_omega) (by bv_omega)]
        simp only [State.over_mem, overlay, hnh, ite_false]
      have hx := Exec.call (name := n) (call_callEntry τ) ex hret
      have htr : (isa.callAddrs τ).map Leak.addr ++ t' ++
          (isa.retAddrs (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem)).map Leak.addr =
          [Leak.addr (a - 8)] ++ t' ++ [Leak.addr (a - 8)] := by
        simp only [State.over_gpr, hτ, hA₂, List.map_cons, List.map_nil]
      rwa [htr] at hx
    · refine eq_src (by simp only [State.setReg, ite_true, src_gpr_rsp, State.callEntry_rsp, BitVec.sub_add_cancel])
        (by simp only [State.setReg, src_gpr_rbp]; rfl) rfl ?_
        (fun r h₁ h₂ => by simp only [State.setReg, h₁, ite_false, src_gpr, h₂, State.over_gpr]) rfl
      simp only [State.setReg, src_mem, State.over_mem]
      funext x
      simp only [ov, overlay]
      by_cases hxp : (hole (σ₀.gpr .rsp)).Contains x 1
      · have hx' := hxp
        rw [hole_contains] at hx'
        have hβx : βi x = none := by
          simp only [βi, retGhost, hole_contains, show ¬ (x - (a - 8)).toNat < 8 by bv_omega, ite_false]
          exact Ghost.below_none (by rw [hp₁]; bv_omega)
        rw [hβx, hkeep' x (by bv_omega) (by bv_omega) (by bv_omega)]
        simp only [hxp, ite_true, Option.getD_none, State.over_mem, overlay, hv, holeMem, ov]
        obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.mp (hT x (by bv_omega) (by bv_omega))
        simp only [hv', Option.getD_some]
      · simp only [hxp, ite_false]
        by_cases hxa : (hole a).Contains x 1
        · have hx' := hxa
          rw [hole_contains] at hx'
          simp only [βi, retGhost, hxa, ite_true, Option.getD_some, holeMem, ov]
          rw [hkeep' x (by bv_omega) (by bv_omega) (by bv_omega)]
          simp only [State.over_mem, overlay, hxp, ite_false, State.callEntry_mem, hτ, hW]
          congr 1
          simp only [Mem.writeW, Mem.write, hx', ite_true, show 64 / 8 = 8 from rfl]
        · simp only [βi, retGhost, hxa, ite_false, Ghost.below]
          split
          · rfl
          · rename_i hlt
            rw [hole_contains] at hxp
            rw [hβ.none (by rw [hp₁] at hlt; bv_omega)]
    · funext m
      simp only [State.setReg, State.over_unknowns, hW₂, Nat.add_assoc]
    · simp only [State.setReg, State.over_gpr, hf₂]; rfl
    · simp only [State.setReg, ite_true, State.over_gpr, hA₂, BitVec.sub_add_cancel]


theorem addrs_srcT {p g : BitVec 64} {α : Ghost} {i : Instr} (hi : plainT i = true) (τ : State)
    (U : Nat → BitVec 64) : isa.addrs i (τ.src p g α U) = isa.addrs i τ := by
  cases i <;> simp only [plainT, Bool.false_eq_true] at hi
  case callr => rfl
  case callm m =>
    simp only [Bool.and_eq_true] at hi
    show [(τ.src p g α U).ea m] = [τ.ea m]
    simp only [State.src]
    rw [ea_setQ hi.2, ea_setQ hi.1]
    rfl

theorem icall_src {lo : Nat} {p : Addr} {α : Ghost} (hα : Supp lo p α) (hlo : lo ≤ p.toNat) {τ : State}
    (hC : Clr lo p τ) {i : Instr} {g : BitVec 64} {U : Nat → BitVec 64} (hi : plainT i = true) :
    isa.icall i (τ.src p g α U) = isa.icall i τ := by
  cases i <;> simp only [plainT, Bool.false_eq_true] at hi
  case callr r =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    show some ((τ.src p g α U).gpr r) = some (τ.gpr r)
    rw [src_gpr, ite_eq_right hi.2, ite_eq_right hi.1]
  case callm m =>
    simp only [Bool.and_eq_true] at hi
    show (τ.src p g α U).load64 ((τ.src p g α U).ea m) = τ.load64 (τ.ea m)
    simp only [State.src]
    rw [ea_setQ hi.2, ea_setQ hi.1]
    have e₁ : (((τ.gh α U).setReg .rsp p).setReg .rbp g).load64 = (τ.gh α U).load64 := rfl
    have e₂ : (τ.gh α U).ea m = τ.ea m := rfl
    rw [e₁, e₂, gh_patch hα hlo]
    exact load64_patch (hC.clear hlo) _

theorem SimP.icall {i : Instr} {n : String} {b b' x x' : Prog isa} {σ₀ σ₁ σ₂ σ₀' : State} {t : List Leak}
    (hpi : plainT i = true) (_hi : isa.icall i σ₀ = some (isa.fnAddr σ₀ n)) (hc : isa.call σ₀ = some σ₁) (h : SimP b b' σ₁ t) (e : Exec isa b σ₁ t σ₂)
    (_hr : isa.ret σ₁ σ₂ = some σ₀') (hs : SpSafe b) (hs' : SpSafe b') :
    SimP (.icall i n b x) (.icall i n b' x') σ₀ ((isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) ::
      ((isa.callAddrs σ₀).map .addr ++ t ++ (isa.retAddrs σ₂).map .addr)) := by
  rw [call_callEntry] at hc; cases hc
  intro lo a hlo ha
  simp only [Code.x86_64Depth] at hlo
  replace hlo : lo + (b'.x86_64Depth + 8) ≤ a.toNat := by omega
  have hp₁ : (σ₀.callEntry.gpr .rsp).toNat = (σ₀.gpr .rsp).toNat - 8 := by
    rw [State.callEntry_rsp]; bv_omega
  have ha₁ : (a - 8).toNat = a.toNat - 8 := by bv_omega
  obtain ⟨t', k, hin⟩ := h lo (a - 8) (by rw [ha₁]; omega) (by rw [ha₁, hp₁]; omega)
  refine ⟨(isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) ::
    ([Leak.addr (a - 8)] ++ t' ++ [Leak.addr (a - 8)]), k + 1, fun f g W V β hβ hT => ?_⟩
  let βi := retGhost β (a) (σ₀.callEntry.gpr .rsp) (W 0)
  have hβi : Supp lo (σ₀.callEntry.gpr .rsp) βi := fun x hx => by
    simp only [βi, retGhost] at hx
    split at hx
    · rename_i hh; rw [hole_contains] at hh; rw [hp₁]; bv_omega
    · exact hβ.below x hx
  have hTi : Tot (a - 8) (σ₀.callEntry.gpr .rsp) βi := fun x h₁ h₂ => by
    simp only [βi, retGhost]
    split
    · exact Option.some_ne_none _
    · rename_i hh
      rw [hole_contains] at hh
      simp only [Ghost.below, show x.toNat < (σ₀.callEntry.gpr .rsp).toNat from h₂, ite_true]
      exact hT x (by bv_omega) (by omega)
  obtain ⟨U, αi, hα, hTα, hin⟩ := hin f g (fun m => W (m + 1)) V βi hβi hTi
  let hv := holeMem β (σ₀.gpr .rsp) (W 0)
  let U₀ : Nat → BitVec 64 := fun m => if m = 0 then hv.readW (σ₀.gpr .rsp - 8) 64 else U (m - 1)
  let α : Ghost := fun x => if (hole (σ₀.gpr .rsp)).Contains x 1 then some 0 else αi x
  have hαS : Supp lo (σ₀.gpr .rsp) α := fun x hx => by
    simp only [α] at hx
    split at hx
    · rename_i hh; rw [hole_contains] at hh; bv_omega
    · have := hα x hx; omega
  have hαT : Tot a (σ₀.gpr .rsp) α := fun x h₁ h₂ => by
    simp only [α]
    split
    · exact Option.some_ne_none _
    · rename_i hh; rw [hole_contains] at hh
      exact hTα x (by omega) (by rw [hp₁]; bv_omega)
  refine ⟨U₀, α, hαS, hαT, fun τ σ' hτ hf hW hC hS e' => ?_⟩
  have hCH : Clear (hole (σ₀.gpr .rsp)) τ := hC.clear_hole (by omega)
  generalize ht : (isa.addrs i σ₀).map Leak.addr ++ .addr (isa.fnAddr σ₀ n) ::
    ((isa.callAddrs σ₀).map Leak.addr ++ t ++ (isa.retAddrs σ₂).map Leak.addr) = T at e'
  cases e' with
  | icallNext hi₂ hne₂ x₂ =>
    exfalso
    obtain ⟨a₂, rest, hi₂', ht₂⟩ := UpperLock.icall_trace x₂
    rw [hi₂] at hi₂'; cases hi₂'
    rw [ht₂] at ht
    obtain ⟨-, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
    simp only [List.cons.injEq, Leak.addr.injEq] at ht
    apply hne₂
    rw [← ht.1]; show σ₀.syms n = τ.syms n; exact hS n (List.mem_cons_self ..)
  | @icall _ _ _ _ _ s₁' s₂' _ tb hi' hc' b₂ hr' =>
    rw [call_callEntry] at hc'; cases hc'
    simp only [List.append_assoc] at ht
    replace ht := ht.symm
    obtain ⟨hai, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
    simp only [List.cons.injEq] at ht
    obtain ⟨-, ht⟩ := ht
    have ht' := List.append_cancel_left ht
    have hs₁ : ((τ.src (σ₀.gpr .rsp) g α U₀).callEntry).gpr .rsp = σ₀.callEntry.gpr .rsp := by
      simp only [State.callEntry_rsp, src_gpr_rsp]
    obtain rfl := (Exec.trace_prefix e _ _ b₂ hs (fun m hm => by
      rw [UpperLock.call_syms (call_callEntry _), UpperLock.call_syms (call_callEntry _), src_syms,
        hS m (by simp [UpperLock.inames, hm])]) hs₁.symm ht'.symm)
    have hτ₁ : (τ.src (σ₀.gpr .rsp) g α U₀).callEntry =
        (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).src (σ₀.callEntry.gpr .rsp) g αi U := by
      refine eq_src (by simp only [State.callEntry_rsp, src_gpr_rsp])
        (by rw [State.callEntry_gpr _ (by decide), src_gpr_rbp])
        (by funext m; simp [State.callEntry, U₀]) ?_
        (fun r h₁ h₂ => by
          rw [State.callEntry_gpr _ h₁, src_gpr, State.over_gpr, State.callEntry_gpr _ h₁, ite_eq_right h₂,
            ite_eq_right h₁])
        rfl
      simp only [State.callEntry_mem, src_gpr_rsp, src_mem, src_unknowns, U₀, ite_true, State.over_mem]
      rw [writeW_readW_hole]
      funext x
      simp only [ov, overlay, hole_contains, Mem.writeW, Mem.write, hτ]
      split
      · rename_i hx
        have := hlo
        rw [hα.none (by rw [hp₁]; bv_omega)]; rfl
      · rename_i hx
        simp only [α, hole_contains, hx, ite_false]
        split
        · rename_i hx'
          obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.mp (hTα x (by bv_omega) (by rw [hp₁]; bv_omega))
          simp only [hv', Option.getD_some]
        · rfl
    rw [hτ₁] at b₂ hr'
    have hrsp₁ : (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).gpr .rsp = a - 8 := by
      simp only [State.over_gpr, State.callEntry_rsp, hτ]
    obtain ⟨τ₂', eb, rfl, hW₂, hf₂, hA₂⟩ := hin (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv) s₂' hrsp₁
      (by rw [State.over_gpr, State.callEntry_gpr _ (by decide), hf])
      (by simp only [State.over_unknowns, State.callEntry, hW])
      ((hC.congr rfl rfl).mono (Nat.le_refl _) (by rw [hp₁]; omega))
      (fun m hm => by
        show σ₀.syms m = τ.syms m
        exact hS m (by simp [UpperLock.inames, hm])) b₂
    have hd : b'.x86_64Depth < 2 ^ 64 := by have := (σ₀.gpr .rsp).isLt; omega
    have hB : (below (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv |>.gpr .rsp) b'.x86_64Depth).Disjoint
        (hole (σ₀.gpr .rsp)) := by
      intro x hx hx'
      rw [hrsp₁] at hx
      simp only [Region.Contains] at hx
      rw [hole_contains] at hx'
      bv_omega
    have ex := Exec.over (hv := τ.callEntry.mem) eb hs' hd hCH hB
    rw [State.over_over, State.over_self] at ex
    have hfr := Exec.stackFrame hs' eb hd
    have hkeep : ∀ x, (∀ r ∈ τ.wr, ¬ r.Contains x 1) → ¬ (below (a - 8) b'.x86_64Depth).Contains x 1 →
        τ₂'.mem x = (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).mem x := fun x h₁ h₂ =>
      hfr x (by
        intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h₁ r hr
        · rw [hrsp₁]; exact h₂)
    -- a byte of the frame between the two stack pointers
    have hkeep' : ∀ x, lo ≤ x.toNat → x.toNat < (σ₀.gpr .rsp).toNat → a.toNat - 8 ≤ x.toNat →
        τ₂'.mem x = (τ.callEntry.over (hole (σ₀.gpr .rsp)) hv).mem x := fun x h₁ h₂ h₃ =>
      hkeep x (fun r hr hx => hC r (List.mem_append_right _ hr) x hx ⟨h₁, h₂⟩)
        (by simp only [Region.Contains]; bv_omega)
    simp only [isa, ret] at hr'
    split at hr' <;> [skip; cases hr']
    cases hr'
    refine ⟨(τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8), ?_, ?_, ?_, ?_, ?_⟩
    · have hret : isa.ret τ.callEntry (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem) =
          some ((τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem).setReg .rsp (τ₂'.gpr .rsp + 8)) := by
        simp only [isa, ret, State.over_gpr, State.over_mem]
        refine ite_eq_left ⟨by rw [hA₂, State.callEntry_rsp, hτ], ?_⟩
        rw [hA₂, State.callEntry_rsp, hτ]
        refine Mem.readW_congr fun j hj => ?_
        have hj8 : j < 8 := by simpa using hj
        have hnh : ¬ (hole (σ₀.gpr .rsp)).Contains (a - 8 + BitVec.ofNat 64 j) 1 := by
          rw [hole_contains]; bv_omega
        simp only [overlay, hnh, ite_false]
        rw [hkeep' _ (by bv_omega) (by bv_omega) (by bv_omega)]
        simp only [State.over_mem, overlay, hnh, ite_false]
      have hit : isa.icall i τ = some (isa.fnAddr τ n) := by
        rw [← icall_src hαS (by omega) hC hpi]; exact hi'
      have hx := Exec.icall (next := x') hit (call_callEntry τ) ex hret
      have htr : (isa.addrs i τ).map Leak.addr ++ .addr (isa.fnAddr τ n) :: ((isa.callAddrs τ).map Leak.addr ++ t' ++
          (isa.retAddrs (τ₂'.over (hole (σ₀.gpr .rsp)) τ.callEntry.mem)).map Leak.addr) =
          (isa.addrs i σ₀).map Leak.addr ++ .addr (isa.fnAddr σ₀ n) ::
            ([Leak.addr (a - 8)] ++ t' ++ [Leak.addr (a - 8)]) := by
        rw [show isa.addrs i τ = isa.addrs i (τ.src (σ₀.gpr .rsp) g α U₀) from
          (addrs_srcT hpi τ U₀).symm, hai]
        have hn : isa.fnAddr τ n = isa.fnAddr σ₀ n := (hS n (List.mem_cons_self ..)).symm
        rw [hn]
        simp only [State.over_gpr, hτ, hA₂, List.map_cons, List.map_nil]
      rwa [htr] at hx
    · refine eq_src (by simp only [State.setReg, ite_true, src_gpr_rsp, State.callEntry_rsp, BitVec.sub_add_cancel])
        (by simp only [State.setReg, src_gpr_rbp]; rfl) rfl ?_
        (fun r h₁ h₂ => by simp only [State.setReg, h₁, ite_false, src_gpr, h₂, State.over_gpr]) rfl
      simp only [State.setReg, src_mem, State.over_mem]
      funext x
      simp only [ov, overlay]
      by_cases hxp : (hole (σ₀.gpr .rsp)).Contains x 1
      · have hx' := hxp
        rw [hole_contains] at hx'
        have hβx : βi x = none := by
          simp only [βi, retGhost, hole_contains, show ¬ (x - (a - 8)).toNat < 8 by bv_omega, ite_false]
          exact Ghost.below_none (by rw [hp₁]; bv_omega)
        rw [hβx, hkeep' x (by bv_omega) (by bv_omega) (by bv_omega)]
        simp only [hxp, ite_true, Option.getD_none, State.over_mem, overlay, hv, holeMem, ov]
        obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.mp (hT x (by bv_omega) (by bv_omega))
        simp only [hv', Option.getD_some]
      · simp only [hxp, ite_false]
        by_cases hxa : (hole a).Contains x 1
        · have hx' := hxa
          rw [hole_contains] at hx'
          simp only [βi, retGhost, hxa, ite_true, Option.getD_some, holeMem, ov]
          rw [hkeep' x (by bv_omega) (by bv_omega) (by bv_omega)]
          simp only [State.over_mem, overlay, hxp, ite_false, State.callEntry_mem, hτ, hW]
          congr 1
          simp only [Mem.writeW, Mem.write, hx', ite_true, show 64 / 8 = 8 from rfl]
        · simp only [βi, retGhost, hxa, ite_false, Ghost.below]
          split
          · rfl
          · rename_i hlt
            rw [hole_contains] at hxp
            rw [hβ.none (by rw [hp₁] at hlt; bv_omega)]
    · funext m
      simp only [State.setReg, State.over_unknowns, hW₂, Nat.add_assoc]
    · simp only [State.setReg, State.over_gpr, hf₂]; rfl
    · simp only [State.setReg, ite_true, State.over_gpr, hA₂, BitVec.sub_add_cancel]


theorem SimP.icallNext {i : Instr} {n n' : String} {b b' b₁ b₁' x x' : Prog isa} {σ₀ σ₀' : State} {a : Addr}
    {t : List Leak} (hpi : plainT i = true) (hi : isa.icall i σ₀ = some a) (hne : a ≠ isa.fnAddr σ₀ n)
    (h : SimP (.icall i n' b₁ x) (.icall i n' b₁' x') σ₀ t) (e : Exec isa (.icall i n' b₁ x) σ₀ t σ₀') :
    SimP (.icall i n b (.icall i n' b₁ x)) (.icall i n b' (.icall i n' b₁' x')) σ₀ t := by
  intro lo A hlo hA
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, hin⟩ := h lo A (by simp only [Code.x86_64Depth]; omega) hA
  refine ⟨t', k, fun f g W V β hβ hT => ?_⟩
  obtain ⟨U, α, hα, hTα, hin⟩ := hin f g W V β hβ hT
  refine ⟨U, α, hα, hTα, fun τ σ' hτ hf hW hC hS e' => ?_⟩
  obtain ⟨a₀, rest₀, hi₀, ht₀⟩ := UpperLock.icall_trace e
  rw [hi] at hi₀; cases hi₀
  cases e' with
  | icall hi' _ _ _ =>
    exfalso
    simp only [List.append_assoc] at ht₀
    obtain ⟨-, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht₀
    simp only [List.cons.injEq, Leak.addr.injEq] at ht
    apply hne
    rw [← ht.1]; show τ.syms n = σ₀.syms n; exact (hS n (List.mem_cons_self ..)).symm
  | icallNext hi₂ hne₂ x₂ =>
    obtain ⟨τ', ex, rfl, hu, hf', hA'⟩ := hin τ σ' hτ hf hW hC
      (fun m hm => hS m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) x₂
    refine ⟨τ', Exec.icallNext ?_ hne₂ ex, rfl, hu, hf', hA'⟩
    rw [← icall_src hα (by omega) hC hpi]; exact hi₂


/-! ## The run of `framedP c` -/

namespace FramedP
open Framed (recTop recTop_gpr popOne popOne_gpr pop_popOne popOne_rd popOne_wr popOne_mem)

/-- The frame record, and the return address above it. -/
def recRegion (s : State) : Region := ⟨s.gpr .rsp - 8, 16⟩

/-- The state `framedP c` runs `c` from, but with the memory and the regions of `s`. -/
def inner (s : State) : State := ((recTop s).withRegions s.rd s.wr).over (recRegion s) s.mem

/-- `c`'s run from `inner s`, in `framedP`'s frame. -/
def wide (s u : State) : State := (u.over (recRegion s) (recTop s).mem).withRegions (recTop s).rd (recTop s).wr

/-- The state `framedP c` ends in, from the state `u` its code `c` ends in when it runs from `inner s`. -/
def fEnd (s u : State) : State := popOne .rbp (wide s u)

/-- The trace of `framedP c` from a state whose `rsp` is `sp`, of a run of `c` whose trace is `t`. -/
def fTrace (sp : Addr) (t : List Leak) : List Leak := [.addr (sp - 8)] ++ t ++ [.addr (sp - 8)]

@[simp] theorem recTop_rd (s : State) : (recTop s).rd = s.rd := by
  simp [recTop, State.setReg, pushed, pushRegs]

theorem recTop_wr (s : State) : (recTop s).wr = ⟨s.gpr .rsp - 8, 8⟩ :: s.wr := by
  simp [recTop, State.setReg, pushed]

theorem recTop_mem (s : State) : (recTop s).mem = s.mem.writeW (s.gpr .rsp - 8) (s.gpr .rbp) := by
  simp [recTop, pushed, pushRegs, State.setReg]

theorem recTop_unknowns (s : State) : (recTop s).unknowns = s.unknowns := by
  simp [recTop, pushed, pushRegs, State.setReg]

theorem recTop_mem_out (s : State) {x : Addr} (hx : ¬ (x - (s.gpr .rsp - 8)).toNat < 8) :
    (recTop s).mem x = s.mem x := by
  rw [recTop_mem]; simp only [Mem.writeW, Mem.write, show 64 / 8 = 8 from rfl, hx, ite_false]

theorem inner_gpr (s : State) (q : Reg) :
    (inner s).gpr q = if q = .rbp then s.gpr .rsp - 8 else if q = .rsp then s.gpr .rsp - 8 else s.gpr q :=
  recTop_gpr s q

@[simp] theorem inner_rd (s : State) : (inner s).rd = s.rd := rfl
@[simp] theorem inner_wr (s : State) : (inner s).wr = s.wr := rfl
@[simp] theorem inner_unknowns (s : State) : (inner s).unknowns = s.unknowns := recTop_unknowns s
@[simp] theorem inner_syms (s : State) : (inner s).syms = s.syms := rfl

theorem inner_mem (s : State) : (inner s).mem = s.mem := by
  funext x
  simp only [inner, State.over_mem, overlay]
  split
  · rfl
  · rename_i hx
    simp only [State.withRegions_mem]
    exact recTop_mem_out s (by simp only [recRegion, Region.Contains] at hx; bv_omega)

theorem inner_over (s : State) : (inner s).over (recRegion s) (recTop s).mem = (recTop s).withRegions s.rd s.wr := by
  rw [inner, State.over_over]
  exact State.over_self _

theorem fEnd_gpr (s u : State) (q : Reg) :
    (fEnd s u).gpr q = if q = .rsp then u.gpr .rsp + 8 else if q = .rbp then
      (overlay (recRegion s) (recTop s).mem u.mem).readW (u.gpr .rsp) 64 else u.gpr q := by
  simp only [fEnd, popOne_gpr, wide, State.withRegions_gpr, State.over_gpr, State.withRegions_mem, State.over_mem]

@[simp] theorem fEnd_rd (s u : State) : (fEnd s u).rd = s.rd := by
  simp [fEnd, wide, popOne_rd]
@[simp] theorem fEnd_wr (s u : State) : (fEnd s u).wr = s.wr := by
  simp [fEnd, wide, popOne_wr, recTop_wr]
theorem fEnd_mem (s u : State) :
    (fEnd s u).mem = lose (overlay (recRegion s) (recTop s).mem u.mem) (u.gpr .rsp) (8 * 1) u.unknowns := rfl
theorem fEnd_unknowns (s u : State) : (fEnd s u).unknowns = fun n => u.unknowns (n + 2 * 1) := rfl

/-- A run of `c` from `inner s` is one of `framedP c` from `s`. -/
theorem run {c : Prog isa} {s : State} {t : List Leak} {u : State} (hn : 8 ≤ (s.gpr .rsp).toNat)
    (hc : SpSafe c) (hd : c.x86_64Depth < 2 ^ 64) (hC : Clear (recRegion s) s)
    (hB : (below (s.gpr .rsp - 8) c.x86_64Depth).Disjoint (recRegion s))
    (he : Exec isa c (inner s) t u) (hsp : u.gpr .rsp = s.gpr .rsp - 8) :
    Exec isa (framedP c) s (fTrace (s.gpr .rsp) t) (fEnd s u) := by
  have hp₁ : isa.push (.push [.rbp]) s = some (pushed [.rbp] s) :=
    push_pushed (by simp) (by simp) (by simp; omega)
  have hb : execBlock isa [.mov .rbp (.reg .rsp)] (pushed [.rbp] s) = some (recTop s, []) := rfl
  have hbody : Exec isa c (recTop s) t (wide s u) := by
    have e := Exec.over (hv := (recTop s).mem) he hc hd hC (by rw [inner_gpr]; exact hB)
    rw [inner_over] at e
    have e2 := Exec.widen (rd := (recTop s).rd) (wr := (recTop s).wr) e
      (Covers.of_mem fun r hr => by
        simp only [State.withRegions_rd, State.withRegions_wr, List.mem_append] at hr
        simp only [recTop_rd, recTop_wr, List.mem_append, List.mem_cons]
        rcases hr with h | h <;> simp [h])
      (Covers.of_mem fun r hr => by
        simp only [State.withRegions_wr] at hr
        simp only [recTop_wr, List.mem_cons]; simp [hr])
    rwa [State.withRegions_withRegions, State.withRegions_self] at e2
  have hq : isa.pop (.pop .rbp 1) (pushed [.rbp] s) (wide s u) = some (popOne .rbp (wide s u)) := by
    refine pop_popOne (by decide) ?_ ?_ ?_
    · simp only [wide, State.withRegions_gpr, State.over_gpr, hsp, pushed_rsp, List.length_singleton]; rfl
    · simp only [wide, State.withRegions_wr, recTop_wr, pushed_wr, List.length_singleton]; rfl
    · rw [pushed_wr, pushed_rsp]; rfl
  have e := Exec.frame hp₁ (Exec.seq (Exec.block hb) hbody) hq
  have ht : fTrace (s.gpr .rsp) t = (isa.addrs (.push [.rbp]) s).map Leak.addr ++ ([] ++ t) ++
      (isa.addrs (.pop .rbp 1) (wide s u)).map Leak.addr := by
    simp only [fTrace, addrs, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
      wide, State.withRegions_gpr, State.over_gpr, List.nil_append, hsp]
    simp
  rw [ht]; exact e

end FramedP


theorem with_eq_rdwr {σ T : State} (hrd : σ.rd = T.rd) (hwr : σ.wr = T.wr)
    (h : { σ with gpr := T.gpr, mem := T.mem, unknowns := T.unknowns, rd := T.rd, wr := T.wr } = T) :
    { σ with gpr := T.gpr, mem := T.mem, unknowns := T.unknowns } = T := by
  rw [← hrd, ← hwr] at h; exact h

theorem fEnd_with (s u : State) (H : Region) (m : Mem) (p g q x : BitVec 64) (α : Ghost) (V : Nat → BitVec 64) :
    { (u.src p g α V).setReg .rsp q with
        gpr := ((FramedP.fEnd s (u.over H m)).setReg .rsp x).gpr,
        mem := ((FramedP.fEnd s (u.over H m)).setReg .rsp x).mem,
        unknowns := ((FramedP.fEnd s (u.over H m)).setReg .rsp x).unknowns,
        rd := ((FramedP.fEnd s (u.over H m)).setReg .rsp x).rd,
        wr := ((FramedP.fEnd s (u.over H m)).setReg .rsp x).wr } =
      (FramedP.fEnd s (u.over H m)).setReg .rsp x := rfl

/-- The end of the step of a call that adds a record: from the run of the
callee's body, the run of the recorded call, and how its end relates to the
source's. -/
theorem callRec_end {n : String} {b' : Prog isa} {τ τ₂' : State} {lo : Nat} {a P : Addr} {f g : BitVec 64}
    {W V : Nat → BitVec 64} {β βi : Ghost} {t' : List Leak} {k : Nat} {hv : Mem}
    (hs' : SpSafe b') (hlo : lo + (b'.x86_64Depth + 8 + 8) ≤ a.toNat) (ha : a.toNat ≤ P.toNat)
    (hex : RecExit P a βi β f (W 0) (fun m => W (m + k + 1))) (hhv : hv = holeMem β P (W 0))
    (hτ : τ.gpr .rsp = a) (hf : τ.gpr .rbp = f) (hW : τ.unknowns = W) (hC : Clr lo P τ)
    (eb : Exec isa b' ((FramedP.inner τ.callEntry).over (hole P) hv) t' τ₂')
    (hW₂ : τ₂'.unknowns = fun m => W (m + k + 1)) (hA₂ : τ₂'.gpr .rsp = a - 16) :
    ∃ τ', Exec isa (.call n (framedP b')) τ ([Leak.addr (a - 8)] ++ FramedP.fTrace (a - 8) t' ++
        [Leak.addr (a - 8)]) τ' ∧
      (τ₂'.src (P - 8) g βi V).setReg .rsp (P - 8 + 8) =
        τ'.src P g β V ∧
      τ'.unknowns = (fun m => W (m + (k + 3))) ∧ τ'.gpr .rbp = f ∧ τ'.gpr .rsp = a := by
  have hP' : (P - 8).toNat = P.toNat - 8 := by bv_omega
  have hCH : Clear (hole P) τ := hC.clear_hole (by omega)
  have hXs : ((FramedP.inner τ.callEntry).over (hole P) hv).gpr .rsp = a - 16 := by
    rw [State.over_gpr, FramedP.inner_gpr, State.callEntry_rsp, hτ]; simp only [reduceCtorEq, ite_false, ite_true]
    bv_omega
  have hd : b'.x86_64Depth < 2 ^ 64 := by have := P.isLt; omega
  have hB : (below (((FramedP.inner τ.callEntry).over (hole P) hv).gpr .rsp) b'.x86_64Depth).Disjoint (hole P) := by
    intro x hx hx'
    rw [hXs] at hx
    simp only [Region.Contains] at hx
    rw [hole_contains] at hx'
    bv_omega
  have ex := Exec.over (hv := (FramedP.inner τ.callEntry).mem) eb hs' hd hCH hB
  rw [State.over_over, State.over_self] at ex
  have hfr := Exec.stackFrame hs' eb hd
  have hkeep' : ∀ x, lo ≤ x.toNat → x.toNat < P.toNat → a.toNat - 16 ≤ x.toNat →
      τ₂'.mem x = ((FramedP.inner τ.callEntry).over (hole P) hv).mem x := fun x h₁ h₂ h₃ =>
    hfr x (by
      intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact fun hx => hC r (List.mem_append_right _ hr) x hx ⟨h₁, h₂⟩
      · rw [hXs]; simp only [Region.Contains]; bv_omega)
  have hu₁ : (τ₂'.over (hole P) (FramedP.inner τ.callEntry).mem).gpr .rsp = τ.callEntry.gpr .rsp - 8 := by
    rw [State.over_gpr, hA₂, State.callEntry_rsp, hτ]; bv_omega
  have efr := FramedP.run (s := τ.callEntry) (by rw [State.callEntry_rsp, hτ]; bv_omega) hs' hd
    (fun r hr x hx hx' => hC r hr x hx (by
      simp only [FramedP.recRegion, Region.Contains, State.callEntry_rsp, hτ] at hx'; bv_omega))
    (fun x hx hx' => by
      simp only [FramedP.recRegion, Region.Contains, State.callEntry_rsp, hτ] at hx hx'
      have hd' : b'.x86_64Depth + 16 ≤ 2 ^ 64 := by omega_using [hlo, a.isLt]
      generalize a - 8 - 8 = q at hx hx'
      bv_omega_using [hx, hx', hd'])
    ex hu₁
  generalize hu : τ₂'.over (hole P) (FramedP.inner τ.callEntry).mem = u at efr hu₁
  have huM : u.mem = overlay (hole P) τ.callEntry.mem τ₂'.mem := by
    rw [← hu, State.over_mem, FramedP.inner_mem]
  have huU : u.unknowns = fun m => W (m + k + 1) := by rw [← hu, State.over_unknowns, hW₂]
  have huR : ∀ r, u.gpr r = τ₂'.gpr r := fun r => by rw [← hu, State.over_gpr]
  have huS : u.gpr .rsp = a - 16 := by rw [huR, hA₂]
  have hR : ∀ x, (FramedP.recRegion τ.callEntry).Contains x 1 ↔ (x - (a - 16)).toNat < 16 := fun x => by
    simp only [FramedP.recRegion, Region.Contains, State.callEntry_rsp, hτ]
    rw [show a - 8 - 8 = a - 16 by bv_omega]; omega
  have hrt : ∀ x, (x - (a - 16)).toNat < 16 →
      (overlay (FramedP.recRegion τ.callEntry) (Framed.recTop τ.callEntry).mem u.mem) x =
        (Framed.recTop τ.callEntry).mem x := fun x hx => by
    simp only [overlay, (hR x).mpr hx, ite_true]
  have hrtm : ∀ x, ¬ (x - (a - 16)).toNat < 8 → (Framed.recTop τ.callEntry).mem x = τ.callEntry.mem x :=
    fun x hx => FramedP.recTop_mem_out _ (by rw [State.callEntry_rsp, hτ]; bv_omega)
  have hr8 : (FramedP.fEnd τ.callEntry u).gpr .rsp = a - 8 := by
    rw [FramedP.fEnd_gpr, ite_eq_left rfl, huS]; bv_omega
  refine ⟨(FramedP.fEnd τ.callEntry u).setReg .rsp ((FramedP.fEnd τ.callEntry u).gpr .rsp + 8),
    ?_, ?_, ?_, ?_, ?_⟩
  · have hret : isa.ret τ.callEntry (FramedP.fEnd τ.callEntry u) =
        some ((FramedP.fEnd τ.callEntry u).setReg .rsp ((FramedP.fEnd τ.callEntry u).gpr .rsp + 8)) := by
      simp only [isa, ret]
      refine ite_eq_left ⟨by rw [hr8, State.callEntry_rsp, hτ], ?_⟩
      rw [hr8, State.callEntry_rsp, hτ]
      refine Mem.readW_congr fun j hj => ?_
      have hj8 : j < 8 := by simpa using hj
      rw [FramedP.fEnd_mem, huS]
      simp only [lose, show ¬ (a - 8 + BitVec.ofNat 64 j - (a - 16)).toNat < 8 * 1 by bv_omega, ite_false]
      rw [hrt _ (by bv_omega), hrtm _ (by bv_omega)]
    have hx := Exec.call (name := n) (call_callEntry τ) efr hret
    have htr : (isa.callAddrs τ).map Leak.addr ++ FramedP.fTrace (τ.callEntry.gpr .rsp) t' ++
        (isa.retAddrs (FramedP.fEnd τ.callEntry u)).map Leak.addr =
        [Leak.addr (a - 8)] ++ FramedP.fTrace (a - 8) t' ++ [Leak.addr (a - 8)] := by
      simp only [State.callEntry_rsp, hτ, hr8, List.map_cons, List.map_nil]
    rwa [htr] at hx
  · refine eq_src (by simp only [State.setReg, ite_true, src_gpr_rsp, BitVec.sub_add_cancel])
      (by simp only [State.setReg, src_gpr_rbp]; rfl) rfl ?_
      (fun r h₁ h₂ => by
        simp only [State.setReg, h₁, ite_false, src_gpr, h₂, FramedP.fEnd_gpr, huR]) ?_
    · simp only [State.setReg, src_mem, FramedP.fEnd_mem, huS, huU, huM]
      refine hex _ _ _ _ hR (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      · have hx' := hx
        rw [hole_contains] at hx'
        rw [hkeep' x (by bv_omega) (by bv_omega) (by bv_omega)]
        simp only [State.over_mem, overlay, hx, ite_true, hhv]
      · rw [FramedP.recTop_mem]
        simp only [Mem.writeW, Mem.write, State.callEntry_rsp, State.callEntry_gpr _ (show Reg.rbp ≠ .rsp by decide),
          hτ, hf, show a - 8 - 8 = a - 16 by bv_omega, hx, ite_true]
      · have hx' := hx
        rw [hole_contains] at hx'
        rw [hrtm _ (by bv_omega)]
        simp only [State.callEntry_mem, hτ, hW, Mem.writeW, Mem.write, hx', ite_true]
    · obtain ⟨h₁, h₂⟩ := Exec.rdwr eb
      rw [← hu] at *
      refine with_eq_rdwr ?_ ?_ (fEnd_with _ _ _ _ _ _ _ _ _ _)
      · simp only [State.setReg, src_rd, h₁, State.over_rd, FramedP.inner_rd, FramedP.fEnd_rd]
      · simp only [State.setReg, src_wr, h₂, State.over_wr, FramedP.inner_wr, FramedP.fEnd_wr]
  · funext m
    simp only [State.setReg, FramedP.fEnd_unknowns, huU]
    congr 1; omega
  · simp only [State.setReg, reduceCtorEq, ite_false, FramedP.fEnd_gpr, huS, ite_true]
    rw [Framed.overlay_readW_in fun j hj => by
      have : j < 8 := by simpa using hj
      exact (hR _).mpr (by bv_omega)]
    rw [FramedP.recTop_mem, show a - 16 = τ.callEntry.gpr .rsp - 8 by rw [State.callEntry_rsp, hτ]; bv_omega,
      Mem.readW_writeW_self64, State.callEntry_gpr _ (by decide), hf]
  · simp only [State.setReg, ite_true, hr8]
    bv_omega

theorem SimP.callRec {n : String} {b b' : Prog isa} {σ₀ σ₁ σ₂ σ₀' : State} {t : List Leak}
    (hc : isa.call σ₀ = some σ₁) (h : SimP b b' σ₁ t) (e : Exec isa b σ₁ t σ₂)
    (_hr : isa.ret σ₁ σ₂ = some σ₀') (hs : SpSafe b) (hs' : SpSafe b') :
    SimP (.call n b) (.call n (framedP b')) σ₀
      ((isa.callAddrs σ₀).map .addr ++ t ++ (isa.retAddrs σ₂).map .addr) := by
  rw [call_callEntry] at hc; cases hc
  intro lo a hlo ha
  simp only [Code.x86_64Depth, depth_framedP] at hlo
  have hp₁ : (σ₀.callEntry.gpr .rsp).toNat = (σ₀.gpr .rsp).toNat - 8 := by
    rw [State.callEntry_rsp]; bv_omega
  have ha₁ : (a - 16).toNat = a.toNat - 16 := by bv_omega
  obtain ⟨t', k, hin⟩ := h lo (a - 16) (by rw [ha₁]; omega) (by rw [ha₁, hp₁]; omega)
  refine ⟨[Leak.addr (a - 8)] ++ FramedP.fTrace (a - 8) t' ++ [Leak.addr (a - 8)], k + 3,
    fun f g W V β hβ hT => ?_⟩
  obtain ⟨βi, hβi⟩ : ∃ βi, βi = recGhost β a (σ₀.callEntry.gpr .rsp) f (W 0) (fun m => W (m + k + 1)) := ⟨_, rfl⟩
  have hSi : Supp lo (σ₀.callEntry.gpr .rsp) βi := fun x hx => by
    rw [hβi] at hx
    simp only [recGhost] at hx
    split at hx
    · rename_i hh; rw [hp₁]; bv_omega
    · exact retGhost_supp hβ hp₁ (by omega) (by omega) x hx
  have hTi : Tot (a - 16) (σ₀.callEntry.gpr .rsp) βi := fun x h₁ h₂ => by
    rw [hβi]
    simp only [recGhost]
    split
    · exact Option.some_ne_none _
    · rename_i hh
      exact retGhost_tot (a' := a - 8) hT hp₁ (by bv_omega) (by omega)
        (fun y h₁ h₂ => absurd h₂ (by bv_omega)) x (by bv_omega) h₂
  obtain ⟨U, αi, hα, hTα, hin⟩ := hin (a - 16) g (fun m => W (m + 1)) V βi hSi hTi
  obtain ⟨hv, hhv⟩ : ∃ hv, hv = holeMem β (σ₀.gpr .rsp) (W 0) := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Nat → BitVec 64, U₀ = fun m => if m = 0 then hv.readW (σ₀.gpr .rsp - 8) 64 else U (m - 1) :=
    ⟨_, rfl⟩
  refine ⟨U₀, holeOv (σ₀.gpr .rsp) αi, holeOv_supp hα hp₁ (by omega),
    holeOv_tot hTα (by rw [ha₁]; omega) hp₁ (by omega), fun τ σ' hτ hf hW hC hS e' => ?_⟩
  have hCH : Clear (hole (σ₀.gpr .rsp)) τ := hC.clear_hole (by omega)
  generalize ht : (isa.callAddrs σ₀).map Leak.addr ++ t ++ (isa.retAddrs σ₂).map Leak.addr = T at e'
  cases e' with
  | @call _ _ _ s₁' s₂' _ tb hc' b₂ hr' =>
    rw [call_callEntry] at hc'; cases hc'
    rw [List.append_assoc, List.append_assoc] at ht
    replace ht := ht.symm
    have ht' := List.append_cancel_left ht
    have hs₁ : ((τ.src (σ₀.gpr .rsp) g (holeOv (σ₀.gpr .rsp) αi) U₀).callEntry).gpr .rsp =
        σ₀.callEntry.gpr .rsp := by
      simp only [State.callEntry_rsp, src_gpr_rsp]
    obtain rfl := (Exec.trace_prefix e _ _ b₂ hs (fun m hm => by
      rw [UpperLock.call_syms (call_callEntry _), UpperLock.call_syms (call_callEntry _), src_syms,
        hS m (by simpa [UpperLock.inames] using hm)]) hs₁.symm ht'.symm)
    obtain ⟨X, hX⟩ : ∃ X, X = (FramedP.inner τ.callEntry).over (hole (σ₀.gpr .rsp)) hv := ⟨_, rfl⟩
    have hτ₁ : (τ.src (σ₀.gpr .rsp) g (holeOv (σ₀.gpr .rsp) αi) U₀).callEntry =
        X.src (σ₀.callEntry.gpr .rsp) g αi U := by
      rw [hX]
      refine eq_src (by simp only [State.callEntry_rsp, src_gpr_rsp])
        (by rw [State.callEntry_gpr _ (by decide), src_gpr_rbp])
        (by funext m; simp [State.callEntry, hU₀]) ?_
        (fun r h₁ h₂ => by
          rw [State.callEntry_gpr _ h₁, src_gpr, State.over_gpr, FramedP.inner_gpr, ite_eq_right h₂,
            ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₁, State.callEntry_gpr _ h₁])
        rfl
      simp only [State.callEntry_mem, src_gpr_rsp, src_mem, src_unknowns, hU₀, ite_true, State.over_mem,
        FramedP.inner_mem, hτ]
      exact entry_mem hα hp₁ (by omega) (by omega) fun x hx => hTα x (by bv_omega) (by rw [hp₁]; bv_omega)
    rw [hτ₁] at b₂ hr'
    have hXr : ∀ q, X.gpr q = if q = .rbp then a - 16 else if q = .rsp then a - 16 else τ.gpr q := by
      intro q
      rw [hX, State.over_gpr, FramedP.inner_gpr, State.callEntry_rsp, hτ,
        show a - 8 - 8 = a - 16 by bv_omega]
      split
      · rfl
      · split
        · rfl
        · rename_i h₁ h₂; rw [State.callEntry_gpr _ h₂]
    obtain ⟨τ₂', eb, rfl, hW₂, hf₂, hA₂⟩ := hin X s₂' (by rw [hXr]; rfl) (by rw [hXr]; rfl)
      (by rw [hX]; simp only [State.over_unknowns, FramedP.inner_unknowns, State.callEntry, hW])
      ((hC.congr (by rw [hX]; rfl) (by rw [hX]; rfl)).mono (Nat.le_refl _) (by rw [hp₁]; omega))
      (fun m hm => by
        rw [hX]
        show σ₀.syms m = τ.syms m
        exact hS m (by simpa [UpperLock.inames] using hm)) b₂
    simp only [isa, ret] at hr'
    split at hr' <;> [skip; cases hr']
    cases hr'
    rw [hX] at eb
    rw [hβi, State.callEntry_rsp] at *
    simp only [src_gpr_rsp]
    exact callRec_end hs' (by omega) (by omega) (RecExit.of hβ hT (by bv_omega) (by omega) (by omega)) hhv hτ hf hW hC eb hW₂ hA₂


theorem src_self {τ : State} {p g : BitVec 64} (α : Ghost) (U : Nat → BitVec 64) (hp : τ.gpr .rsp = p)
    (hg : τ.gpr .rbp = g) : τ.src p g α U = τ.gh α U := by
  simp only [State.src, setReg_gh, ← hp, setReg_self, ← hg]

theorem entry_mem₀ {lo : Nat} {P P' : Addr} {αi : Ghost} {m hv : Mem} {w : BitVec 64} (hα : Supp lo P' αi)
    (hP' : P'.toNat = P.toNat - 8) (h8 : 8 ≤ P.toNat) :
    (ov αi m).writeW (P - 8) (hv.readW (P - 8) 64) = ov αi (overlay (hole P) hv (m.writeW (P - 8) w)) := by
  rw [writeW_readW_hole]
  funext x
  simp only [ov, overlay]
  split
  · rename_i hx
    rw [hole_contains] at hx
    rw [hα.none (by rw [hP']; bv_omega)]; rfl
  · rename_i hx
    rw [hole_contains] at hx
    simp only [Mem.writeW, Mem.write]
    split
    · rename_i hh; exfalso; apply hx; bv_omega
    · rfl

theorem Sim₀.callRec {n : String} {b b' : Prog isa} {σ₀ σ₁ σ₂ σ₀' : State} {t : List Leak}
    (hc : isa.call σ₀ = some σ₁) (h : SimP b b' σ₁ t) (e : Exec isa b σ₁ t σ₂)
    (_hr : isa.ret σ₁ σ₂ = some σ₀') (hs : SpSafe b) (hs' : SpSafe b') :
    Sim₀ (.call n b) (.call n (framedP b')) σ₀
      ((isa.callAddrs σ₀).map .addr ++ t ++ (isa.retAddrs σ₂).map .addr) := by
  rw [call_callEntry] at hc; cases hc
  intro lo hlo
  simp only [Code.x86_64Depth, depth_framedP] at hlo
  have hp₁ : (σ₀.callEntry.gpr .rsp).toNat = (σ₀.gpr .rsp).toNat - 8 := by
    rw [State.callEntry_rsp]; bv_omega
  have ha₁ : (σ₀.gpr .rsp - 16).toNat = (σ₀.gpr .rsp).toNat - 16 := by bv_omega
  obtain ⟨t', k, hin⟩ := h lo (σ₀.gpr .rsp - 16) (by rw [ha₁]; omega) (by rw [ha₁, hp₁]; omega)
  refine ⟨[Leak.addr (σ₀.gpr .rsp - 8)] ++ FramedP.fTrace (σ₀.gpr .rsp - 8) t' ++ [Leak.addr (σ₀.gpr .rsp - 8)],
    k + 3, fun f W V β hβ => ?_⟩
  obtain ⟨βi, hβi⟩ : ∃ βi, βi = recGhost₀ β (σ₀.gpr .rsp) (σ₀.callEntry.gpr .rsp) f
      (fun m => W (m + k + 1)) := ⟨_, rfl⟩
  have hSi : Supp lo (σ₀.callEntry.gpr .rsp) βi := fun x hx => by
    rw [hβi] at hx
    simp only [recGhost₀] at hx
    split at hx
    · rename_i hh; rw [hp₁]; bv_omega
    · exact hβ.below x hx
  have hTi : Tot (σ₀.gpr .rsp - 16) (σ₀.callEntry.gpr .rsp) βi := fun x h₁ h₂ => by
    rw [hβi]
    simp only [recGhost₀]
    split
    · exact Option.some_ne_none _
    · rename_i hh; exfalso; rw [ha₁] at h₁; rw [hp₁] at h₂; bv_omega
  obtain ⟨U, αi, hα, _, hin⟩ := hin (σ₀.gpr .rsp - 16) f (fun m => W (m + 1)) V βi hSi hTi
  obtain ⟨hv, hhv⟩ : ∃ hv, hv = holeMem β (σ₀.gpr .rsp) (W 0) := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Nat → BitVec 64, U₀ = fun m => if m = 0 then hv.readW (σ₀.gpr .rsp - 8) 64 else U (m - 1) :=
    ⟨_, rfl⟩
  refine ⟨U₀, αi, fun x hx => by have := hα x hx; omega, fun τ σ' hτ hf hW hC hS e' => ?_⟩
  generalize ht : (isa.callAddrs σ₀).map Leak.addr ++ t ++ (isa.retAddrs σ₂).map Leak.addr = T at e'
  rw [← src_self αi U₀ hτ hf] at e'
  cases e' with
  | @call _ _ _ s₁' s₂' _ tb hc' b₂ hr' =>
    rw [call_callEntry] at hc'; cases hc'
    rw [List.append_assoc, List.append_assoc] at ht
    replace ht := ht.symm
    have h₀ : (isa.callAddrs (τ.src (σ₀.gpr .rsp) f αi U₀)).map Leak.addr = (isa.callAddrs σ₀).map Leak.addr := by
      simp only [src_gpr_rsp]
    rw [h₀] at ht
    have ht' := List.append_cancel_left ht
    have hs₁ : ((τ.src (σ₀.gpr .rsp) f αi U₀).callEntry).gpr .rsp = σ₀.callEntry.gpr .rsp := by
      simp only [State.callEntry_rsp, src_gpr_rsp]
    obtain rfl := (Exec.trace_prefix e _ _ b₂ hs (fun m hm => by
      rw [UpperLock.call_syms (call_callEntry _), UpperLock.call_syms (call_callEntry _), src_syms,
        hS m (by simpa [UpperLock.inames] using hm)]) hs₁.symm ht'.symm)
    obtain ⟨X, hX⟩ : ∃ X, X = (FramedP.inner τ.callEntry).over (hole (σ₀.gpr .rsp)) hv := ⟨_, rfl⟩
    have hτ₁ : (τ.src (σ₀.gpr .rsp) f αi U₀).callEntry = X.src (σ₀.callEntry.gpr .rsp) f αi U := by
      rw [hX]
      refine eq_src (by simp only [State.callEntry_rsp, src_gpr_rsp])
        (by rw [State.callEntry_gpr _ (by decide), src_gpr_rbp])
        (by funext m; simp [State.callEntry, hU₀]) ?_
        (fun r h₁ h₂ => by
          rw [State.callEntry_gpr _ h₁, src_gpr, State.over_gpr, FramedP.inner_gpr, ite_eq_right h₂,
            ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₁, State.callEntry_gpr _ h₁])
        rfl
      simp only [State.callEntry_mem, src_gpr_rsp, src_mem, src_unknowns, hU₀, ite_true, State.over_mem,
        FramedP.inner_mem, hτ]
      exact entry_mem₀ hα hp₁ (by omega)
    rw [hτ₁] at b₂ hr'
    have hXr : ∀ q, X.gpr q = if q = .rbp then σ₀.gpr .rsp - 16 else if q = .rsp then σ₀.gpr .rsp - 16
        else τ.gpr q := by
      intro q
      rw [hX, State.over_gpr, FramedP.inner_gpr, State.callEntry_rsp, hτ,
        show σ₀.gpr .rsp - 8 - 8 = σ₀.gpr .rsp - 16 by bv_omega]
      split
      · rfl
      · split
        · rfl
        · rename_i h₁ h₂; rw [State.callEntry_gpr _ h₂]
    obtain ⟨τ₂', eb, rfl, hW₂, hf₂, hA₂⟩ := hin X s₂' (by rw [hXr]; rfl) (by rw [hXr]; rfl)
      (by rw [hX]; simp only [State.over_unknowns, FramedP.inner_unknowns, State.callEntry, hW])
      ((hC.congr (by rw [hX]; rfl) (by rw [hX]; rfl)).mono (Nat.le_refl _) (by rw [hp₁]; omega))
      (fun m hm => by
        rw [hX]
        show σ₀.syms m = τ.syms m
        exact hS m (by simpa [UpperLock.inames] using hm)) b₂
    simp only [isa, ret] at hr'
    split at hr' <;> [skip; cases hr']
    cases hr'
    rw [hX] at eb
    rw [hβi, State.callEntry_rsp] at *
    simp only [src_gpr_rsp]
    obtain ⟨τ', e₁, e₂, e₃, e₄, e₅⟩ := callRec_end (n := n) (g := f) hs' (by omega) (Nat.le_refl _)
      (RecExit.top hβ (by bv_omega) (by omega)) hhv hτ hf hW (hC.mono (Nat.le_refl _) (Nat.le_refl _)) eb hW₂ hA₂
    exact ⟨τ', e₁, by rw [e₂, src_self β V e₅ e₄], e₃⟩


/-! ### Indirect calls with a record, from direct ones -/

/-- A run of an indirect call whose trace says it calls `n`, when `n`'s
address is the one a run's trace gave, is a run of the direct call of `n`. -/
theorem Exec.icall_call {i : Instr} {n : String} {b x : Prog isa} {s s' : State} {T tc : List Leak}
    {σ₀ : State} (e : Exec isa (.icall i n b x) s T s') (hfn : isa.fnAddr s n = isa.fnAddr σ₀ n)
    (ht : T = (isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) :: tc) :
    isa.icall i s = some (isa.fnAddr s n) ∧ (isa.addrs i s).map Leak.addr = (isa.addrs i σ₀).map .addr ∧
      Exec isa (.call n b) s tc s' := by
  cases e with
  | icallNext hi₂ hne₂ x₂ =>
    exfalso
    obtain ⟨a₂, rest, hi₂', ht₂⟩ := UpperLock.icall_trace x₂
    rw [hi₂] at hi₂'; cases hi₂'
    rw [ht₂] at ht
    obtain ⟨-, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
    simp only [List.cons.injEq, Leak.addr.injEq] at ht
    exact hne₂ (ht.1.trans hfn.symm)
  | icall hi' hc' b₂ hr' =>
    obtain ⟨hai, ht⟩ := UpperLock.append_cancel (by simp only [List.length_map]; exact addrs_length _ _ _) ht
    simp only [List.cons.injEq] at ht
    rw [← ht.2]
    exact ⟨hi', hai, .call hc' b₂ hr'⟩

theorem Exec.call_icall {i : Instr} {n : String} {b x : Prog isa} {s s' : State} {t : List Leak}
    (hi : isa.icall i s = some (isa.fnAddr s n)) (e : Exec isa (.call n b) s t s') :
    Exec isa (.icall i n b x) s ((isa.addrs i s).map .addr ++ .addr (isa.fnAddr s n) :: t) s' := by
  cases e with
  | call hc eb hr => exact .icall hi hc eb hr

/-- An indirect call simulates as the direct call of the function it calls does. -/
theorem Sim₀.icallOf {i : Instr} {n : String} {b b' x x' : Prog isa} {σ₀ : State} {tc : List Leak}
    (h : Sim₀ (.call n b) (.call n b') σ₀ tc) :
    Sim₀ (.icall i n b x) (.icall i n b' x') σ₀ ((isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) :: tc) := by
  intro lo hlo
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, hin⟩ := h lo (by simp only [Code.x86_64Depth]; omega)
  refine ⟨(isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) :: t', k, fun f W V β hβ => ?_⟩
  obtain ⟨U, α, hα, hin⟩ := hin f W V β hβ
  refine ⟨U, α, hα, fun τ σ' hτ hf hW hC hS e' => ?_⟩
  have hfn : isa.fnAddr (τ.gh α U) n = isa.fnAddr σ₀ n := by
    show τ.syms n = σ₀.syms n
    exact (hS n (List.mem_cons_self ..)).symm
  obtain ⟨hi', hai, ec⟩ := Exec.icall_call e' hfn rfl
  obtain ⟨τ', et, e₁, e₂⟩ := hin τ σ' hτ hf hW hC
    (fun m hm => hS m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))) ec
  have hiT : isa.icall i τ = some (isa.fnAddr τ n) := by
    rw [← icall_gh hα (by omega) hC (U := U)]; exact hi'
  have hx := Exec.call_icall (x := x') hiT et
  rw [show isa.addrs i τ = isa.addrs i (τ.gh α U) from (addrs_gh (leaksLoad_icall hiT) τ α U).symm, hai,
    show isa.fnAddr τ n = isa.fnAddr (τ.gh α U) n from rfl, hfn] at hx
  exact ⟨τ', hx, e₁, e₂⟩

theorem SimP.icallOf {i : Instr} {n : String} {b b' x x' : Prog isa} {σ₀ : State} {tc : List Leak}
    (hpi : plainT i = true) (h : SimP (.call n b) (.call n b') σ₀ tc) :
    SimP (.icall i n b x) (.icall i n b' x') σ₀ ((isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) :: tc) := by
  intro lo a hlo ha
  simp only [Code.x86_64Depth] at hlo
  obtain ⟨t', k, hin⟩ := h lo a (by simp only [Code.x86_64Depth]; omega) ha
  refine ⟨(isa.addrs i σ₀).map .addr ++ .addr (isa.fnAddr σ₀ n) :: t', k, fun f g W V β hβ hT => ?_⟩
  obtain ⟨U, α, hα, hTα, hin⟩ := hin f g W V β hβ hT
  refine ⟨U, α, hα, hTα, fun τ σ' hτ hf hW hC hS e' => ?_⟩
  have hfn : isa.fnAddr (τ.src (σ₀.gpr .rsp) g α U) n = isa.fnAddr σ₀ n := by
    show τ.syms n = σ₀.syms n
    exact (hS n (List.mem_cons_self ..)).symm
  obtain ⟨hi', hai, ec⟩ := Exec.icall_call e' hfn rfl
  obtain ⟨τ', et, e₁, e₂, e₃, e₄⟩ := hin τ σ' hτ hf hW hC
    (fun m hm => hS m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))) ec
  have hiT : isa.icall i τ = some (isa.fnAddr τ n) := by
    rw [← icall_src hα (by omega) hC hpi (g := g) (U := U)]; exact hi'
  have hx := Exec.call_icall (x := x') hiT et
  rw [show isa.addrs i τ = isa.addrs i (τ.src (σ₀.gpr .rsp) g α U) from (addrs_srcT hpi τ U).symm, hai,
    show isa.fnAddr τ n = isa.fnAddr (τ.src (σ₀.gpr .rsp) g α U) n from rfl, hfn] at hx
  exact ⟨τ', hx, e₁, e₂, e₃, e₄⟩


/-! ### Whole functions -/

/-- Code with records added to some of the `plain` functions it calls runs
as the code without them: at a function's top level (`Sim₀`), and from any
stack pointer below where the code is `plain` (`SimP`). -/
theorem Exec.recs {c : Prog isa} {σ₀ σ₀' : State} {t : List Leak} (e₀ : Exec isa c σ₀ t σ₀') :
    ∀ {c'}, Recs c c' → SpSafe c → noFp c = true → Sim₀ c c' σ₀ t ∧ (plain c = true → SimP c c' σ₀ t) := by
  induction e₀ with
  | block hb =>
    intro c' r _ _
    cases r
    exact ⟨Sim₀.block, fun hp => SimP.block (by simpa only [plain, List.all_eq_true] using hp)⟩
  | @seq a b s₁ s₂ s₃ t₁ t₂ x₁ _ ih₁ ih₂ =>
    intro c' r hs hn
    cases r with
    | seq r₁ r₂ =>
      have hs₁ : SpSafe a := fun i hi => hs i (by simp only [instrs, List.mem_append]; exact .inl hi)
      have hs₂ : SpSafe b := fun i hi => hs i (by simp only [instrs, List.mem_append]; exact .inr hi)
      simp only [noFp, Code.all, Bool.and_eq_true] at hn
      obtain ⟨i₁, j₁⟩ := ih₁ r₁ hs₁ hn.1
      obtain ⟨i₂, j₂⟩ := ih₂ r₂ hs₂ hn.2
      refine ⟨Sim₀.seq i₁ i₂ x₁ hs₁ hn.1, fun hp => ?_⟩
      simp only [plain, Bool.and_eq_true] at hp
      exact SimP.seq (j₁ hp.1) (j₂ hp.2) x₁ hs₁
  | iteT _ _ ih =>
    intro c' r hs hn
    cases r with
    | ite r₁ r₂ =>
      simp only [noFp, Code.all, Bool.and_eq_true] at hn
      obtain ⟨i₁, j₁⟩ := ih r₁ (fun i hi => hs i (by simp only [instrs, List.mem_append]; exact .inl hi)) hn.1
      refine ⟨Sim₀.iteT i₁, fun hp => ?_⟩
      simp only [plain, Bool.and_eq_true] at hp
      exact SimP.iteT (j₁ hp.1)
  | iteF _ _ ih =>
    intro c' r hs hn
    cases r with
    | ite r₁ r₂ =>
      simp only [noFp, Code.all, Bool.and_eq_true] at hn
      obtain ⟨i₂, j₂⟩ := ih r₂ (fun i hi => hs i (by simp only [instrs, List.mem_append]; exact .inr hi)) hn.2
      refine ⟨Sim₀.iteF i₂, fun hp => ?_⟩
      simp only [plain, Bool.and_eq_true] at hp
      exact SimP.iteF (j₂ hp.2)
  | loopExit x _ ih =>
    intro c' r hs hn
    cases r with
    | loop r₁ =>
      obtain ⟨i₁, j₁⟩ := ih r₁ hs hn
      exact ⟨Sim₀.loopExit i₁ x hs, fun hp => SimP.loopExit (j₁ hp) x hs⟩
  | loopNext x _ _ ih ihl =>
    intro c' r hs hn
    cases r with
    | loop r₁ =>
      obtain ⟨i₁, j₁⟩ := ih r₁ hs hn
      obtain ⟨i₂, j₂⟩ := ihl (.loop r₁) hs hn
      exact ⟨Sim₀.loopNext i₁ x i₂ hs hn, fun hp => SimP.loopNext (j₁ hp) x (j₂ hp) hs⟩
  | call hc eb hr ih =>
    intro c' r hs hn
    cases r with
    | call r₁ =>
      obtain ⟨i₁, j₁⟩ := ih r₁ hs hn
      exact ⟨Sim₀.call hc i₁ eb hr hs (r₁.spSafe hs), fun hp => SimP.call hc (j₁ hp) eb hr hs (r₁.spSafe hs)⟩
    | callRec hpb r₁ =>
      obtain ⟨-, j₁⟩ := ih r₁ hs hn
      exact ⟨Sim₀.callRec hc (j₁ hpb) eb hr hs (r₁.spSafe hs),
        fun _ => SimP.callRec hc (j₁ hpb) eb hr hs (r₁.spSafe hs)⟩
  | @frame i j body _ _ _ _ _ hp eb hq ih =>
    intro c' r hs hn
    cases r with
    | frame r₁ =>
      simp only [noFp, Code.all, Bool.and_eq_true, Bool.not_eq_true'] at hn
      have hsb : SpSafe body := fun i hi => hs i (by
        simp only [instrs, List.mem_cons, List.mem_append]; exact .inl (.inr hi))
      obtain ⟨i₁, -⟩ := ih r₁ hsb hn.1.2
      exact ⟨Sim₀.frame hp i₁ eb hq hsb hn.1.1, fun h => by simp only [plain, Bool.false_eq_true] at h⟩
  | @icall i n body next _ _ _ _ _ hi hc eb hr ih =>
    intro c' r hs hn
    simp only [noFp, Code.all, Bool.and_eq_true] at hn
    have hsb : SpSafe body := fun i hi => hs i (by
      simp only [instrs, List.mem_cons, List.mem_append]; exact .inl (.inr hi))
    cases r with
    | icall r₁ r₂ =>
      obtain ⟨i₁, j₁⟩ := ih r₁ hsb hn.1.2
      refine ⟨Sim₀.icallOf (Sim₀.call hc i₁ eb hr hsb (r₁.spSafe hsb)), fun hp => ?_⟩
      simp only [plain, Bool.and_eq_true] at hp
      exact SimP.icallOf hp.1.1 (SimP.call hc (j₁ hp.1.2) eb hr hsb (r₁.spSafe hsb))
    | icallRec hpb r₁ r₂ =>
      obtain ⟨-, j₁⟩ := ih r₁ hsb hn.1.2
      refine ⟨Sim₀.icallOf (Sim₀.callRec hc (j₁ hpb) eb hr hsb (r₁.spSafe hsb)), fun hp => ?_⟩
      simp only [plain, Bool.and_eq_true] at hp
      exact SimP.icallOf hp.1.1 (SimP.callRec hc (j₁ hpb) eb hr hsb (r₁.spSafe hsb))
  | @icallNext i n body n' body' next _ _ _ _ hi hne ex ih =>
    intro c' r hs hn
    simp only [noFp, Code.all, Bool.and_eq_true] at hn
    have hsx : SpSafe (.icall i n' body' next) := fun i hi => hs i (by
      simp only [instrs, List.mem_cons, List.mem_append] at hi ⊢
      rcases hi with (h | h) | h
      · exact .inl (.inl h)
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr h))
    cases r with
    | icall r₁ r₂ =>
      obtain ⟨i₂, j₂⟩ := ih r₂ hsx (by simp only [noFp, Code.all, Bool.and_eq_true] at hn ⊢; exact ⟨⟨hn.1.1, hn.2.1.2⟩, hn.2.2⟩)
      cases r₂ with
      | icall =>
        refine ⟨Sim₀.icallNext hi hne i₂ ex, fun hp => ?_⟩
        have hp₂ : plain (.icall i n' body' next) = true := by
          simp only [plain, Bool.and_eq_true] at hp ⊢; exact hp.2
        simp only [plain, Bool.and_eq_true] at hp
        exact SimP.icallNext hp.1.1 hi hne (j₂ hp₂) ex
      | icallRec =>
        refine ⟨Sim₀.icallNext hi hne i₂ ex, fun hp => ?_⟩
        have hp₂ : plain (.icall i n' body' next) = true := by
          simp only [plain, Bool.and_eq_true] at hp ⊢; exact hp.2
        simp only [plain, Bool.and_eq_true] at hp
        exact SimP.icallNext hp.1.1 hi hne (j₂ hp₂) ex
    | icallRec _ r₁ r₂ =>
      obtain ⟨i₂, j₂⟩ := ih r₂ hsx (by simp only [noFp, Code.all, Bool.and_eq_true] at hn ⊢; exact ⟨⟨hn.1.1, hn.2.1.2⟩, hn.2.2⟩)
      cases r₂ with
      | icall =>
        refine ⟨Sim₀.icallNext hi hne i₂ ex, fun hp => ?_⟩
        have hp₂ : plain (.icall i n' body' next) = true := by
          simp only [plain, Bool.and_eq_true] at hp ⊢; exact hp.2
        simp only [plain, Bool.and_eq_true] at hp
        exact SimP.icallNext hp.1.1 hi hne (j₂ hp₂) ex
      | icallRec =>
        refine ⟨Sim₀.icallNext hi hne i₂ ex, fun hp => ?_⟩
        have hp₂ : plain (.icall i n' body' next) = true := by
          simp only [plain, Bool.and_eq_true] at hp ⊢; exact hp.2
        simp only [plain, Bool.and_eq_true] at hp
        exact SimP.icallNext hp.1.1 hi hne (j₂ hp₂) ex


/-! ### Contracts -/

theorem Recs.fpSafe {c c' : Prog isa} (r : Recs c c') :
    ∀ {first : Bool}, c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp first →
      c'.fpSafe isa.KeepsFp isa.setsFp isa.savesFp first := by
  induction r with
  | block => exact id
  | seq _ _ ih₁ ih₂ => exact fun h => ⟨ih₁ h.1, ih₂ h.2⟩
  | ite _ _ ih₁ ih₂ => exact fun h => ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | loop _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | call _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | callRec _ _ ih =>
    exact fun h => ⟨h.1, rfl, rfl, by intro h'; exact absurd h' (by decide),
      ⟨by rw [show isa.savesFp (Instr.push [Reg.rbp]) = true from rfl]; exact rfl,
        fun _ h => absurd h List.not_mem_nil⟩, ih h.2⟩
  | frame _ ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
  | icall _ _ ih₁ ih₂ => exact fun h => ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | icallRec _ _ _ ih₁ ih₂ =>
    exact fun h => ⟨h.1, ⟨rfl, rfl, by intro h'; exact absurd h' (by decide),
      ⟨by rw [show isa.savesFp (Instr.push [Reg.rbp]) = true from rfl]; exact rfl,
        fun _ h => absurd h List.not_mem_nil⟩, ih₁ h.2.1⟩, ih₂ h.2.2⟩

/-- Ghost bytes in the `N` bytes below the stack pointer. -/
abbrev Stk (D : Nat) (s : State) (α : Ghost) : Prop := Supp ((s.gpr .rsp).toNat - D) (s.gpr .rsp) α

/-- What the records need of the contracts `k` of the code without them, and
`k'` of the code with them: `k'` has `D` bytes of stack, which no buffer holds,
and `k`, whose stack they may exceed, reads neither them nor the unknowns. -/
structure GhostOk (k k' : Contract isa) (D : Nat) : Prop where
  room : ∀ s, k'.pre s → D ≤ (s.gpr .rsp).toNat
  clr : ∀ s, k'.pre s → Clr ((s.gpr .rsp).toNat - D) (s.gpr .rsp) s
  pre : ∀ s α U, k'.pre s → Stk D s α → k.pre (s.gh α U)
  refl : ∀ s, k'.pre s → k'.pub s s
  pub : ∀ s₁ s₂ α₁ α₂ U₁ U₂, k'.pre s₁ → k'.pre s₂ → k'.pub s₁ s₂ → Stk D s₁ α₁ → Stk D s₂ α₂ →
    k.pub (s₁.gh α₁ U₁) (s₂.gh α₂ U₂)
  sp : ∀ s₁ s₂, k'.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp
  post : ∀ s u α U V, k'.pre s → Stk D s α → k.post (s.gh α U) (u.gh (fun _ => none) V) → k'.post s u
  sat : ∃ s, k'.pre s

theorem abiPreserved_gh {D : Nat} {s u : State} {α : Ghost} {U V : Nat → BitVec 64} (hα : Stk D s α)
    (hD : D + 8 ≤ 2 ^ 64) (h : abiPreserved (s.gh α U) (u.gh (fun _ => none) V)) : abiPreserved s u := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, ?_, h₃⟩
  have e := h₂
  simp only [State.gh] at e
  rw [ov_readW (fun _ _ => rfl), ov_readW (fun x hx => by
    by_contra hn
    have := hα x hn
    have := (s.gpr .rsp).isLt
    bv_omega)] at e
  exact e

/-- The runs of the code with the records, `c'`, and of that without them, `c`,
from every state that agrees with `s₀` on what is public. -/
theorem Recs.run {c c' : Prog isa} {k k' : Contract isa} {D : Nat}
    (hsim : ∀ {s s' t}, Exec isa c s t s' → Sim₀ c c' s t)
    (h : Verified target c k) (hd : c'.x86_64Depth ≤ D)
    (hk : GhostOk k k' D) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) :
    ∀ s₀, k'.pre s₀ → ∃ t', ∀ (f : BitVec 64) W, ∃ U α V, Stk D s₀ α ∧ ∀ s, k'.pre s → k'.pub s₀ s →
      s.gpr .rbp = f → s.unknowns = W →
      ∃ t σ' u, Exec isa c (s.gh α U) t σ' ∧ abiPreserved (s.gh α U) σ' ∧ k.post (s.gh α U) σ' ∧
        Exec isa c' s t' u ∧ σ' = u.gh (fun _ => none) V := by
  obtain ⟨hcor, hct, -⟩ := h
  have hno : ∀ s, Stk D s fun _ => none := fun s x hx => absurd rfl hx
  intro s₀ h₀
  obtain ⟨t, σ₀', e₀, -, -⟩ := hcor _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀))
  have hroom := hk.room s₀ h₀
  obtain ⟨t', n, h⟩ := hsim e₀ ((s₀.gpr .rsp).toNat - D) (by show _ ≤ (s₀.gpr .rsp).toNat; omega)
  refine ⟨t', fun f W => ?_⟩
  obtain ⟨U, α, hα, h⟩ := h f W (fun m => W (m + n)) (fun _ => none) (hno s₀)
  refine ⟨U, α, fun m => W (m + n), hα, fun s hs hp hx hu => ?_⟩
  have hsp := hk.sp _ _ hp
  have hα' : Stk D s α := by unfold Stk; rw [← hsp]; exact hα
  have hs' := hk.pre s α U hs hα'
  obtain ⟨t₂, σ', e, ha, hq⟩ := hcor _ hs'
  obtain rfl := hct _ _ _ _ _ _ (hk.pre s₀ _ s₀.unknowns h₀ (hno s₀)) hs'
    (hk.pub _ _ _ _ _ _ h₀ hs hp (hno s₀) hα') e₀ e
  have hclr : Clr ((s₀.gpr .rsp).toNat - D) (s₀.gpr .rsp) s := by
    have := hk.clr s hs; rw [← hsp] at this; exact this
  obtain ⟨u, e', rfl, -⟩ := h s σ' hsp.symm hx hu hclr (hf _ _ hp) e
  exact ⟨t, _, u, e, ha, hq, e', rfl⟩

/-- Code verified for a function, whose called functions' records are in its
stack, is verified with them. -/
theorem Recs.verifiedOf {c c' : Prog isa} {k k' : Contract isa} {D : Nat}
    (hsim : ∀ {s s' t}, Exec isa c s t s' → Sim₀ c c' s t)
    (h : Verified target c k) (hd : c'.x86_64Depth ≤ D) (hD : D + 8 ≤ 2 ^ 64)
    (hk : GhostOk k k' D) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) :
    Verified target c' k' := by
  have hrun := Recs.run hsim h hd hk hf
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hk.sat⟩
  · obtain ⟨t', h⟩ := hrun s hs
    obtain ⟨U, α, V, hα, h⟩ := h (s.gpr .rbp) s.unknowns
    obtain ⟨t, σ', u, -, ha, hq, e, rfl⟩ := h s hs (hk.refl s hs) rfl rfl
    exact ⟨t', u, e, abiPreserved_gh hα hD ha, hk.post s u α U V hs hα hq⟩
  · obtain ⟨t', h⟩ := hrun s₁ h₁
    obtain ⟨_, _, _, -, h'⟩ := h (s₁.gpr .rbp) s₁.unknowns
    obtain ⟨_, _, _, -, -, -, x₁, -⟩ := h' s₁ h₁ (hk.refl s₁ h₁) rfl rfl
    obtain ⟨_, _, _, -, h'⟩ := h (s₂.gpr .rbp) s₂.unknowns
    obtain ⟨_, _, _, -, -, -, x₂, -⟩ := h' s₂ h₂ hp rfl rfl
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]

/-- And so is a function with its cleanup, which leaves no secret either. -/
theorem Recs.scrubbed {c c' : Prog isa} {k k' : Contract isa} {rb D : Nat} (r : Recs c c')
    (hsim : ∀ {s s' t}, Exec isa c s t s' → Sim₀ c c' s t)
    (h : VerifiedScrubbed target c k rb) (hd : c'.x86_64Depth ≤ D) (hD : D + 8 ≤ 2 ^ 64)
    (hk : GhostOk k k' D) (hf : ∀ s₁ s₂, k'.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) :
    VerifiedScrubbed target c' k' rb := by
  have hrun := Recs.run hsim h.verified hd hk hf
  have hres := h.noResidue
  have hV := Recs.verifiedOf hsim h.verified hd hD hk hf
  refine ⟨hV, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified hV (r.fpSafe h.fpSafe.sets)⟩
  obtain ⟨t', h⟩ := hrun s₁ h₁
  obtain ⟨U, α, V, hα, h⟩ := h (s₁.gpr .rbp) s₁.unknowns
  have hsp := hk.sp _ _ hp
  have hα' : Stk D s₂ α := by unfold Stk; rw [← hsp]; exact hα
  obtain ⟨u₁, _, v₁, f₁, -, -, x₁, rfl⟩ := h s₁ h₁ (hk.refl s₁ h₁) rfl rfl
  obtain ⟨u₂, _, v₂, f₂, -, -, x₂, rfl⟩ := h s₂ h₂ hp (ho.2.2.1 .rbp (by decide)).symm hu.symm
  rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆⟩ := ho
  exact hres _ _ _ _ (v₁.gh (fun _ => none) V) (v₂.gh (fun _ => none) V) (hk.pre s₁ α U h₁ hα) (hk.pre s₂ α U h₂ hα') (hk.pub _ _ _ _ _ _ h₁ h₂ hp hα hα')
    ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅,
      fun x hx => congrArg (Option.getD (α x)) (r₁₆ x hx)⟩ rfl f₁ f₂


/-! ### The contracts of `Sig.contract` -/

theorem lists_congrA {pb : Nat} {m m' : Mem} {ps : List (String × Param)} {vs : List (BitVec 64)}
    (h : ∀ r ∈ Sig.lists pb m ps vs, ∀ a, r.Contains a 1 → m a = m' a) :
    Sig.lists pb m' ps vs = Sig.lists pb m ps vs :=
  (Sig.lists_congr pb ps vs fun r hr a ha => h r (Sig.descs_sub_lists pb m ps vs r hr) a ha).symm

structure RecAbi (A : Abi isa) : Prop where
  args : ∀ ws f, A.args ws = some f → ∀ n s α U, A.wf ws n s → (∀ x, (s.gpr .rsp).toNat ≤ x.toNat → α x = none) →
    f (s.gh α U) = f s
  len : ∀ ws f, A.args ws = some f → ∀ s, (f s).length = ws.length
  area : ∀ ws s α U, A.argArea ws (s.gh α U) = A.argArea ws s
  reserved : ∀ n s, A.reserved n s = ⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) n
  room : ∀ ws n s, A.wf ws n s → n ≤ (s.gpr .rsp).toNat
  wf : ∀ ws n N s α U, A.wf ws N s → n ≤ N → Stk N s α → A.wf ws n (s.gh α U)
  regions : ∀ ws n s, A.wf ws n s → ∀ r ∈ s.rd ++ s.wr,
    r ∈ A.rd s ++ A.wr s ∨ ∀ q ∈ stackBelow (s.gpr .rsp) n, r.Disjoint q
  pub : ∀ s₁ s₂ α₁ α₂ U₁ U₂, A.pub s₁ s₂ → A.pub (s₁.gh α₁ U₁) (s₂.gh α₂ U₂)
  pubRefl : ∀ s, A.pub s s
  pubSp : ∀ s₁ s₂, A.pub s₁ s₂ → (s₁.gpr .rsp) = (s₂.gpr .rsp)
  mem : ∀ s, A.mem s = s.mem
  rd : ∀ s α U, A.rd (s.gh α U) = A.rd s
  wr : ∀ s, A.wr s = s.wr
  ret : ∀ s, A.ret s = s.gpr .rax
  sym : ∀ f, A.sym = some f → ∀ s α U, f (s.gh α U) = f s

theorem Stk.below {N : Nat} {s : State} {α : Ghost} (h : Stk N s α) (hN : N ≤ (s.gpr .rsp).toNat) {x : Addr} (hx : α x ≠ none) :
    ∀ q, q = below (s.gpr .rsp) N → q.Contains x 1 := by
  rintro q rfl
  obtain ⟨h₁, h₂⟩ := h x hx
  have := (s.gpr .rsp).isLt
  simp only [Region.Contains]
  bv_omega

/-- A region the `N` bytes below the stack pointer are apart from holds none
of the bytes. -/
theorem Stk.none_of {N : Nat} {s : State} {α : Ghost} (h : Stk N s α) (hN : N ≤ (s.gpr .rsp).toNat) {r : Region}
    (hr : ∀ q ∈ stackBelow (s.gpr .rsp) N, r.Disjoint q) {x : Addr} (hx : r.Contains x 1) : α x = none := by
  by_contra hn
  have h0 : 0 < N := by
    obtain ⟨h₁, h₂⟩ := h x hn; omega_using [h₁, h₂]
  exact hr _ (by rw [stackBelow_pos _ h0]; exact List.mem_singleton_self _) x hx (h.below hN hn _ rfl)

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack N : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- What a state that meets the contract with `N` bytes of stack says of those bytes. -/
theorem RecAbi.entry (hA : RecAbi A) (hloc : EntryLocal A.ptrBits sig pre post leak) (hN : stack ≤ N) {s : State}
    (hs : (sig.contract A pre post wa N leak).pre s) :
    ∃ f, A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some f ∧
      N ≤ (s.gpr .rsp).toNat ∧ (∀ r ∈ s.rd ++ s.wr, ∀ q ∈ stackBelow (s.gpr .rsp) N, r.Disjoint q) ∧
      (f s).length = (sig.words A.ptrBits).length ∧ Curry.apply (sig.words A.ptrBits) pre (f s) s.mem ∧
      (∀ α, Stk N s α → EntryLocal.AgreeAll A.ptrBits s.mem (ov α s.mem) sig.params (f s)) ∧
      (∀ α, Stk N s α → ∀ r ∈ Sig.lists A.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none) ∧
      ∀ α U, Stk N s α → f (s.gh α U) = f s ∧ (sig.contract A pre post wa stack leak).pre (s.gh α U) := by
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e, hA.mem] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    have hroom := hA.room _ _ _ hwf
    have hlen := (hA.len _ f e s).trans (List.length_map _)
    rw [hA.reserved] at hres
    have hpre : Curry.apply (sig.words A.ptrBits) pre (f s) s.mem := by
      cases h : A.alignsBufs with
      | true => rw [h] at hpr; exact hpr.1
      | false => rw [h] at hpr; exact hpr
    have hno : ∀ α, Stk N s α → ∀ r ∈ Sig.lists A.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none :=
      fun α hα r hr a ha => hα.none_of hroom (fun q hq x hx hx' => hres q (List.mem_cons_of_mem _ hq) (r, false)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))) x hx' hx) ha
    have hag : ∀ α, Stk N s α → EntryLocal.AgreeAll A.ptrBits s.mem (ov α s.mem) sig.params (f s) :=
      fun α hα => ⟨fun b hb a ha => (ov_eq (hα.none_of hroom
        (fun q hq x hx hx' => hres q (List.mem_cons_of_mem _ hq) b (List.mem_append_left _ (List.mem_append_left _ hb)) x hx' hx) ha)).symm,
        fun r hr a ha => (ov_eq (hno α hα r hr a ha)).symm⟩
    refine ⟨f, rfl, hroom, fun r hr q hq => ?_, hlen, hpre, hag, hno, fun α U hα => ?_⟩
    · rcases hA.regions _ _ _ hwf r hr with hr | hr
      · rw [hrd, hwr] at hr
        rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr <;>
          exact (hres q (List.mem_cons_of_mem _ hq) a (List.mem_filter.mp ha).1).symm
      · exact hr q hq
    · have hf := hA.args _ f e N s α U hwf fun x hx => hα.none hx
      have hls : Sig.lists A.ptrBits (s.gh α U).mem sig.params (f s) = Sig.lists A.ptrBits s.mem sig.params (f s) :=
        lists_congrA (hag α hα).2
      refine ⟨hf, ?_⟩
      rw [hf, hA.area, hA.rd, hA.wr, hA.reserved, hls]
      refine ⟨hA.wf _ _ _ _ _ _ hwf hN hα, hrd, by rw [hA.wr] at hwr; exact hwr, hpw, fun r hr a ha => ?_, hnw, ?_⟩
      · have hr : r ∈ ⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) stack := hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hres _ (List.mem_cons_self ..) a ha
        rcases Nat.eq_zero_or_pos stack with h0 | h0
        · rw [h0] at hr; cases hr
        rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr
        exact (hres _ (List.mem_cons_of_mem _ (by rw [stackBelow_pos _ (by omega_using [h0, hN])]; exact List.mem_singleton_self _)) a ha).sub_left
          (below_sub hN (Nat.lt_of_le_of_lt hroom (s.gpr .rsp).isLt))
      · have := hloc.onPre _ _ _ hlen (hag α hα) hpre
        cases h : A.alignsBufs with
        | true => rw [h] at hpr; exact ⟨this, hpr.2⟩
        | false => exact this

/-- The contract with `N` bytes of stack is what the records need, of one with
as many or fewer. -/
theorem RecAbi.ghostOk (hA : RecAbi A) (hloc : EntryLocal A.ptrBits sig pre post leak) (hN : stack ≤ N)
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) :
    GhostOk (sig.contract A pre post wa stack leak) (sig.contract A pre post wa N leak) N := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s α U hs hα => ?_, fun s hs => ?_, fun s₁ s₂ α₁ α₂ U₁ U₂ h₁ h₂ hp hα₁ hα₂ => ?_,
    fun s₁ s₂ hp => hA.pubSp _ _ (Scrub.contract_pub hp), fun s u α U V hs hα hq => ?_, hsat⟩
  · obtain ⟨_, _, h, _⟩ := hA.entry hloc hN hs; exact h
  · obtain ⟨_, -, h, hd, -⟩ := hA.entry hloc hN hs
    intro r hr x hx hx'
    have h0 : 0 < N := by omega_using [hx'.1, hx'.2]
    refine hd r hr _ (by rw [stackBelow_pos _ h0]; exact List.mem_singleton_self _) x hx ?_
    obtain ⟨h₁, h₂⟩ := hx'
    have := (s.gpr .rsp).isLt
    simp only [Region.Contains]
    bv_omega
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hA.entry hloc hN hs; exact (h α U hα).2
  · obtain ⟨f, e, _⟩ := hA.entry hloc hN hs
    simp only [Sig.contract, e]
    cases leak <;> exact ⟨by first | exact hA.pubRefl s | exact ⟨hA.pubRefl s, trivial⟩, fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  · obtain ⟨f, e, _, _, hl₁, hp₁, ha₁, hn₁, hf₁⟩ := hA.entry hloc hN h₁
    obtain ⟨f', e', _, _, hl₂, hp₂, ha₂, -, hf₂⟩ := hA.entry hloc hN h₂
    rw [e] at e'; cases e'
    have hsp := hA.pubSp _ _ (Scrub.contract_pub hp)
    simp only [Sig.contract, e, hA.mem] at hp ⊢
    rw [(hf₁ α₁ U₁ hα₁).1, (hf₂ α₂ U₂ hα₂).1]
    refine ⟨?_, hp.2.1, fun r hr i hi => ?_⟩
    · cases leak with
      | none => exact hA.pub _ _ _ _ _ _ hp.1
      | some g =>
        refine ⟨hA.pub _ _ _ _ _ _ hp.1.1, ?_⟩
        exact (hloc.onLeak g rfl _ _ _ hl₁ (ha₁ α₁ hα₁) hp₁).symm.trans
          (hp.1.2.trans (hloc.onLeak g rfl _ _ _ hl₂ (ha₂ α₂ hα₂) hp₂))
    · have hc : r.Contains (r.base + BitVec.ofNat 64 i) 1 := by
        simp only [Region.Contains]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
      have h (α : Ghost) (hα : Stk N s₁ α) := hn₁ α hα r (Sig.descs_sub_lists _ _ _ _ r hr) _ hc
      exact (ov_eq (h α₁ hα₁)).trans ((hp.2.2 r hr i hi).trans (ov_eq (h α₂ (by unfold Stk; rw [hsp]; exact hα₂))).symm)
  · obtain ⟨f, e, _, _, hl₁, hp₁, ha₁, -, hf₁⟩ := hA.entry hloc hN hs
    simp only [Sig.contract, e] at hq ⊢
    rw [(hf₁ α U hα).1, hA.mem, hA.mem, hA.ret] at hq
    rw [hA.mem, hA.mem, hA.ret]
    have ha := ha₁ α hα
    exact hloc.onPost _ _ _ _ _ hl₁ ⟨fun b hb a h => (ha.1 b hb a h).symm, fun r hr a h => by
      rw [lists_congrA ha.2] at hr; exact (ha.2 r hr a h).symm⟩
      (hloc.onPre _ _ _ hl₁ ha hp₁) hp₁ hq

end

theorem RecAbi.abi : RecAbi abi where
  args ws f h n s α U hw hα := by
    simp only [VG.X86_64.abi] at h hw
    by_cases hl : ws.length ≤ argRegs.length
    · rw [ite_eq_left hl] at h; cases h; rfl
    · rw [ite_eq_right hl] at h hw
      cases h
      refine congrArg _ (List.map_congr_left fun i hi => ?_)
      have hi := List.mem_range.mp hi
      have hw2 := hw.2
      simp only [stackArg, stackArgAddr, State.gh]
      refine ov_readW fun x hx => hα x ?_
      have := (s.gpr .rsp).isLt
      have h' : (s.gpr .rsp).toNat + 8 * (i + 1) + 8 ≤ 2 ^ 64 := by omega
      bv_omega
  len ws f h s := Scrub.abi_args_len ws f h s
  area _ _ _ _ := rfl
  reserved _ _ := rfl
  room ws n s h := by
    rcases Scrub.abi_wf_stack h with h | h
    · rw [h]; exact Nat.zero_le _
    · exact h
  wf ws n N s α U h hn _ := by
    simp only [VG.X86_64.abi] at h ⊢
    cases n with
    | zero =>
      split
      · trivial
      · rename_i hl; rw [ite_eq_right hl] at h; exact ⟨trivial, h.2⟩
    | succ n =>
      cases N with
      | zero => exact absurd hn (Nat.not_succ_le_zero _)
      | succ N =>
        split
        · rename_i hl; rw [ite_eq_left hl] at h; exact Nat.le_trans hn h
        · rename_i hl; rw [ite_eq_right hl] at h; exact ⟨Nat.le_trans hn h.1, h.2⟩
  regions _ _ _ _ _ hr := .inl hr
  pub _ _ _ _ _ _ h := h
  pubRefl _ := ⟨rfl, rfl⟩
  pubSp _ _ h := h.1
  mem _ := rfl
  rd _ _ _ := rfl
  wr _ := rfl
  ret _ := rfl
  sym f h _ _ _ := by cases h; rfl


/-! ### Functions with records in the functions they call -/

theorem recordWith_depth {f : Prog isa → Prog isa} {e : Nat} (hf : ∀ b, (f b).x86_64Depth ≤ b.x86_64Depth + e)
    (skip : List String) : ∀ c : Prog isa, (recordWith f skip c).x86_64Depth ≤ c.x86_64Depth + (e + 8)
  | .block _ => Nat.zero_le _
  | .seq a b => by
    have := recordWith_depth hf skip a; have := recordWith_depth hf skip b
    simp only [recordWith, Code.x86_64Depth]; omega
  | .ite _ t el => by
    have := recordWith_depth hf skip t; have := recordWith_depth hf skip el
    simp only [recordWith, Code.x86_64Depth]; omega
  | .loop b _ => by
    have := recordWith_depth hf skip b
    simp only [recordWith, Code.x86_64Depth]; omega
  | .frame _ b _ => by
    have := recordWith_depth hf skip b
    simp only [recordWith, Code.x86_64Depth]; omega
  | .call _ b => by
    have := recordWith_depth hf skip b; have := hf b
    simp only [recordWith, Code.x86_64Depth]
    split <;> (try simp only [depth_framedP]) <;> omega
  | .icall _ _ b x => by
    have := recordWith_depth hf skip b; have := recordWith_depth hf skip x; have := hf b
    simp only [recordWith, Code.x86_64Depth]
    split <;> (try simp only [depth_framedP]) <;> omega

theorem recordCalls_depth (skip : List String) : ∀ (d : Nat) (c : Prog isa),
    (recordCalls d c skip).x86_64Depth ≤ c.x86_64Depth + 8 * d
  | 0, c => Nat.le_refl _
  | d + 1, c => by
    have := recordWith_depth (fun b => recordCalls_depth skip d b) skip c
    simp only [recordCalls]; omega

/-- Code verified for a contract that reads the memory only within the
function's buffers is verified with a frame record in the `plain` functions it
calls that call others (`recordCalls`), with 8 bytes of stack more for each of
the `d` levels of records. -/
theorem _root_.VG.Verified.recordCallsX86 {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack d : Nat}
    {c : Prog isa} {skip : List String} (hA : RecAbi A) (hl : LocalContract A sig K) (h : Verified target c (K stack))
    (hs : SpSafe c) (hn : noFp c = true) (hd : c.x86_64Depth ≤ stack)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, (K (stack + 8 * d)).pre s) (h64 : stack + 8 * d + 8 ≤ 2 ^ 64) :
    Verified target (recordCalls d c skip) (K (stack + 8 * d)) := by
  have hd' := recordCalls_depth skip d c
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  exact Recs.verifiedOf (fun e => (Exec.recs e (recordCalls_recs skip d c) hs hn).1) h (by omega) h64
    (hA.ghostOk hl (Nat.le_add_right _ _) hsat) fun s₁ s₂ hp => hy s₁ s₂ (Scrub.contract_pub hp)

/-- `Verified.recordCallsX86` of code with its cleanup, which also returns
without secret residue, and keeps every frame record that a profiler follows. -/
theorem recorded {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack d rb : Nat}
    {c : Prog isa} {skip : List String} (hA : RecAbi A) (hl : LocalContract A sig K)
    (h : VerifiedScrubbed target c (K stack) rb)
    (hs : SpSafe c) (hn : noFp c = true) (hd : c.x86_64Depth ≤ stack)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, (K (stack + 8 * d)).pre s) (h64 : stack + 8 * d + 8 ≤ 2 ^ 64) :
    VerifiedScrubbed target (recordCalls d c skip) (K (stack + 8 * d)) rb := by
  have hd' := recordCalls_depth skip d c
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  exact Recs.scrubbed (recordCalls_recs skip d c) (fun e => (Exec.recs e (recordCalls_recs skip d c) hs hn).1) h
    (by omega) h64 (hA.ghostOk hl (Nat.le_add_right _ _) hsat) fun s₁ s₂ hp => hy s₁ s₂ (Scrub.contract_pub hp)


theorem Recs.inames {c c' : Prog isa} (h : Recs c c') : UpperLock.inames c' = UpperLock.inames c := by
  induction h with
  | block => rfl
  | seq _ _ ih₁ ih₂ => simp only [UpperLock.inames, ih₁, ih₂]
  | ite _ _ ih₁ ih₂ => simp only [UpperLock.inames, ih₁, ih₂]
  | loop _ ih => simp only [UpperLock.inames, ih]
  | call _ ih => simp only [UpperLock.inames, ih]
  | callRec _ _ ih => simp only [UpperLock.inames, framedP, ih, List.nil_append]
  | frame _ ih => simp only [UpperLock.inames, ih]
  | icall _ _ ih₁ ih₂ => simp only [UpperLock.inames, ih₁, ih₂]
  | icallRec _ _ _ ih₁ ih₂ => simp only [UpperLock.inames, framedP, ih₁, ih₂, List.nil_append]

/-- `recorded`, with the function itself in a frame with a record (`framed`):
a function's proof with stack `n` gives one of `framed (recordCalls d c)`
with stack `n + 8 * d + 16`, for a function whose arguments are all in
registers. -/
theorem recordedFramed {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack d : Nat}
    {c : Prog isa} {skip : List String} (hA : RecAbi A) (hF : FrameAbi A) (hl : LocalContract A sig K)
    (h : VerifiedScrubbed target c (K stack) (sig.retBits A.ptrBits))
    (hs : SpSafe c) (hn : noFp c = true) (hd : c.x86_64Depth ≤ stack)
    (hy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 6)
    (hsat : ∃ s, (K (stack + 8 * d + 16)).pre s) (h64 : stack + 8 * d + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target (framed (recordCalls d c skip)) (K (stack + 8 * d + 16)) (sig.retBits A.ptrBits) := by
  have hl' := hl
  obtain ⟨pre, post, wa, leak, hK, he⟩ := hl'
  have hsat' : ∃ s, (K (stack + 8 * d)).pre s := by
    obtain ⟨s, hs⟩ := hsat
    rw [hK] at hs ⊢
    exact ⟨s, hF.preMono hk (Nat.le_add_right _ _) hs⟩
  have hr := recorded (skip := skip) hA hl h hs hn hd hy hsat' (by omega)
  have hR := recordCalls_recs skip d c
  rw [hK] at hr hsat ⊢
  exact framed_scrubbedS hF hr (by rw [hR.inames]; exact hy) hk (hR.spSafe hs)
    (Nat.le_trans (recordCalls_depth skip d c) (by omega))
    (Scrub.postOut_of_local_pre hF.toScrubAbi fun vs m m₁ m₂ r hl hp hb hq => he.onExit vs m m₁ m₂ r hl hb hp hq)
    hsat h64

end VG.X86_64
