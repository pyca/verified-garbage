module

public import VerifiedGarbage.Impl.Frame.AArch64.Args
public import VerifiedGarbage.Proof.Framework.AArch64.Recorded
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset

/-!
# A function with a frame record and arguments on the stack (AArch64)

`framedArgs_scrubbed`: code verified for a function of which `k` arguments are
on the stack, with `stack` bytes of stack, is verified as `framedArgs k` runs
it, with `argBytes k + 16` more, if its contract reads the memory only within
the function's buffers.

The code's run is its run from the state it is verified in (`argState`): the
caller's with the stack pointer below the frame of the copies, that memory's
bytes there the copies, and the argument area moved to them. The contract holds
there, since it reads no byte below the caller's stack pointer (`GhostOk`) and
has the same arguments.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64 VG.AArch64.Scrub

/-- How far below the caller's stack pointer `framedArgs k` runs its code. -/
abbrev argDrop (k : Nat) : Nat := argBytes k + 16

theorem argBytes_ge (k : Nat) : 8 * k ≤ argBytes k ∧ argBytes k % 16 = 0 ∧ argBytes k ≤ 8 * k + 8 := by
  unfold argBytes; omega_using []

/-! ## The state the code runs from -/

/-- The first `i` of the copies of `s`'s arguments, `d` bytes below them. -/
def argCopy (d i : Nat) (s : State) : Ghost := fun x =>
  if (x - (s.sp - BitVec.ofNat 64 d)).toNat < 8 * i then some (s.mem (x + BitVec.ofNat 64 d)) else none

/-- `t` with its stack pointer, and its argument area of `k` arguments, `d`
bytes lower, and the values of the scratch register and the frame pointer. -/
def moved (d k : Nat) (g f : BitVec 64) (t : State) : State :=
  { t with
    sp := t.sp - BitVec.ofNat 64 d
    gpr := fun r => if r = .x16 then g else if r = .x29 then f else t.gpr r
    rd := t.rd.dropLast ++ [⟨t.sp - BitVec.ofNat 64 d, 8 * k⟩] }

/-- The state `framedArgs k` runs its code from, called from `s`. -/
def argState (k : Nat) (s : State) : State :=
  moved (argDrop k) k (stackArg s (k - 1)) (s.sp - BitVec.ofNat 64 16) (s.gh (argCopy (argDrop k) k s) s.unknowns)

theorem sub_lt_iff {x p : Addr} {n : Nat} (h : p.toNat + n ≤ 2 ^ 64) :
    (x - p).toNat < n ↔ p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n := by
  have := x.isLt
  have := p.isLt
  rw [BitVec.toNat_sub]
  rcases Nat.lt_or_ge x.toNat p.toNat with h' | h'
  · rw [Nat.mod_eq_of_lt (by omega_using [h'])]; omega_using [h', h]
  · rw [show 2 ^ 64 - p.toNat + x.toNat = x.toNat - p.toNat + 2 ^ 64 by omega_using [h', p.isLt], Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega_using [x.isLt])]
    omega_using [h']

theorem argCopy_stk {d i N : Nat} {s : State} (hi : 8 * i ≤ d) (hN : d ≤ N) (hs : N ≤ s.sp.toNat) :
    Stk N s (argCopy d i s) := by
  intro x hx
  have h : (x - (s.sp - BitVec.ofNat 64 d)).toNat < 8 * i :=
    Decidable.byContradiction fun h => hx (ite_eq_right h)
  have hlt := s.sp.isLt
  have hp : (s.sp - BitVec.ofNat 64 d).toNat = s.sp.toNat - d := toNat_sub_ofNat' (Nat.le_trans hN hs)
  rw [sub_lt_iff (by omega_using [hp, hlt, hi, hN, hs]), hp] at h
  exact ⟨Nat.le_trans (Nat.sub_le_sub_left hN _) h.1, by omega_using [h, hi, hN, hs]⟩

/-! ## The contract, from the caller's state to the code's -/

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n d k : Nat} {g f : BitVec 64}

theorem moved_args {ws : List Nat} {v : State → List (BitVec 64)} (h : abi.args ws = some v) (hk : k = ws.length - 8)
    {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i) : v (moved d k g f t) = v t := by
  have hg : ∀ m, (argRegs.take m).map (moved d k g f t).gpr = (argRegs.take m).map t.gpr := fun m =>
    List.map_congr_left fun q hq => by
      have hq := List.mem_of_mem_take hq
      have h₁ : q ≠ .x16 := by rintro rfl; exact absurd hq (by decide)
      have h₂ : q ≠ .x29 := by rintro rfl; exact absurd hq (by decide)
      simp only [moved, h₁, h₂, ite_false]
  have hs : (List.range (ws.length - argRegs.length)).map (stackArg (moved d k g f t)) =
      (List.range (ws.length - argRegs.length)).map (stackArg t) :=
    List.map_congr_left fun i hi => ha i (by rw [hk]; exact List.mem_range.mp hi)
  have hg' : argRegs.map (moved d k g f t).gpr = argRegs.map t.gpr := hg 8
  simp only [abi] at h
  split at h
  · cases h; exact hg _
  · split at h
    · cases h; exact congr (congrArg HAppend.hAppend hg') hs
    · split at h
      · cases h; exact congr (congrArg HAppend.hAppend hg') hs
      · cases h

/-- The precondition with `d` more bytes of stack gives it `d` bytes lower. -/
theorem moved_pre₀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k)
    (hd : 8 * k ≤ d) {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
    (h : (sig.contract abi pre post wa (n + d) leak).pre t) : (sig.contract abi pre post wa n leak).pre (moved d k g f t) := by
  have hk' : k = ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - 8 := by rw [List.length_map]; exact hk
  simp only [Sig.contract] at h ⊢
  cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
  | none => rw [e] at h; exact h.elim
  | some v =>
    simp only [e] at h ⊢
    rw [moved_args e hk' ha]
    have hle : ¬ ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length ≤ argRegs.length := by
      rw [show argRegs.length = 8 from rfl]; omega_using [hk', h0]
    have harea : ∀ s, abi.argArea ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) s = [(⟨s.sp, 8 * k⟩, false)] := fun s => by
      have : ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - argRegs.length = k := hk'.symm
      have h0' : k ≠ 0 := by omega_using [h0]
      simp only [abi] at this ⊢
      simp only [this, h0', ite_false, stackArgAddr, Nat.mul_zero, BitVec.add_zero]
    have hwf : ∀ m s, abi.wf ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) m s ↔
        (m = 0 ∨ m ≤ s.sp.toNat) ∧ s.sp.toNat + 8 * k ≤ 2 ^ 64 := fun m s => by
      have hl : ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - argRegs.length = k := hk'.symm
      simp only [abi] at hl hle ⊢
      rw [ite_eq_right hle, hl]
      cases m with
      | zero => simp only [true_or, true_and]
      | succ m => simp only [Nat.succ_ne_zero, false_or]
    rw [harea, hwf] at h
    rw [harea, hwf]
    simp only [List.map_cons, List.map_nil, Bool.false_and, List.filter_append, List.map_append, List.filter_cons,
      List.filter_nil, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil] at h ⊢
    generalize hB : Sig.bufs sig.params (v t) ++
      (Sig.lists abi.ptrBits (abi.mem t) sig.params (v t)).map (fun r => (r, false)) = B at h
    have hB' : Sig.bufs sig.params (v t) ++
      (Sig.lists abi.ptrBits (abi.mem (moved d k g f t)) sig.params (v t)).map (fun r => (r, false)) = B := hB
    rw [hB']
    obtain ⟨⟨hr, hnw⟩, hrd, hwr, hpw, hres, hnb, hpr⟩ := h
    have hroom : n + d ≤ t.sp.toNat := hr.resolve_left (by omega_using [hd, h0])
    have hlt := t.sp.isLt
    have hsp : (moved d k g f t).sp.toNat = t.sp.toNat - d := toNat_sub_ofNat' (by omega_using [hroom])
    have hres' : ∀ a ∈ B, (below t.sp (n + d)).Disjoint a.1 := fun a ha =>
      hres _ (by show _ ∈ stackBelow _ _; rw [stackBelow_pos _ (by omega_using [hd, h0])]; exact List.mem_singleton_self _) a (List.mem_append_left _ ha)
    have hC : Region.Sub ⟨(moved d k g f t).sp, 8 * k⟩ (below t.sp (n + d)) := fun x hx => by
      simp only [Region.Contains, moved] at hx ⊢
      bv_omega
    refine ⟨⟨?_, by omega_using [hsp, hd, hroom, hnw]⟩, ?_, hwr, ?_, ?_, hnb, hpr⟩
    · rw [hsp]; exact .inr (by omega_using [hroom])
    · show (moved d k g f t).rd = _
      have hrd' : t.rd = _ := hrd
      simp only [moved]
      rw [hrd', List.dropLast_concat]
      rfl
    · obtain ⟨p₁, -, -⟩ := List.pairwise_append.mp hpw
      refine List.pairwise_append.mpr ⟨p₁, List.pairwise_singleton _ _, fun a ha b hb _ => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact ((hres' a ha).sub_left hC).symm
    · intro r hr a ha
      have hr : r ∈ stackBelow (t.sp - BitVec.ofNat 64 d) n := hr
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · cases hr
      rw [stackBelow_pos _ hn, List.mem_singleton] at hr
      subst hr
      rcases List.mem_append.mp ha with ha | ha
      · exact (hres' a ha).sub_left (below_below t.sp d n)
      · rw [List.mem_singleton.mp ha]
        intro x hx hx'
        simp only [Region.Contains, moved] at hx hx'
        bv_omega

/-- `moved_pre₀`, for a function that is passed the tables of functions `ts`. -/
theorem moved_pre {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8)
    (h0 : 0 < k) (hd : 8 * k ≤ d) {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
    (h : (sig.contract (abi.withTables sig ts) pre post wa (n + d) leak).pre t) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (moved d k g f t) := by
  cases ts with
  | nil => exact moved_pre₀ hk h0 hd ha h
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    have h' : (sig.contract abi pre post wa (n + d) leak).pre t := by
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    have h' := moved_pre₀ (g := g) (f := f) hk h0 hd ha h'
    simp only [Sig.contract, Abi.withTables] at h h' ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h h' ⊢
      refine ⟨⟨h'.1, ?_, h.1.2.2⟩, h'.2⟩
      rw [moved_args e (by rw [List.length_map]; exact hk) ha]
      exact h.1.2.1

/-- The postcondition reads the arguments and the memory, which are the same `d` bytes lower. -/
theorem moved_post {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8)
    {t u : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).post (moved d k g f t) u) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).post t u := by
  cases ts <;>
  · change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    simp only [Sig.contract, Abi.withTables] at h ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h ⊢
      rw [moved_args e (by rw [List.length_map]; exact hk) ha] at h
      exact h

/-- So are the public data. -/
theorem moved_pub {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8)
    {g' f' : BitVec 64} {t₁ t₂ : State} (h₁ : ∀ i < k, stackArg (moved d k g f t₁) i = stackArg t₁ i)
    (h₂ : ∀ i < k, stackArg (moved d k g' f' t₂) i = stackArg t₂ i)
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pub t₁ t₂) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pub (moved d k g f t₁) (moved d k g' f' t₂) := by
  have hp : ∀ {a b : State}, abi.pub a b → abi.pub (moved d k g f a) (moved d k g' f' b) := fun h =>
    ⟨by show _ - _ = _ - _; rw [h.1], h.2⟩
  cases ts <;>
  · change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    simp only [Sig.contract, Abi.withTables] at h ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h ⊢
      rw [moved_args e (by rw [List.length_map]; exact hk) h₁, moved_args e (by rw [List.length_map]; exact hk) h₂]
      cases leak with
      | none => first | exact ⟨hp h.1, h.2⟩ | exact ⟨⟨hp h.1.1, h.1.2⟩, h.2⟩
      | some l => first | exact ⟨⟨hp h.1.1, h.1.2⟩, h.2⟩ | exact ⟨⟨⟨hp h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩

end

/-! ## The run -/

/-- The state after `i` of the copies, from `σ`, the state its frame's push leaves. -/
def copied (d i : Nat) (s σ : State) : State :=
  { σ with
    gpr := fun r => if r = .x16 ∧ 0 < i then stackArg s (i - 1) else σ.gpr r
    mem := ov (argCopy d i s) s.mem }

/-- The addresses the copies access. -/
def copyLeak (p : BitVec 64) (d : Nat) : Nat → List Leak
  | 0 => []
  | i + 1 => copyLeak p d i ++ [.addr (p + BitVec.ofNat 64 (8 * i)), .addr (p - BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * i))]

theorem ov_copy_step {d i : Nat} {s : State} (hd : 8 * (i + 1) ≤ d) (hs : d ≤ s.sp.toNat) :
    (ov (argCopy d i s) s.mem).write (s.sp - BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * i)) 8 (s.mem.read (s.sp + BitVec.ofNat 64 (8 * i)) 8) =
      ov (argCopy d (i + 1) s) s.mem := by
  have hlt := s.sp.isLt
  obtain ⟨p, hp⟩ : ∃ p, p = s.sp - BitVec.ofNat 64 d := ⟨_, rfl⟩
  have hpn : p.toNat = s.sp.toNat - d := by rw [hp]; exact toNat_sub_ofNat' hs
  have hqn : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * i) (by omega_using [hd, hs, hlt]), Nat.mod_eq_of_lt (by omega_using [hd, hs, hlt, hpn])]
  rw [← hp]
  funext x
  have h₁ := sub_lt_iff (x := x) (p := p + BitVec.ofNat 64 (8 * i)) (n := 8) (by omega_using [hd, hs, hlt, hpn, hqn])
  have h₂ := sub_lt_iff (x := x) (p := p) (n := 8 * i) (by omega_using [hd, hs, hlt, hpn])
  have h₃ := sub_lt_iff (x := x) (p := p) (n := 8 * (i + 1)) (by omega_using [hd, hs, hlt, hpn])
  simp only [Mem.write, ov, argCopy, ← hp]
  by_cases c₁ : (x - (p + BitVec.ofNat 64 (8 * i))).toNat < 8
  · have c₃ : (x - p).toNat < 8 * (i + 1) := h₃.mpr (by have := h₁.mp c₁; omega_using [this, hqn])
    simp only [c₁, c₃, ite_true, Option.getD_some]
    rw [Mem.extractLsb'_read _ _ c₁, BitVec.ofNat_toNat, BitVec.setWidth_eq, hp]
    generalize BitVec.ofNat 64 (8 * i) = e
    generalize BitVec.ofNat 64 d = d
    exact congrArg s.mem (by bv_omega)
  · by_cases c₂ : (x - p).toNat < 8 * i
    · have c₃ : (x - p).toNat < 8 * (i + 1) := by omega_using [c₂]
      simp only [c₁, c₂, c₃, ite_true, ite_false]
    · have c₃ : ¬ (x - p).toNat < 8 * (i + 1) := fun c₃ => by
        have h₃ := h₃.mp c₃
        have h₁ := mt h₁.mpr c₁
        have h₂ := mt h₂.mpr c₂
        omega_using [h₁, h₂, h₃, hqn]
      simp only [c₁, c₂, c₃, ite_false]

theorem copy_run {b k : Nat} {s σ : State} (hb : 8 * k ≤ b ∧ b % 16 = 0 ∧ b ≤ 8 * k + 8) (hk : k < 2000) (hs : b + 16 ≤ s.sp.toNat)
    (hw : s.sp.toNat + 8 * k ≤ 2 ^ 64) (hsp : σ.sp = s.sp - BitVec.ofNat 64 (b + 16)) (hm : σ.mem = s.mem) (hrd : (⟨s.sp, 8 * k⟩ : Region) ∈ σ.rd)
    (hwr : (⟨s.sp - BitVec.ofNat 64 (b + 16), b⟩ : Region) ∈ σ.wr) :
    ∀ i ≤ k, execBlock isa (copyArgs b i) σ = some (copied (b + 16) i s σ, copyLeak s.sp (b + 16) i)
  | 0, _ => by
    have : copied (b + 16) 0 s σ = σ := by
      have h : argCopy (b + 16) 0 s = fun _ => none := funext fun x => ite_eq_right (Nat.not_lt_zero _)
      simp only [copied, h, ov_none, Nat.lt_irrefl, and_false, ite_false, ← hm]
    rw [this]; rfl
  | i + 1, hi => by
    have hlt := s.sp.isLt
    rw [copyArgs, execBlock_append, copy_run hb hk hs hw hsp hm hrd hwr i (Nat.le_of_succ_le hi), Option.bind_some]
    have h₁ : (b + 16 + 8 * i) % 8 = 0 ∧ b + 16 + 8 * i < 32768 := by omega_using [hb, hk, hi]
    have h₂ : (8 * i) % 8 = 0 ∧ 8 * i < 32768 := by omega_using [hk, hi]
    have ha : σ.sp + BitVec.ofNat 64 (b + 16 + 8 * i) = s.sp + BitVec.ofNat 64 (8 * i) := by
      rw [hsp, BitVec.ofNat_add (b + 16), ← BitVec.add_assoc, BitVec.sub_add_cancel]
    have ha' : s.sp - BitVec.ofNat 64 (b + 16) + BitVec.ofNat 64 (b + 16 + 8 * i) = s.sp + BitVec.ofNat 64 (8 * i) := hsp ▸ ha
    have hin : InRegions (σ.rd ++ σ.wr) (s.sp + BitVec.ofNat 64 (8 * i)) 8 :=
      ⟨_, List.mem_append_left _ hrd, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hk, hi])⟩
    have hin' : InRegions σ.wr (s.sp - BitVec.ofNat 64 (b + 16) + BitVec.ofNat 64 (8 * i)) 8 :=
      ⟨_, hwr, Offset.contains_base _ (by omega_using [hi, hb]) (by omega_using [hb, hk, hi])⟩
    have hrdv : (ov (argCopy (b + 16) i s) s.mem).read (s.sp + BitVec.ofNat 64 (8 * i)) 8 = s.mem.read (s.sp + BitVec.ofNat 64 (8 * i)) 8 :=
      ov_read fun x hx => ite_eq_right (by bv_omega)
    have harg : stackArg s i = s.mem.read (s.sp + BitVec.ofNat 64 (8 * i)) 8 := BitVec.setWidth_eq _
    simp only [copyArg, execBlock, isa, reduceExec, h₁, h₂, and_self, ite_true, State.load, copied, ha', hin, hrdv, Option.map_some,
      BitVec.setWidth_eq, State.write, State.read, State.store, hsp, hin', addrs, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [ov_copy_step (by omega_using [hi, hb]) hs, copyLeak]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true, Nat.succ_pos, Nat.add_sub_cancel, harg]
    congr 1
    funext r
    by_cases h : r = .x16 <;> simp only [h, ite_true, ite_false, true_and, false_and]

/-- The state the frame of the copies closes in, when its code ends in `u`. -/
def argClosed (k : Nat) (s u : State) : State :=
  { u with
    sp := s.sp - BitVec.ofNat 64 16, rd := s.rd, wr := s.wr
    mem := lose u.mem (s.sp - BitVec.ofNat 64 (argDrop k)) (argBytes k) u.unknowns
    unknowns := fun n => u.unknowns (n + argBytes k / 4) }

/-- The addresses `framedArgs k`, called with the stack pointer `p`, accesses before its code, and after it. -/
def argLeak (p : BitVec 64) (k : Nat) (t : List Leak) : List Leak :=
  [.addr (p - BitVec.ofNat 64 16), .addr (p - BitVec.ofNat 64 16 + 8)] ++ (copyLeak p (argDrop k) k ++ t) ++
    [.addr (p - BitVec.ofNat 64 16), .addr (p - BitVec.ofNat 64 16 + 8)]

/-- A run of `c` from `argState k s` is a run of `framedArgs k c` from `s`. -/
theorem framedArgs_run {c : Prog isa} {k : Nat} {s u : State} {t : List Leak} (h0 : 0 < k) (hk : k < 2000)
    (hsp : argDrop k ≤ s.sp.toNat) (hw : s.sp.toNat + 8 * k ≤ 2 ^ 64) (hrd : s.rd.getLast? = some ⟨s.sp, 8 * k⟩)
    (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) (he : Exec isa c (argState k s) t u) :
    ∃ m, Exec isa (framedArgs k c) s (argLeak s.sp k t) (framedEnd s (argClosed k s u) m) ∧
      ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - BitVec.ofNat 64 16) 16 (argClosed k s u).unknowns x else (argClosed k s u).mem x := by
  have hb := argBytes_ge k
  have hsp' : argBytes k + 16 ≤ s.sp.toNat := hsp
  have h16 : (inner s).sp.toNat = s.sp.toNat - 16 := toNat_sub_ofNat' (by omega_using [hsp'])
  have hD : (inner s).sp - BitVec.ofNat 64 (argBytes k) = s.sp - BitVec.ofNat 64 (argDrop k) := by
    show s.sp - _ - _ = _
    rw [argDrop, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (argBytes k) = b
    bv_omega
  have hmem : (⟨s.sp, 8 * k⟩ : Region) ∈ s.rd := List.mem_of_getLast? hrd
  -- The state the copies leave.
  obtain ⟨σ, hσ⟩ : ∃ σ : State, σ = { inner s with
      sp := s.sp - BitVec.ofNat 64 (argDrop k), wr := ⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr } := ⟨_, rfl⟩
  have hbytes : 0 < argBytes k ∧ argBytes k ≤ frameMax ∧ argBytes k % 16 = 0 := by
    refine ⟨by omega_using [hb, h0], ?_, hb.2.1⟩
    rw [frameMax]; omega_using [hb, hk]
  have hpush : isa.push (.alloc (argBytes k)) (inner s) = some σ := by
    refine (ite_eq_left ⟨hbytes.1, hbytes.2.1, hbytes.2.2, by rw [h16]; omega_using [hsp']⟩).trans ?_
    rw [hσ]; simp only [hD]; rfl
  have hcopy : Exec isa (.block (copyArgs (argBytes k) k)) σ (copyLeak s.sp (argDrop k) k) (copied (argDrop k) k s σ) :=
    .block (copy_run hb hk hsp' hw (by rw [hσ]) (by rw [hσ]; rfl) (by rw [hσ]; exact hmem) (by rw [hσ]; exact List.mem_cons_self ..) k (Nat.le_refl _))
  have hst : copied (argDrop k) k s σ = (argState k s).withRegions s.rd (⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr) := by
    rw [hσ]
    simp only [copied, argState, moved, State.withRegions, State.gh, inner, h0, and_true]
  have hsub : Region.Sub ⟨s.sp - BitVec.ofNat 64 (argDrop k), 8 * k⟩ ⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ := fun x hx =>
    Nat.le_trans hx hb.1
  have hwid := Exec.widen he (rd := s.rd) (wr := ⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr) ?_
    (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
  · rw [← hst] at hwid
    obtain ⟨-, -, hs⟩ := Exec.rdwr he
    have hs' : u.sp = s.sp - BitVec.ofNat 64 (argDrop k) := hs
    have hback : s.sp - BitVec.ofNat 64 (argDrop k) + BitVec.ofNat 64 (argBytes k) = s.sp - BitVec.ofNat 64 16 := by
      rw [← hD, BitVec.sub_add_cancel]; rfl
    have hpop : isa.pop (.free (argBytes k)) σ (u.withRegions s.rd (⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr)) =
        some (argClosed k s u) := by
      refine (ite_eq_left ⟨hbytes.1, hbytes.2.1, hbytes.2.2, by rw [hσ]; exact hs', by rw [hσ]; rfl, by rw [hσ]; rfl⟩).trans ?_
      simp only [State.withRegions, hs', hback, List.tail_cons]; rfl
    have hin : Exec isa (.frame (.alloc (argBytes k)) (.seq (.block (copyArgs (argBytes k) k)) c) (.free (argBytes k)))
        (inner s) (copyLeak s.sp (argDrop k) k ++ t) (argClosed k s u) := by
      have := Exec.frame hpush (Exec.seq hcopy hwid) hpop
      simpa only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] using this
    obtain ⟨m, e, hm⟩ := framed_run (by omega_using [hsp']) hd hin
    exact ⟨m, e, hm⟩
  · intro a n hin
    obtain ⟨r, hr, hc⟩ := hin
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp (show r ∈ s.rd.dropLast ++ [_] from hr) with hr | hr
      · exact ⟨r, List.mem_append_left _ (List.dropLast_subset _ hr), hc⟩
      · rw [List.mem_singleton.mp hr] at hc
        exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_trans hc hb.1⟩
    · exact ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hc⟩

/-! ## The function is verified -/

theorem sub_sub_add (x p d : Addr) : x + d - p = x - (p - d) := by bv_omega

theorem sub_add_add_add (p d e f : Addr) : p - d + e + f + d = p + e + f := by bv_omega

theorem argState_arg {k : Nat} {s : State} (hsp : argDrop k ≤ s.sp.toNat) (hw : s.sp.toNat + 8 * k ≤ 2 ^ 64) {i : Nat} (hi : i < k) :
    stackArg (argState k s) i = stackArg s i ∧ stackArg (s.gh (argCopy (argDrop k) k s) s.unknowns) i = stackArg s i := by
  have hb := (argBytes_ge k).1
  have hlt := s.sp.isLt
  have hD : argDrop k = argBytes k + 16 := rfl
  obtain ⟨p, hp⟩ : ∃ p, p = s.sp - BitVec.ofNat 64 (argDrop k) := ⟨_, rfl⟩
  have hpn : p.toNat = s.sp.toNat - argDrop k := by rw [hp]; exact toNat_sub_ofNat' hsp
  have hm : (argState k s).mem = ov (argCopy (argDrop k) k s) s.mem := rfl
  have hq : (argState k s).sp = p := hp.symm
  constructor
  · simp only [stackArg, stackArgAddr, Mem.readW, hm, hq]
    refine congrArg (BitVec.setWidth 64) (Mem.read_eq_of_bytes fun j hj => ?_)
    rw [Mem.extractLsb'_read _ _ hj]
    have h : (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - p).toNat = 8 * i + j := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega_using [hi, hj, hw])
    simp only [ov, argCopy, ← hp, h, show 8 * i + j < 8 * k by omega_using [hi, hj], ite_true, Option.getD_some]
    rw [hp, sub_add_add_add]
  · simp only [stackArg, stackArgAddr, Mem.readW, State.gh]
    refine congrArg (BitVec.setWidth 64) (ov_read fun x hx => (argCopy_stk (by omega_using [hb, hD]) (Nat.le_refl _) hsp).none ?_)
    have hx : (x - (s.sp + BitVec.ofNat 64 (8 * i))).toNat < 8 := hx
    have he : (s.sp + BitVec.ofNat 64 (8 * i)).toNat = s.sp.toNat + 8 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * i) (by omega_using [hi, hw, hsp, hb, hD]),
        Nat.mod_eq_of_lt (by omega_using [hi, hw])]
    have := (sub_lt_iff (by omega_using [he, hi, hw])).mp hx
    omega_using [this, he]

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n k : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- The arguments a function has on the stack are all public words. -/
def stackPub (sig : Sig) : Bool :=
  (List.range ((sig.words 64).length - 8)).all fun i =>
    (sig.params.flatMap (·.2.pubs)).getD (8 + i) false && ((sig.words 64).map (·.bits 64)).getD (8 + i) 64 == 64

/-- What `framedArgs` needs of the contract: that it is one of `k` arguments on the
stack, all public, of which the calls and the memory are as `GhostOk` says. -/
theorem argPre (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s) :
    n ≤ s.sp.toNat ∧ s.sp.toNat + 8 * k ≤ 2 ^ 64 ∧ s.rd.getLast? = some ⟨s.sp, 8 * k⟩ := by
  have hk' : k = ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - 8 := by rw [List.length_map]; exact hk
  have hle : ¬ ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length ≤ argRegs.length := by
    rw [show argRegs.length = 8 from rfl]; omega_using [hk', h0]
  have hl : ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - argRegs.length = k := hk'.symm
  have h0' : k ≠ 0 := by omega_using [h0]
  have key : ∀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
      {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}, (sig.contract abi pre post wa n leak).pre s →
      n ≤ s.sp.toNat ∧ s.sp.toNat + 8 * k ≤ 2 ^ 64 ∧ s.rd.getLast? = some ⟨s.sp, 8 * k⟩ := by
    intro pre post leak h
    simp only [Sig.contract] at h
    split at h
    · exact h.elim
    · obtain ⟨hwf, hrd, -⟩ := h
      have hroom := RecAbi.abi.room _ _ _ hwf
      simp only [abi] at hl hle hwf hrd
      rw [ite_eq_right hle, hl] at hwf
      refine ⟨hroom, hwf.2, ?_⟩
      rw [hrd]
      simp only [hl, h0', ite_false, stackArgAddr, Nat.mul_zero, BitVec.add_zero, List.map_cons, List.map_nil, Bool.false_and,
        List.filter_append, List.map_append, List.filter_cons, List.filter_nil, Bool.not_false, ite_true,
        List.getLast?_append, List.getLast?_singleton, Option.some_or]
  cases ts with
  | nil => exact key h
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    refine key (pre := pre) (post := post) (leak := leak) ?_
    simp only [Sig.contract, Abi.withTables] at h ⊢
    split at h
    · exact h.elim
    · exact ⟨h.1.1, h.2⟩

/-- Runs that agree on what is public have the same arguments on the stack. -/
theorem argPub (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hs : stackPub sig = true) {s₁ s₂ : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pub s₁ s₂) {i : Nat} (hi : i < k) :
    stackArg s₁ i = stackArg s₂ i := by
  have hk' : k = ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - 8 := by rw [List.length_map]; exact hk
  have hle : ¬ ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length ≤ argRegs.length := by
    rw [show argRegs.length = 8 from rfl]; omega_using [hk', h0]
  have hsi := List.all_eq_true.mp hs i (List.mem_range.mpr (hk ▸ hi))
  simp only [Bool.and_eq_true, beq_iff_eq] at hsi
  have hv : ∀ {v}, abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v → ∀ s, (v s).getD (8 + i) 0 = stackArg s i := by
    intro v hv s
    have hlen : (argRegs.map s.gpr).length = 8 := rfl
    have hr : (argRegs.map s.gpr ++ (List.range (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - argRegs.length)).map (stackArg s)).getD (8 + i) 0 =
        stackArg s i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _), hlen, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_range (by rw [show argRegs.length = 8 from rfl, ← hk']; exact hi)]
      rfl
    simp only [abi] at hv hle hr
    rw [ite_eq_right hle] at hv
    split at hv
    · cases hv; exact hr
    · split at hv
      · cases hv; exact hr
      · cases hv
  have key : ∀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
      {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}, (sig.contract abi pre post wa n leak).pub s₁ s₂ →
      stackArg s₁ i = stackArg s₂ i := by
    intro pre post leak h
    simp only [Sig.contract] at h
    split at h
    · exact h.elim
    · next v e =>
      have := h.2.1 (8 + i) hsi.1
      rw [hv e, hv e, show ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD (8 + i) 64 = 64 from hsi.2] at this
      simpa only [BitVec.setWidth_eq] using this
  cases ts with
  | nil => exact key h
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    refine key (pre := pre) (post := post) (leak := leak) ?_
    simp only [Sig.contract, Abi.withTables] at h ⊢
    split at h
    · exact h.elim
    · cases leak with
      | none => exact ⟨h.1.1, h.2⟩
      | some g => exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- The postcondition does not read the bytes below the stack pointer on return. -/
theorem argPost (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) {s u u' : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s)
    (hq : (sig.contract (abi.withTables sig ts) pre post wa n leak).post s u) (hx : u'.gpr .x0 = u.gpr .x0)
    (hm : ∀ x, ¬ (below s.sp n).Contains x 1 → u'.mem x = u.mem x) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).post s u' := by
  have key : ∀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
      {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}, EntryLocal abi.ptrBits sig pre post leak →
      (sig.contract abi pre post wa n leak).pre s → (sig.contract abi pre post wa n leak).post s u →
      (sig.contract abi pre post wa n leak).post s u' := by
    intro pre post leak hloc h hq
    simp only [Sig.contract] at h hq ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h hq ⊢
      obtain ⟨-, -, -, -, hres, -, hpr⟩ := h
      show Curry.apply _ post (v s) s.mem u'.mem ((u'.gpr .x0).setWidth _)
      rw [hx]
      refine hloc.onExit _ _ _ _ _ ((RecAbi.abi.len _ v e s).trans (List.length_map _)) (fun b hb a ha => ?_) hpr hq
      refine (hm a fun hc => ?_).symm
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · exact absurd hc (Nat.not_succ_le_zero _)
        · exact h
      exact hres _ (by show _ ∈ stackBelow _ _; rw [stackBelow_pos _ hn]; exact List.mem_singleton_self _) b
        (List.mem_append_left _ (List.mem_append_left _ hb)) a hc ha
  cases ts with
  | nil => exact key hloc h hq
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    have := key (pre := pre) (post := post) (leak := leak) hloc ?_ ?_
    · simp only [Sig.contract, Abi.withTables] at this ⊢; exact this
    · simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    · simp only [Sig.contract, Abi.withTables] at hq ⊢; exact hq

/-- What `framedArgs k c` does from a state that meets the contract with `argDrop k` more bytes of stack, for code
`c` verified without them. -/
theorem framedArgs_runs {c : Prog isa}
    (h : ∀ s, (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s →
      ∃ t s', Exec isa c s t s' ∧ target.abiPreserved s s' ∧ (sig.contract (abi.withTables sig ts) pre post wa n leak).post s s')
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak)
    (g : GhostOk (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak)
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) (n + argDrop k))
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 2000) {s : State}
    (hs : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    ∃ t u m, (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (argState k s) ∧ Exec isa c (argState k s) t u ∧
      Exec isa (framedArgs k c) s (argLeak s.sp k t) (framedEnd s (argClosed k s u) m) ∧
      (∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - BitVec.ofNat 64 16) 16 (argClosed k s u).unknowns x else (argClosed k s u).mem x) ∧
      abiPreserved s (framedEnd s (argClosed k s u) m) ∧
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).post s (framedEnd s (argClosed k s u) m) := by
  have hb := argBytes_ge k
  have hD : argDrop k = argBytes k + 16 := rfl
  obtain ⟨hroom, hw, hrd⟩ := argPre hk h0 hs
  have hsp : argDrop k ≤ s.sp.toNat := Nat.le_trans (Nat.le_add_left _ _) hroom
  have hstk : Stk (n + argDrop k) s (argCopy (argDrop k) k s) := argCopy_stk (by omega_using [hb, hD]) (Nat.le_add_left _ _) hroom
  have ha : ∀ i < k, stackArg (argState k s) i = stackArg (s.gh (argCopy (argDrop k) k s) s.unknowns) i := fun i hi =>
    (argState_arg hsp hw hi).1.trans (argState_arg hsp hw hi).2.symm
  have hp : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (argState k s) :=
    moved_pre hk h0 (by omega_using [hb, hD]) ha (g.pre s _ s.unknowns hs hstk)
  obtain ⟨t, u, he, hab, hq⟩ := h _ hp
  have hclr := g.clr s hs
  have hrec : ∀ x, (record s).Contains x 1 → s.sp.toNat - (n + argDrop k) ≤ x.toNat ∧ x.toNat < s.sp.toNat := fun x hx => by
    have hp : (s.sp - BitVec.ofNat 64 16).toNat = s.sp.toNat - 16 := toNat_sub_ofNat' (by omega_using [hsp, hD])
    have hlt := s.sp.isLt
    have := (sub_lt_iff (by omega_using [hp, hsp, hD, hlt])).mp (show (x - (s.sp - BitVec.ofNat 64 16)).toNat < 16 from hx)
    omega_using [this, hp, hsp, hD]
  obtain ⟨m, e, hm⟩ := framedArgs_run h0 hk' hsp hw hrd (fun r hr x hx hx' => hclr r hr x hx' (hrec x hx)) he
  refine ⟨t, u, m, hp, he, e, hm, ⟨fun r hr => ?_, rfl, hab.2.2⟩, ?_⟩
  · have h29 : r ≠ .x29 := by rintro rfl; exact absurd hr (by decide)
    have h16 : r ≠ .x16 := by rintro rfl; exact absurd hr (by decide)
    by_cases h30 : r = .x30
    · subst h30; rfl
    · have := hab.1 r hr
      simp only [argState, moved, h16, h29, ite_false] at this
      simp only [framedEnd, argClosed, h29, h30, ite_false]; exact this
  · have hq : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).post s u :=
      g.post s u _ s.unknowns u.unknowns hs hstk (moved_post hk ha hq)
    refine argPost hloc hs hq rfl fun x hx => ?_
    have hx' : ¬ (s.sp.toNat - (n + argDrop k) ≤ x.toNat ∧ x.toNat < s.sp.toNat) := fun h => hx (by
      simp only [Region.Contains]
      have := s.sp.isLt
      have hp : (s.sp - BitVec.ofNat 64 (n + argDrop k)).toNat = s.sp.toNat - (n + argDrop k) := toNat_sub_ofNat' hroom
      exact (sub_lt_iff (n := n + argDrop k) (by omega_using [hp, hroom, this])).mpr (by omega_using [hp, hroom, h]))
    refine (hm x).trans ((ite_eq_right fun h => hx' (hrec x h)).trans (ite_eq_right fun h => hx' ?_))
    have hp : (s.sp - BitVec.ofNat 64 (argDrop k)).toNat = s.sp.toNat - argDrop k := toNat_sub_ofNat' hsp
    have hlt := s.sp.isLt
    have := (sub_lt_iff (by omega_using [hp, hsp, hD, hlt])).mp h
    omega_using [this, hp, hsp, hD]

/-- Runs that agree on what is public agree on it where `framedArgs` runs its code. -/
theorem argState_pub
    (g : GhostOk (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak)
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) (n + argDrop k))
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s₁ s₂ : State}
    (h₁ : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s₁)
    (h₂ : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s₂)
    (hp : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pub s₁ s₂) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pub (argState k s₁) (argState k s₂) := by
  have hb := argBytes_ge k
  have hD : argDrop k = argBytes k + 16 := rfl
  have ha : ∀ {s}, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s →
      Stk (n + argDrop k) s (argCopy (argDrop k) k s) ∧
      ∀ i < k, stackArg (argState k s) i = stackArg (s.gh (argCopy (argDrop k) k s) s.unknowns) i := fun {s} hs => by
    obtain ⟨hroom, hw, -⟩ := argPre hk h0 hs
    have hsp : argDrop k ≤ s.sp.toNat := Nat.le_trans (Nat.le_add_left _ _) hroom
    exact ⟨argCopy_stk (by omega_using [hb, hD]) (Nat.le_add_left _ _) hroom, fun i hi =>
      (argState_arg hsp hw hi).1.trans (argState_arg hsp hw hi).2.symm⟩
  exact moved_pub hk (ha h₁).2 (ha h₂).2 (g.pub _ _ _ _ s₁.unknowns s₂.unknowns h₁ h₂ hp (ha h₁).1 (ha h₂).1)

/-- Code verified for a function of which `k` arguments are on the stack meets its contract in constant time as
`framedArgs k` runs it, with `argDrop k` more bytes of stack: for runs that agree on `P'`, which gives what is public and
the `P` that the code is verified for where `framedArgs` runs it. -/
theorem framedArgs_verified {P P' : State → State → Prop} {c : Prog isa}
    (h : Verified target c { sig.contract (abi.withTables sig ts) pre post wa n leak with pub := P })
    (hP : ∀ s₁ s₂, P' s₁ s₂ → (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pub s₁ s₂ ∧
      ((sig.contract (abi.withTables sig ts) pre post wa n leak).pub (argState k s₁) (argState k s₂) →
        P (argState k s₁) (argState k s₂)))
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 2000)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    Verified target (framedArgs k c) { sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak with pub := P' } := by
  have g := RecAbi.abi.ghostOkT hloc (Nat.le_refl (n + argDrop k)) ht hsat
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, m, -, -, e, -, ha, hq⟩ := framedArgs_runs h.1 hloc g hk h0 hk' hs
    exact ⟨_, _, e, ha, hq⟩
  · obtain ⟨u₁, v₁, m₁, p₁, f₁, x₁, -⟩ := framedArgs_runs h.1 hloc g hk h0 hk' h₁
    obtain ⟨u₂, v₂, m₂, p₂, f₂, x₂, -⟩ := framedArgs_runs h.1 hloc g hk h0 hk' h₂
    obtain ⟨hp, hp'⟩ := hP _ _ hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, g.sp _ _ hp, h.2.1 _ _ _ _ _ _ p₁ p₂ (hp' (argState_pub g hk h0 h₁ h₂ hp)) f₁ f₂]

/-- `framedArgs_verified`, for what the contract makes public. -/
theorem _root_.VG.Verified.framedArgs {c : Prog isa} (h : Verified target c (sig.contract (abi.withTables sig ts) pre post wa n leak))
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 2000)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    Verified target (framedArgs k c) (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) :=
  framedArgs_verified h (fun _ _ hp => ⟨hp, id⟩) hloc ht hk h0 hk' hsat

/-- `Verified.framedArgs`, for a contract that is `EntryLocal`: of code whose cleanup follows its frame, such as that of a
function with arguments that `stackPub` does not take, whose copies the cleanup zeroes. -/
theorem _root_.VG.Verified.framedArgsL {K : Nat → Contract isa} {stack N : Nat} {c : Prog isa}
    (hl : LocalContract (abi.withTables sig ts) sig K) (h : Verified target c (K stack)) (ht : tablesFit sig.params ts = true)
    (hsat : ∃ s, (K N).pre s) (hN : N = stack + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide) (hk' : k < 2000 := by decide) :
    Verified target (framedArgs k c) (K N) := by
  subst hN
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  exact h.framedArgs hl ht hk h0 hk' hsat

/-- The bytes of the arguments on the stack are the same in runs that have the same arguments. -/
theorem argByte {s₁ s₂ : State} (hs : s₁.sp = s₂.sp) (h : ∀ i < k, stackArg s₁ i = stackArg s₂ i) {x : Addr}
    (hx : (x - s₁.sp).toNat < 8 * k) : s₁.mem x = s₂.mem x := by
  have hd : (x - s₁.sp).toNat / 8 < k := Nat.div_lt_of_lt_mul hx
  have hr : (x - s₁.sp).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hxe : s₁.sp + BitVec.ofNat 64 (8 * ((x - s₁.sp).toNat / 8)) + BitVec.ofNat 64 ((x - s₁.sp).toNat % 8) = x := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have h := h _ hd
  simp only [stackArg, stackArgAddr, Mem.readW] at h
  have h : s₁.mem.read (s₁.sp + BitVec.ofNat 64 (8 * ((x - s₁.sp).toNat / 8))) 8 =
      s₂.mem.read (s₂.sp + BitVec.ofNat 64 (8 * ((x - s₁.sp).toNat / 8))) 8 := by
    simpa only [BitVec.setWidth_eq] using h
  have h := congrArg (BitVec.extractLsb' (8 * ((x - s₁.sp).toNat % 8)) 8) h
  rw [Mem.extractLsb'_read _ _ hr, Mem.extractLsb'_read _ _ hr, ← hs, hxe] at h
  exact h

theorem copyArg_keepsFp (b i : Nat) : ∀ j ∈ copyArg b i, isa.KeepsFp j := by
  intro j hj
  simp only [copyArg, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> refine ⟨fun s s' e => ?_, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩ <;>
    simp only [isa, reduceExec] at e <;> split at e <;> try cases e
  · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp e
    rfl
  · simp only [State.store] at e
    split at e <;> cases e
    rfl

theorem copyArgs_fpSafe (b k : Nat) : (Code.block (copyArgs b k) : Prog isa).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  have h : ∀ k, ∀ j ∈ copyArgs b k, isa.KeepsFp j := fun k => by
    induction k with
    | zero => intro _ h; cases h
    | succ k ih => intro j hj; exact (List.mem_append.mp hj).elim (ih j) (copyArg_keepsFp b k j)
  have := h k
  cases hc : copyArgs b k with
  | nil => rfl
  | cons i is => rw [hc] at this; exact ⟨this i (List.mem_cons_self ..), fun j hj => this j (List.mem_cons_of_mem _ hj)⟩

/-- Code verified for a function of which `k` arguments are on the stack is verified as `framedArgs k` runs it, with
`argDrop k` more bytes of stack: for runs that agree on `P'`, as in `framedArgs_verified`. -/
theorem framedArgs_keptP {P P' : State → State → Prop} {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c { sig.contract (abi.withTables sig ts) pre post wa n leak with pub := P } rb)
    (hP : ∀ s₁ s₂, P' s₁ s₂ → (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pub s₁ s₂ ∧
      ((sig.contract (abi.withTables sig ts) pre post wa n leak).pub (argState k s₁) (argState k s₂) →
        P (argState k s₁) (argState k s₂)))
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hy : ∀ s₁ s₂, P' s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n) (hdep : 16 * c.aarch64Depth ≤ n)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 2000) (hpub : stackPub sig = true)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    VerifiedScrubbed target (framedArgs k c)
      { sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak with pub := P' } rb := by
  have g := RecAbi.abi.ghostOkT hloc (Nat.le_refl (n + argDrop k)) ht hsat
  obtain ⟨hv, hres, -, hfp⟩ := h
  have hrun := fun s => framedArgs_runs (s := s) hv.1 hloc g hk h0 hk'
  have hD : argDrop k = argBytes k + 16 := rfl
  refine ⟨framedArgs_verified hv hP hloc ht hk h0 hk' hsat,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp₀ ho hu e₁ e₂ => ?_, (fun ty _ h => by cases ty <;> cases h), ⟨?_, ?_⟩⟩
  · obtain ⟨u₁, v₁, m₁, p₁, f₁, x₁, w₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂, p₂, f₂, x₂, w₂, -⟩ := hrun s₂ h₂
    obtain ⟨hroom₁, hw₁, hrd₁⟩ := argPre (post := post) (leak := leak) hk h0 h₁
    obtain ⟨hroom₂, hw₂, hrd₂⟩ := argPre (post := post) (leak := leak) hk h0 h₂
    obtain ⟨hp, hpP⟩ := hP _ _ hp₀
    have hsp := g.sp _ _ hp
    have hargs := fun i hi => argPub hk h0 hpub hp (i := i) hi
    have hp' := hpP (argState_pub g hk h0 h₁ h₂ hp)
    obtain rfl := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agreeS f₁ [] [] f₂ (hy s₁ s₂ hp₀) (by show s₁.sp - _ = s₂.sp - _; rw [hsp]) hu rfl).2
    obtain ⟨o₁, o₂, o₃, o₄, -, o₆, o₇, o₈, o₉, o₁₀, o₁₁, o₁₂⟩ := ho
    -- The memory outside the regions, the arguments' bytes included.
    have hmem : ∀ x, (∀ r ∈ s₁.rd.dropLast ++ s₁.wr, ¬ r.Contains x 1) → s₁.mem x = s₂.mem x := fun x hx => by
      by_cases hc : (x - s₁.sp).toNat < 8 * k
      · exact argByte hsp hargs hc
      · refine o₁₂ x fun r hr => ?_
        obtain ⟨rs, hrs⟩ := List.getLast?_eq_some_iff.mp hrd₁
        have hdl : s₁.rd = s₁.rd.dropLast ++ [⟨s₁.sp, 8 * k⟩] := by rw [hrs, List.dropLast_concat]
        rw [hdl, List.append_assoc] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hx r (List.mem_append_left _ hr)
        · rcases List.mem_append.mp hr with hr | hr
          · rw [List.mem_singleton.mp hr]; exact hc
          · exact hx r (List.mem_append_right _ hr)
    have hcopy : ∀ x, (x - (s₁.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k → (argState k s₁).mem x = (argState k s₂).mem x := fun x hx => by
      have hx' : (x - (s₂.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k := by rw [← hsp]; exact hx
      have hy : x + BitVec.ofNat 64 (argDrop k) - s₁.sp = x - (s₁.sp - BitVec.ofNat 64 (argDrop k)) := sub_sub_add _ _ _
      have : s₁.mem (x + BitVec.ofNat 64 (argDrop k)) = s₂.mem (x + BitVec.ofNat 64 (argDrop k)) :=
        argByte hsp hargs (by rw [hy]; exact hx)
      simp only [argState, moved, State.gh, ov, argCopy, hx, hx', ite_true, Option.getD_some, this]
    have hout : Outside 0 (argState k s₁) (argState k s₂) := by
      refine ⟨by simp only [argState, moved, State.gh, o₁, hsp], o₂, fun r hr => ?_, ?_, by simp only [argState, moved, State.gh, hsp],
        o₆, o₇, o₈, o₉, o₁₀, o₁₁, fun x hx => ?_⟩
      · simp only [argState, moved, hargs (k - 1) (by omega_using [h0]), hsp]
        split
        · rfl
        · split
          · rfl
          · exact o₃ r hr
      · exact o₄
      · have hc : ¬ (x - (s₁.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k :=
          hx ⟨s₁.sp - BitVec.ofNat 64 (argDrop k), 8 * k⟩ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
        have hc' : ¬ (x - (s₂.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k := by rw [← hsp]; exact hc
        have := hmem x fun r hr => hx r (by
          rcases List.mem_append.mp hr with hr | hr
          · exact List.mem_append_left _ (List.mem_append_left _ hr)
          · exact List.mem_append_right _ hr)
        simp only [argState, moved, State.gh, ov, argCopy, hc, hc', ite_false, Option.getD_none, this]
    obtain ⟨-, -, r₃, r₄, -, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂⟩ := hres _ _ _ _ _ _ p₁ p₂ hp' hout hu f₁ f₂
    obtain ⟨hrd, hwr, -⟩ := Exec.rdwr f₁
    -- The code leaves the copies as they were.
    have hkeep : ∀ {s v : State}, argDrop k ≤ s.sp.toNat → n + argDrop k ≤ s.sp.toNat → Exec isa c (argState k s) u₁ v → ∀ x, (∀ r ∈ s.wr, ¬ r.Contains x 1) →
        (x - (s.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k → v.mem x = (argState k s).mem x := by
      intro s v hD' hroom f x hx hc
      have hlt := s.sp.isLt
      have hb := (argBytes_ge k).1
      have hpn : (s.sp - BitVec.ofNat 64 (argDrop k)).toNat = s.sp.toNat - argDrop k := toNat_sub_ofNat' hD'
      refine Exec.frameSp f (by omega_using [hdep, hroom, hlt]) x fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact hx r hr
      · rw [List.mem_singleton.mp hr]
        intro hx'
        have hx' : (x - (s.sp - BitVec.ofNat 64 (argDrop k) - BitVec.ofNat 64 (16 * c.aarch64Depth))).toNat < 16 * c.aarch64Depth := hx'
        have hqn : (s.sp - BitVec.ofNat 64 (argDrop k) - BitVec.ofNat 64 (16 * c.aarch64Depth)).toNat = s.sp.toNat - argDrop k - 16 * c.aarch64Depth := by
          rw [toNat_sub_ofNat' (by omega_using [hpn, hroom, hdep]), hpn]
        have h₁ := (sub_lt_iff (by omega_using [hqn, hroom, hdep, hlt])).mp hx'
        have h₂ := (sub_lt_iff (by omega_using [hpn, hb, hD, hD', hlt])).mp hc
        omega_using [h₁, h₂, hqn, hpn, hroom, hdep]
    have hend : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → v₁.mem x = v₂.mem x := fun x hx => by
      by_cases hc : (x - (s₁.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k
      · rw [hkeep (Nat.le_trans (Nat.le_add_left _ _) hroom₁) hroom₁ f₁ x (fun r hr => hx r (List.mem_append_right _ hr)) hc,
          hkeep (Nat.le_trans (Nat.le_add_left _ _) hroom₂) hroom₂ f₂ x (fun r hr => hx r (List.mem_append_right _ (o₂ ▸ hr))) (hsp ▸ hc), hcopy x hc]
      · refine r₁₂ x fun r hr => ?_
        rw [hrd, hwr] at hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp (show r ∈ s₁.rd.dropLast ++ [_] from hr) with hr | hr
          · exact hx r (List.mem_append_left _ (List.dropLast_subset _ hr))
          · rw [List.mem_singleton.mp hr]; exact hc
        · exact hx r (List.mem_append_right _ hr)
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    refine ⟨o₁, o₂, fun r hr => ?_, r₄, hsp, r₆, r₇, r₈, r₉, r₁₀, r₁₁, fun x hx => ?_⟩
    · simp only [framedEnd, argClosed]
      rw [o₃ .x30 (by decide), o₃ .x29 (by decide), r₃ r hr]
    · show m₁ x = m₂ x
      have hrec : withRecord s₁ x = withRecord s₂ x := by
        simp only [withRecord, Mem.write]
        rw [o₃ .x30 (by decide), o₃ .x29 (by decide), hsp, o₁₂ x hx]
      rw [w₁, w₂, show record s₂ = record s₁ by simp only [record, hsp]]
      have hcl : (argClosed k s₁ v₁).unknowns = (argClosed k s₂ v₂).unknowns := by simp only [argClosed, hun]
      have hcm : (argClosed k s₁ v₁).mem x = (argClosed k s₂ v₂).mem x := by
        show lose v₁.mem _ _ v₁.unknowns x = lose v₂.mem _ _ v₂.unknowns x
        rw [hun, hsp]; simp only [lose]; rw [hend x hx]
      rw [hcl, hcm, hsp]; simp only [lose]; rw [hrec]
  · refine ⟨rfl, rfl, fun h => (Bool.noConfusion h), ⟨rfl, fun _ h => by cases h⟩,
      rfl, rfl, fun _ => ⟨⟨fun _ _ h => (by cases h), fun _ _ h => ?_, fun _ _ _ h => (by cases h)⟩,
        ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ h => ?_⟩⟩,
      copyArgs_fpSafe _ _, hfp.sets⟩
    · simp only [isa, push] at h
      split at h <;> cases h
      rfl
    · simp only [isa, pop] at h
      split at h <;> cases h
      rfl
  · intro s t s' hs e
    obtain ⟨u, v, m, -, -, x, -⟩ := hrun s hs
    rw [(Exec.det e x).2]; rfl

/-- `framedArgs_keptP`, for what the contract makes public. -/
theorem framedArgs_kept {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract (abi.withTables sig ts) pre post wa n leak) rb)
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hy : ∀ s₁ s₂, (abi.withTables sig ts).pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n) (hdep : 16 * c.aarch64Depth ≤ n)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 2000) (hpub : stackPub sig = true)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    VerifiedScrubbed target (framedArgs k c) (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) rb :=
  framedArgs_keptP h (fun _ _ hp => ⟨hp, id⟩) hloc ht (fun s₁ s₂ hp =>
    hy s₁ s₂ (contract_pub (pre := pre) (post := post) (stack := n + argDrop k) (wa := wa) hp)) hdep hk h0 hk' hpub hsat

end

/-! ## With frame records in the functions it calls -/

section
variable {sig : Sig} {ts : List (String × List FnTable)} {K : Nat → Contract isa} {stack N k d rb : Nat} {c : Prog isa}
  {skip : List String}

/-- `framed_recordedT` for a function of which `k` arguments are on the stack: `argDrop k` bytes of its stack hold their
copies and its frame record. -/
theorem framedArgs_recordedT (hl : LocalContract (abi.withTables sig ts) sig K)
    (h : VerifiedScrubbed target c (K stack) rb) (hc : recordable stack c ts = true) (ht : tablesFit sig.params ts = true)
    (hsat : ∃ s, (K N).pre s) (hN : N = stack + 16 * d + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide) (hk' : k < 2000 := by decide)
    (hpub : stackPub sig = true := by decide) :
    VerifiedScrubbed target (framedArgs k (recordCalls d c skip)) (K N) rb := by
  subst hN
  have hsat' : ∃ s, (K (stack + 16 * d)).pre s := by
    obtain ⟨pre, post, wa, leak, hK, -⟩ := hl
    rw [hK] at hsat ⊢
    exact RecAbi.abi.stackMonoT (Nat.le_add_right _ _) hsat
  have h := recordedT (d := d) (skip := skip) RecAbi.abi hl h hc ht hsat'
  simp only [recordable, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  rw [hK] at h hsat ⊢
  exact framedArgs_kept h hloc ht (fun s₁ s₂ hp n hn => tablesCall_pub hc.2 s₁ s₂ hp n (by rwa [recordCalls_inames] at hn))
    (by have := recordCalls_depth₁ (skip := skip) d c; omega_using [this, hc]) hk h0 hk' hpub hsat

/-- `framedArgs_recordedT` for a function that calls none indirectly. -/
theorem framedArgs_recorded (hl : LocalContract abi sig K) (h : VerifiedScrubbed target c (K stack) rb)
    (hc : recordable stack c = true) (hsat : ∃ s, (K N).pre s) (hN : N = stack + 16 * d + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide) (hk' : k < 2000 := by decide)
    (hpub : stackPub sig = true := by decide) :
    VerifiedScrubbed target (framedArgs k (recordCalls d c skip)) (K N) rb :=
  framedArgs_recordedT (ts := []) hl h hc rfl hsat hN hk h0 hk' hpub

end

/-- The frames `framedArgs k` adds to its code's. -/
theorem depth_framedArgs (k : Nat) (c : Prog isa) : (framedArgs k c).aarch64Depth = c.aarch64Depth + argDrop k / 16 := by
  have h : ((argBytes k + 16) / 16) = argBytes k / 16 + 1 := Nat.add_div_right _ (by decide)
  simp only [framedArgs, depth_framed, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, argDrop, h]
  omega_using []

theorem inames_framedArgs (k : Nat) (c : Prog isa) : inames (framedArgs k c) = inames c := rfl

/-- A check of every instruction, of code that `framedArgs k` runs: of its own instructions, and of the code's. -/
theorem recAll_framedArgs {p : Instr → Bool} {k : Nat} {c : Prog isa}
    (hp : (.alloc (argBytes k) :: .free (argBytes k) :: copyArgs (argBytes k) k).all p = true) :
    recAll p (framedArgs k c) = recAll p c := by
  simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hp
  rw [framedArgs, recAll_framed]
  have hb : recAll p (.block (copyArgs (argBytes k) k) : Prog isa) = true := recAll_of_all (List.all_eq_true.mpr hp.2.2)
  simp only [recAll, hp.1, hp.2.1, Bool.true_and, Bool.and_true] at hb ⊢
  rw [hb, Bool.true_and]

/-- What a cleanup that clears the link registers needs of code that `framedArgs k` runs, over `argDrop k` more bytes, from
what it needs of the code. -/
theorem scrubSide_framedArgs {c : Prog isa} {k W rb : Nat} {cl : VG.Impl.Scrub.AArch64.Clear} {ts : List (String × List FnTable)}
    (hs : scrubSide c W rb cl ts = true) (hW : 0 < W) (hW' : W + argDrop k < 4096)
    (hl : (linkRegs.all fun q => !(keptG cl).contains q) = true)
    (hp : (.alloc (argBytes k) :: .free (argBytes k) :: copyArgs (argBytes k) k).all
      (sideI (RegSet.ofList (keptG cl)) (RegSet.ofList (keptV cl))) = true) :
    scrubSide (framedArgs k c) (W + argDrop k) rb cl ts = true := by
  have h16 : argDrop k % 16 = 0 ∧ 0 < argDrop k := by have := argBytes_ge k; simp only [argDrop]; omega_using [this]
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, Nat.pos_iff_ne_zero.mp (Nat.add_pos_left hW _), ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hs ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, -⟩ := hs
  exact ⟨⟨⟨⟨⟨⟨⟨hW', by omega_using [h2, h16]⟩, by rw [depth_framedArgs]; omega_using [h3, h16]⟩, h4⟩, h5⟩, h6⟩,
    (recAll_framedArgs hp).trans h7⟩, by rw [hl, Bool.or_true]⟩

/-! ## Code with a contract of its own

For code whose contract is not a signature's (`Sig.contract`), such as an internal function's. -/

/-- What `framedArgs k` needs of the state it is called from, for code that uses `n` bytes of stack: room for them and
the arguments' copies, apart from every buffer, and the argument area, the last of the regions it may read. -/
structure ArgRoom (k n : Nat) (s : State) : Prop where
  room : n + argDrop k ≤ s.sp.toNat
  wrap : s.sp.toNat + 8 * k ≤ 2 ^ 64
  rd : s.rd.getLast? = some ⟨s.sp, 8 * k⟩
  apart : ∀ r ∈ s.rd ++ s.wr, (below s.sp (n + argDrop k)).Disjoint r

/-- The copies change no byte but below the caller's stack pointer. -/
theorem argState_mem (k : Nat) (s : State) : Frame [below s.sp (argDrop k)] s.mem (argState k s).mem := fun x hx => by
  have hc : ¬ (x - (s.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k := fun hc => hx _ (List.mem_singleton_self _)
    (Nat.le_trans (Nat.succ_le_of_lt hc) (Nat.le_trans (argBytes_ge k).1 (Nat.le_add_right _ _)))
  simp only [argState, moved, State.gh, ov, argCopy, hc, ite_false, Option.getD_none]

theorem sub_sub_eq (p d e : Addr) : p - d - e = p - (e + d) := by bv_omega

namespace ArgRoom
variable {k n : Nat} {s : State} (h : ArgRoom k n s)
include h

theorem drop_le : argDrop k ≤ s.sp.toNat := Nat.le_trans (Nat.le_add_left _ _) h.room

/-- The code's arguments on the stack are the caller's. -/
theorem arg {i : Nat} (hi : i < k) : stackArg (argState k s) i = stackArg s i := (argState_arg h.drop_le h.wrap hi).1

omit h in
/-- The regions apart from the stack `framedArgs k c` uses are apart from what `c` uses. -/
theorem below_sub : Region.Sub (below (argState k s).sp n) (below s.sp (n + argDrop k)) := by
  have : (argState k s).sp - BitVec.ofNat 64 n = s.sp - BitVec.ofNat 64 (n + argDrop k) := by
    rw [BitVec.ofNat_add, ← sub_sub_eq]; rfl
  intro x hx
  simp only [Region.Contains, this] at hx ⊢
  exact Nat.le_trans hx (Nat.le_add_right _ _)

/-- What `framedArgs k c` does, from what `c` does. -/
theorem run {c : Prog isa} (h0 : 0 < k) (hk : k < 2000) {Q : State → Prop}
    (hc : ∃ t u, Exec isa c (argState k s) t u ∧ abiPreserved (argState k s) u ∧ Q u) :
    ∃ t s', Exec isa (framedArgs k c) s t s' ∧ abiPreserved s s' ∧
      ∃ u, Q u ∧ s'.gpr .x0 = u.gpr .x0 ∧ Frame [below s.sp (argDrop k)] u.mem s'.mem := by
  obtain ⟨t, u, he, hab, hq⟩ := hc
  have hD : argDrop k = argBytes k + 16 := rfl
  have hdr := h.drop_le
  have hrec : Region.Sub (record s) (below s.sp (n + argDrop k)) :=
    Offset.sub_below s.sp (a := 16) (n := 16) (b := n + argDrop k) (m := n + argDrop k) (by omega_using [hD]) (by omega_using [hD])
  obtain ⟨m, e, hm⟩ := framedArgs_run h0 hk hdr h.wrap h.rd (fun r hr => (h.apart r hr).sub_left hrec) he
  refine ⟨_, _, e, ⟨fun r hr => ?_, rfl, hab.2.2⟩, u, hq, rfl, fun x hx => ?_⟩
  · have h29 : r ≠ .x29 := by rintro rfl; exact absurd hr (by decide)
    have h16 : r ≠ .x16 := by rintro rfl; exact absurd hr (by decide)
    by_cases h30 : r = .x30
    · subst h30; rfl
    · have := hab.1 r hr
      simp only [argState, moved, h16, h29, ite_false] at this
      simp only [framedEnd, argClosed, h29, h30, ite_false]; exact this
  · have hx := hx _ (List.mem_singleton_self _)
    refine (hm x).trans ((ite_eq_right fun hc => hx ?_).trans (ite_eq_right fun hc => hx ?_))
    · exact Offset.sub_below s.sp (a := 16) (n := 16) (b := argDrop k) (m := argDrop k) (by omega_using [hD]) (by omega_using [hD]) x hc
    · exact Nat.le_trans (Nat.succ_le_of_lt hc) (Nat.le_add_right _ _)

end ArgRoom

/-- `framedArgs k c` is constant time where `c` is. -/
theorem framedArgs_constantTime {c : Prog isa} {k n : Nat} (h0 : 0 < k) (hk : k < 2000) {pre pre' : State → Prop}
    {pub pub' : State → State → Prop} (hr : ∀ s, pre s → ArgRoom k n s) (hp : ∀ s, pre s → pre' (argState k s))
    (hs : ∀ s₁ s₂, pub s₁ s₂ → s₁.sp = s₂.sp) (hpub : ∀ s₁ s₂, pre s₁ → pre s₂ → pub s₁ s₂ → pub' (argState k s₁) (argState k s₂))
    (hx : ∀ s, pre' s → ∃ t u, Exec isa c s t u) (h : ConstantTime isa pre' pub' c) :
    ConstantTime isa pre pub (framedArgs k c) := fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hq e₁ e₂ => by
  obtain ⟨v₁, u₁, f₁⟩ := hx _ (hp _ h₁)
  obtain ⟨v₂, u₂, f₂⟩ := hx _ (hp _ h₂)
  have hd : ∀ {s}, ArgRoom k n s → ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r := fun {s} g r hr =>
    (g.apart r hr).sub_left (Offset.sub_below s.sp (a := 16) (n := 16) (b := n + argDrop k) (m := n + argDrop k)
      (by unfold argDrop; omega_using []) (by unfold argDrop; omega_using []))
  obtain ⟨_, x₁, -⟩ := framedArgs_run h0 hk (hr _ h₁).drop_le (hr _ h₁).wrap (hr _ h₁).rd (hd (hr _ h₁)) f₁
  obtain ⟨_, x₂, -⟩ := framedArgs_run h0 hk (hr _ h₂).drop_le (hr _ h₂).wrap (hr _ h₂).rd (hd (hr _ h₂)) f₂
  rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, hs _ _ hq, h _ _ _ _ _ _ (hp _ h₁) (hp _ h₂) (hpub _ _ h₁ h₂ hq) f₁ f₂]

end VG.AArch64
