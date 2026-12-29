module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.TableRegion
public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Exec

/-!
# A contract with its arguments moved down the stack (x86, 32-bit)

Every argument is on the stack. If a state `s` meets a function's contract with
`n + d` bytes of stack, then a state `σ` whose stack pointer is `d` bytes lower,
with copies of the arguments where the function finds them, meets it with `n`
(`contract_pre_moved`), given that the contract reads the memory only within
the function's buffers (`EntryLocal`): `Moved` says what `σ` is, and `movedRd`
and `movedWr` are its permissions, those of `s` with the argument area moved.
What the contract says on return from `σ` it says from `s`
(`contract_post_moved`), and what it says is public it says of both
(`contract_pub_moved`).

`MoveAbi` is what this needs of the calling convention: it holds of `abi`, and
of `abi` with tables of constants, addresses of functions and tables of
functions (`MoveAbi.consts`, `.fns`, `.tables`).
-/

@[expose] public section

namespace VG.X86

open Scrub (ScrubAbi)

/-- The argument area of `m` slots of a function called with `esp = p`. -/
def argsAt (p : BitVec 32) (m : Nat) : Region := ⟨(p + 4).setWidth 64, 4 * m⟩

/-- `σ` is `s` with its stack pointer `d` bytes lower and its `m` argument
slots copied there, the memory outside those `d` bytes unchanged. -/
structure Moved (d m : Nat) (s σ : State) : Prop where
  esp : σ.gpr .esp = s.gpr .esp - BitVec.ofNat 32 d
  room : d ≤ (s.gpr .esp).toNat
  args : ∀ i < m, arg σ i = arg s i
  mem : ∀ x, ¬ (below (s.gpr .esp) d).Contains x 1 → σ.mem x = s.mem x
  syms : σ.syms = s.syms

/-- `l` with its region before the last `j`, the argument area, replaced by `a`:
tables of constants (`Abi.withConsts`), `j` of them, follow it. -/
def moveArea (j : Nat) (a : Region) (l : List Region) : List Region :=
  (l.take (l.length - j)).dropLast ++ a :: l.drop (l.length - j)

theorem moveArea_of (B C : List Region) (x a : Region) : moveArea C.length a (B ++ x :: C) = B ++ a :: C := by
  have e : (B ++ x :: C).length - C.length = (B ++ [x]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega_using []
  have e' : B ++ x :: C = (B ++ [x]) ++ C := by simp only [List.append_assoc, List.singleton_append]
  unfold moveArea
  rw [e, e', List.take_left, List.drop_left, List.dropLast_concat]

/-- The regions `σ` may read: those of `s`, the argument area moved, if it is there. -/
def movedRd (j m : Nat) (wa : Bool) (d : Nat) (s : State) : List Region :=
  if m = 0 ∨ wa = true then s.rd else moveArea j (argsAt (s.gpr .esp - BitVec.ofNat 32 d) m) s.rd

/-- The regions `σ` may write: those of `s`, the argument area moved, if it is there. -/
def movedWr (m : Nat) (wa : Bool) (d : Nat) (s : State) : List Region :=
  if m = 0 ∨ wa = false then s.wr else moveArea 0 (argsAt (s.gpr .esp - BitVec.ofNat 32 d) m) s.wr

/-- The widths of the machine-level arguments of `sig`. -/
theorem args_widths (sig : Sig) : abi.args (widths sig) = some (stackArgs sig) := args_stack sig

theorem below_contains {e : BitVec 32} {d : Nat} (hd : d ≤ e.toNat) {x : Addr} :
    (below e d).Contains x 1 ↔ e.toNat - d ≤ x.toNat ∧ x.toNat < e.toNat := by
  have h1 := sub_toNat hd
  have := e.isLt
  have := x.isLt
  simp only [Region.Contains]
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (a := e.toNat - d) (by omega_using [e.isLt])]
  rcases Nat.lt_or_ge x.toNat (e.toNat - d) with h | h
  · rw [Nat.mod_eq_of_lt (by omega_using [h, e.isLt])]; omega_using [h, e.isLt, hd]
  · rw [show 2 ^ 64 - (e.toNat - d) + x.toNat = x.toNat - (e.toNat - d) + 2 ^ 64 by omega_using [h, e.isLt],
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_using [x.isLt])]
    omega_using [h, hd]

theorem argsAt_contains {e : BitVec 32} {m : Nat} (hm : e.toNat + 4 + 4 * m ≤ 2 ^ 32) (h0 : 0 < m) {x : Addr} :
    (argsAt e m).Contains x 1 ↔ e.toNat + 4 ≤ x.toNat ∧ x.toNat < e.toNat + 4 + 4 * m := by
  have h4 : (e + 4).toNat = e.toNat + 4 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show e.toNat + 4 < 2 ^ 32; omega_using [hm, h0])
  have := x.isLt
  simp only [argsAt, Region.Contains]
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, h4, Nat.mod_eq_of_lt (a := e.toNat + 4) (by omega_using [hm])]
  rcases Nat.lt_or_ge x.toNat (e.toNat + 4) with h | h
  · rw [Nat.mod_eq_of_lt (by omega_using [h, hm])]; omega_using [h, hm]
  · rw [show 2 ^ 64 - (e.toNat + 4) + x.toNat = x.toNat - (e.toNat + 4) + 2 ^ 64 by omega_using [h, hm],
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_using [x.isLt])]
    omega_using [h]

/-- The moved argument area lies in the `d` bytes below the stack pointer. -/
theorem argsAt_sub_below {e : BitVec 32} {d m : Nat} (hd : d ≤ e.toNat) (hm : 4 + 4 * m ≤ d) (h0 : 0 < m) :
    Region.Sub (argsAt (e - BitVec.ofNat 32 d) m) (below e d) := by
  intro x hx
  have hs := sub_toNat hd
  have := e.isLt
  rw [argsAt_contains (by rw [hs]; omega_using [hd, hm, e.isLt]) h0, hs] at hx
  rw [below_contains hd]
  omega_using [hx, hm, hd]

theorem argAddr_zero (s : State) (m : Nat) : (⟨argAddr s 0, 4 * m⟩ : Region) = argsAt (s.gpr .esp) m := rfl

/-! ## The calling conventions -/

/-- What moving the arguments needs of a calling convention `A`: `abi`'s, possibly
with `j` tables of constants and with functions' addresses and tables of
functions. -/
structure MoveAbi (A : Abi isa) (sig : Sig) (j : Nat) : Prop where
  scr : ScrubAbi A
  args : A.args = abi.args
  argArea : A.argArea = abi.argArea
  aligns : A.alignsBufs = false
  rd : ∀ s, A.rd s = s.rd.take (s.rd.length - j)
  len : ∀ ws n s, A.wf ws n s → j ≤ s.rd.length
  fits : ∀ {ws n s}, A.wf ws n s → abi.wf ws n s
  wf : ∀ {n d s σ}, A.wf (widths sig) (n + d) s → Moved d (slots sig) s σ → 4 + 4 * slots sig ≤ d →
    stackArgs sig σ = stackArgs sig s →
    EntryLocal.AgreeLists 32 s.mem σ.mem sig.params (stackArgs sig s) →
    j ≤ σ.rd.length → σ.rd.drop (σ.rd.length - j) = s.rd.drop (s.rd.length - j) →
    (∀ r ∈ σ.wr, r ∈ s.wr ∨ Region.Sub r (below (s.gpr .esp) d)) → A.wf (widths sig) n σ
  pub : ∀ {d s₁ s₂ σ₁ σ₂}, A.pub s₁ s₂ → Moved d (slots sig) s₁ σ₁ → Moved d (slots sig) s₂ σ₂ →
    stackArgs sig σ₁ = stackArgs sig s₁ → stackArgs sig σ₂ = stackArgs sig s₂ →
    EntryLocal.AgreeLists 32 s₁.mem σ₁.mem sig.params (stackArgs sig s₁) →
    EntryLocal.AgreeLists 32 s₂.mem σ₂.mem sig.params (stackArgs sig s₂) → A.pub σ₁ σ₂

theorem abi_wf_iff {ws : List Nat} {n : Nat} {s : State} :
    abi.wf ws n s ↔ n ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 4 + argBytes ws ≤ 2 ^ 32 := by
  cases n with
  | zero => exact ⟨fun h => ⟨Nat.zero_le _, h⟩, fun h => h.2⟩
  | succ n => exact Iff.rfl

theorem Moved.toNat {d m : Nat} {s σ : State} (h : Moved d m s σ) :
    (σ.gpr .esp).toNat = (s.gpr .esp).toNat - d := by rw [h.esp, sub_toNat h.room]

theorem abi_wf_moved {ws : List Nat} {n d m : Nat} {s σ : State} (h : abi.wf ws (n + d) s) (hm : Moved d m s σ) :
    abi.wf ws n σ := by
  rw [abi_wf_iff] at h ⊢
  rw [hm.toNat]
  omega_using [h]

theorem MoveAbi.plain (sig : Sig) : MoveAbi abi sig 0 where
  scr := ScrubAbi.plain
  args := rfl
  argArea := rfl
  aligns := rfl
  rd s := (List.take_length).symm
  len _ _ _ _ := Nat.zero_le _
  fits h := h
  wf h hm _ _ _ _ _ _ := abi_wf_moved h hm
  pub h h₁ h₂ _ _ _ _ := by
    show _ = _
    rw [h₁.esp, h₂.esp, show _ = _ from h]

/-- The `n + d` bytes below the stack pointer hold the `d` there, and the `n`
below the lower one. -/
theorem below_split {e : BitVec 32} {n d : Nat} (h : n + d ≤ e.toNat) :
    Region.Sub (below e d) (below e (n + d)) ∧ Region.Sub (below (e - BitVec.ofNat 32 d) n) (below e (n + d)) :=
  ⟨below_sub (Nat.le_add_left _ _) h, below_inner (Nat.le_of_eq rfl) h⟩

theorem reserved_mem {n : Nat} {s : State} {r : Region} (h : r ∈ abi.reserved n s) :
    r = ⟨(s.gpr .esp).setWidth 64, 4⟩ ∨ (0 < n ∧ (n ≤ (s.gpr .esp).toNat → r = below (s.gpr .esp) n)) := by
  cases n with
  | zero => simp only [abi, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at h; exact .inl h
  | succ n =>
    simp only [abi, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.imp_right fun h => ⟨Nat.succ_pos _, fun hn => by rw [h]; simp only [below]; rw [Taint.sub_setWidth hn]⟩

theorem below_reserved {n : Nat} {s : State} (h0 : 0 < n) (hn : n ≤ (s.gpr .esp).toNat) :
    below (s.gpr .esp) n ∈ abi.reserved n s := by
  cases n with
  | zero => exact absurd h0 (Nat.lt_irrefl _)
  | succ n => simp only [abi, stackBelow, below, List.mem_cons, List.not_mem_nil, or_false]
              exact .inr (by rw [Taint.sub_setWidth hn])

/-- What is apart from the stack a contract reserves in `s` is apart from what it
reserves in `σ`, which lies within it. -/
theorem reserved_moved {n d m : Nat} {s σ : State} (hm : Moved d m s σ) (hd : 4 ≤ d) (hn : n + d ≤ (s.gpr .esp).toNat)
    {t : Region} (h : (below (s.gpr .esp) (n + d)).Disjoint t) : ∀ r ∈ abi.reserved n σ, r.Disjoint t := by
  intro r hr
  have hσ := hm.toNat
  rcases reserved_mem hr with rfl | ⟨-, hr⟩
  · refine Region.Disjoint.sub_left h fun x hx => ?_
    refine (below_split hn).1 x ?_
    rw [below_contains (by omega_using [hn])]
    have hx' : (x - (σ.gpr .esp).setWidth 64).toNat + 1 ≤ 4 := hx
    have hlt := (s.gpr .esp).isLt
    have hx2 := x.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, hσ,
      Nat.mod_eq_of_lt (a := (s.gpr .esp).toNat - d) (by omega_using [hlt])] at hx'
    omega_using [hx', hd, hn, hlt, hx2]
  · rw [hr (by rw [hσ]; omega_using [hn]), hm.esp]
    exact Region.Disjoint.sub_left h (below_split hn).2

/-- The addresses of the statics. -/
abbrev symAt (s : State) (name : String) : BitVec 64 := (s.syms name).setWidth 64

theorem consts_wf_iff {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {ws : List Nat} {n : Nat}
    {s : State} : (abi.withConsts (c :: cs)).wf ws n s ↔ abi.wf ws n s ∧
      s.rd.drop (s.rd.length - (c :: cs).length) = Abi.constRegions (symAt s) (c :: cs) ∧
      Abi.constsHeld s.mem (symAt s) (c :: cs) ∧
      (∀ t ∈ Abi.constRegions (symAt s) (c :: cs), t.base.toNat + t.len ≤ 2 ^ 32 ∧
        (∀ r ∈ s.wr, t.Disjoint r) ∧ ∀ r ∈ abi.reserved n s, t.Disjoint r) ∧
      ∀ t ∈ Abi.constRegions (symAt s) (c :: cs), t.base.toNat % 64 = 0 := Iff.rfl

theorem consts_wf_moved {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {ws : List Nat} {n d m : Nat}
    {s σ : State} (h : (abi.withConsts (c :: cs)).wf ws (n + d) s) (hm : Moved d m s σ) (hd : 4 ≤ d)
    (hdrop : σ.rd.drop (σ.rd.length - (c :: cs).length) = s.rd.drop (s.rd.length - (c :: cs).length))
    (hwr : ∀ r ∈ σ.wr, r ∈ s.wr ∨ Region.Sub r (below (s.gpr .esp) d)) : (abi.withConsts (c :: cs)).wf ws n σ := by
  rw [consts_wf_iff] at h ⊢
  obtain ⟨hw, hdr, hheld, hreg, hal⟩ := h
  have hroom := (abi_wf_iff.mp hw).1
  have hf : symAt σ = symAt s := by funext x; rw [symAt, symAt, hm.syms]
  have hbelow := below_reserved (s := s) (n := n + d) (by omega_using [hd]) hroom
  rw [hf]
  refine ⟨abi_wf_moved hw hm, hdrop.trans hdr, ?_, ?_, hal⟩
  · intro t ht i hi
    rw [← hheld t ht i hi]
    refine EntryLocal.readW_ctx fun k hk => hm.mem _ fun hx => ?_
    refine (hreg _ (List.mem_map_of_mem ht)).2.2 _ hbelow _ ?_ ((below_split hroom).1 _ hx)
    simp only [Region.Contains]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega_using [hk, hi])
  · intro t ht
    obtain ⟨a, b, e⟩ := hreg t ht
    refine ⟨a, fun r hr => ?_, fun r hr => (reserved_moved hm hd hroom (e _ hbelow).symm r hr).symm⟩
    rcases hwr r hr with hr | hr
    · exact b r hr
    · exact ((e _ hbelow).symm.sub_left fun x hx => (below_split hroom).1 x (hr x hx)).symm

theorem MoveAbi.consts (sig : Sig) (cs : List (String × List (BitVec 64))) :
    MoveAbi (abi.withConsts cs) sig cs.length := by
  cases cs with
  | nil => exact MoveAbi.plain sig
  | cons c cs =>
    refine ⟨ScrubAbi.consts _, rfl, rfl, rfl, fun _ => rfl, fun ws n s h => ?_, fun h => h.1,
      fun h hm hd _ _ _ hdrop hwr => consts_wf_moved h hm (by omega_using [hd]) hdrop hwr,
      fun h h₁ h₂ a₁ a₂ l₁ l₂ => ⟨(MoveAbi.plain sig).pub h.1 h₁ h₂ a₁ a₂ l₁ l₂, fun t ht => ?_⟩⟩
    · have h := congrArg List.length (consts_wf_iff.mp h).2.1
      rw [List.length_drop, Abi.constRegions, List.length_map] at h
      omega_using [h]
    · have e := h.2 t ht
      dsimp only at e ⊢
      rw [h₁.syms, h₂.syms]; exact e

theorem MoveAbi.fns {A : Abi isa} {sig : Sig} {j : Nat} (h : MoveAbi A sig j) (fs : List String) :
    MoveAbi (A.withFns fs) sig j := by
  cases fs with
  | nil => exact h
  | cons f fs =>
    have hs := h.scr
    refine ⟨⟨hs.ptrBits, hs.mem, hs.ret, hs.reserved, hs.wr, hs.wf, fun _ _ h => hs.pub _ _ h.1, hs.rdSub, hs.argsLen⟩,
      h.args, h.argArea, h.aligns, h.rd, h.len, h.fits, h.wf, fun hp h₁ h₂ a₁ a₂ l₁ l₂ =>
        ⟨h.pub hp.1 h₁ h₂ a₁ a₂ l₁ l₂, fun g hg => ?_⟩⟩
    have e := hp.2 g hg
    dsimp only at e ⊢
    rw [h₁.syms, h₂.syms]; exact e

/-- Tables of functions are held where the memory agrees on the function's lists. -/
theorem tableHeld_moved {sig : Sig} {ts : List (String × List FnTable)} (ht : tablesFit sig.params ts = true)
    {s σ : State} (hy : σ.syms = s.syms) (ha : EntryLocal.AgreeLists 32 s.mem σ.mem sig.params (stackArgs sig s)) :
    ∀ t ∈ ts, ∀ p, (Sig.wordIndex sig.params t.1).map (fun k => (stackArgs sig s).getD k 0) = some p →
      ∀ T ∈ t.2, (Abi.tableHeld 32 s.mem p (T.words isa s) ↔ Abi.tableHeld 32 σ.mem p (T.words isa σ)) := by
  intro t h p hp T hT
  have h := List.all_eq_true.mp ht t h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hw : T.words isa σ = T.words isa s := by
    show T.fns.map (fun n => (σ.syms n).setWidth 64) ++ _ = T.fns.map (fun n => (s.syms n).setWidth 64) ++ _
    rw [hy]
  rw [hw]
  split at h
  · next y I e =>
    have hT := of_decide_eq_true (List.all_eq_true.mp h T hT)
    refine tableHeld_congr (n := I.words) ?_ fun a hx =>
      ha _ (table_mem (pb := 32) (stackArgs_length sig s) e hk) a hx
    rw [FnTable.words, List.length_append, List.length_map]; exact hT
  · cases h

theorem MoveAbi.tables {A : Abi isa} {sig : Sig} {j : Nat} (h : MoveAbi A sig j) (ts : List (String × List FnTable))
    (ht : tablesFit sig.params ts = true) : MoveAbi (A.withTables sig ts) sig j := by
  cases ts with
  | nil => exact h
  | cons t ts =>
    have hpb := h.scr.ptrBits
    have hmem := h.scr.mem
    have hfn : ∀ {s σ : State} {f}, σ.syms = s.syms → isa.fnAddr σ f = isa.fnAddr s f := fun {s σ f} hy => by
      show (σ.syms f).setWidth 64 = (s.syms f).setWidth 64; rw [hy]
    refine ⟨h.scr.tables sig _, h.args, h.argArea, h.aligns, h.rd, fun ws n s hw => h.len ws n s hw.1,
      fun hw => h.fits hw.1, ?_, ?_⟩
    · intro n d s σ hw hm hd ha hl hj hdrop hwr
      obtain ⟨hw, ht₁, ht₂⟩ := hw
      refine ⟨h.wf hw hm hd ha hl hj hdrop hwr, ?_, ?_⟩
      · simp only [h.args, args_widths, hpb, hmem] at ht₁ ⊢
        rw [ha]
        intro u hu
        obtain ⟨p, hp, T, hT, hh⟩ := ht₁ u hu
        exact ⟨p, hp, T, hT, (tableHeld_moved ht hm.syms hl u hu p hp T hT).mp hh⟩
      · exact ht₂.imp fun {f g} hfg hne => by rw [hfn hm.syms, hfn hm.syms]; exact hfg hne
    · intro d s₁ s₂ σ₁ σ₂ hp h₁ h₂ a₁ a₂ l₁ l₂
      obtain ⟨hp, hf, hT⟩ := hp
      refine ⟨h.pub hp h₁ h₂ a₁ a₂ l₁ l₂, fun f hf' => by rw [hfn h₁.syms, hfn h₂.syms]; exact hf f hf', ?_⟩
      have hw : abi.args ((sig.words 32).map fun x => x.bits 32) = some (stackArgs sig) := args_stack sig
      simp only [h.args, hpb, hmem, hw] at hT ⊢
      rw [a₁, a₂]
      intro u hu p₁ p₂ e₁ e₂ T hT'
      exact (tableHeld_moved ht h₁.syms l₁ u hu p₁ e₁ T hT').symm.trans
        ((hT u hu p₁ p₂ e₁ e₂ T hT').trans (tableHeld_moved ht h₂.syms l₂ u hu p₂ e₂ T hT'))

end VG.X86
