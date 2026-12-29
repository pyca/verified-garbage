module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.TableRegion
public import VerifiedGarbage.Proof.Framework.Arm.CallF
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Exec

/-!
# A contract with its stack arguments moved down the stack (32-bit ARM)

If a state `s` meets a function's contract with `n + d` bytes of stack, then a
state `σ` whose stack pointer is `d` bytes lower, with the same argument
registers and copies of the stack arguments where the function finds them,
meets it with `n` (`contract_pre_moved`), given that the contract reads the
memory only within the function's buffers (`EntryLocal`): `Moved` says what `σ`
is, and `movedRd` what it may read, which is what `s` may with the argument
area moved. What the contract says on return from `σ` it says from `s`
(`contract_post_moved`), and what it says is public it says of both
(`contract_pub_moved`).

`MoveAbi` is what this needs of the calling convention: it holds of `abi`, and
of `abi` with tables of constants, addresses of functions and tables of
functions (`MoveAbi.consts`, `.fns`, `.tables`).
-/

@[expose] public section

namespace VG.Arm.Rec

open Scrub (ScrubAbi tableFns)
open VG.Arm.FrameStack

/-- The argument area of `m` slots of a function called with `sp = p`. -/
def argsAt (p : BitVec 32) (m : Nat) : Region := ⟨State.addr p, 4 * m⟩

/-- The arguments of `sig` are in the argument registers and in `m` whole slots of the stack. -/
def slotsOk (sig : Sig) (m : Nat) : Bool := decide (nsaa sig = 4 * m) && (locs sig).all (Loc.ok (4 * m))

/-- `σ` is `s` with its stack pointer `d` bytes lower and its `m` stack
argument slots copied there, the memory outside those `d` bytes unchanged. -/
structure Moved (d m : Nat) (s σ : State) : Prop where
  sp : σ.sp = s.sp - BitVec.ofNat 32 d
  room : d ≤ s.sp.toNat
  regs : ∀ r ∈ argRegs, σ.gpr r = s.gpr r
  args : ∀ i < m, stackArg σ i = stackArg s i
  mem : ∀ x, ¬ (belowA s.sp d).Contains x 1 → σ.mem x = s.mem x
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

/-- The regions `σ` may read: those of `s`, the argument area moved, if there is one. -/
def movedRd (j m d : Nat) (s : State) : List Region :=
  if m = 0 then s.rd else moveArea j (argsAt (s.sp - BitVec.ofNat 32 d) m) s.rd

theorem below_contains {e : BitVec 32} {d : Nat} (hd : d ≤ e.toNat) {x : Addr} :
    (belowA e d).Contains x 1 ↔ e.toNat - d ≤ x.toNat ∧ x.toNat < e.toNat := by
  have h1 := sub_toNat' hd
  have := e.isLt
  have := x.isLt
  simp only [Region.Contains, State.addr]
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (a := e.toNat - d) (by omega_using [e.isLt])]
  rcases Nat.lt_or_ge x.toNat (e.toNat - d) with h | h
  · rw [Nat.mod_eq_of_lt (by omega_using [h, e.isLt])]; omega_using [h, e.isLt, hd]
  · rw [show 2 ^ 64 - (e.toNat - d) + x.toNat = x.toNat - (e.toNat - d) + 2 ^ 64 by omega_using [h, e.isLt],
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_using [x.isLt])]
    omega_using [h, hd]

theorem argsAt_contains {e : BitVec 32} {m : Nat} (hm : e.toNat + 4 * m ≤ 2 ^ 32) {x : Addr} :
    (argsAt e m).Contains x 1 ↔ e.toNat ≤ x.toNat ∧ x.toNat < e.toNat + 4 * m := by
  have := x.isLt
  have := e.isLt
  simp only [argsAt, Region.Contains, State.addr]
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := e.toNat) (by omega_using [e.isLt])]
  rcases Nat.lt_or_ge x.toNat e.toNat with h | h
  · rw [Nat.mod_eq_of_lt (by omega_using [h, e.isLt])]; omega_using [h, hm, e.isLt]
  · rw [show 2 ^ 64 - e.toNat + x.toNat = x.toNat - e.toNat + 2 ^ 64 by omega_using [h, e.isLt],
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_using [x.isLt])]
    omega_using [h]

/-- The moved argument area lies in the `d` bytes below the stack pointer. -/
theorem argsAt_sub_below {e : BitVec 32} {d m : Nat} (hd : d ≤ e.toNat) (hm : 4 * m ≤ d) :
    Region.Sub (argsAt (e - BitVec.ofNat 32 d) m) (belowA e d) := by
  intro x hx
  have hs := sub_toNat' hd
  have := e.isLt
  rw [argsAt_contains (by rw [hs]; omega_using [hd, hm, e.isLt]), hs] at hx
  rw [below_contains hd]
  omega_using [hx, hm, hd]

theorem stackArg_zero (s : State) : stackArgAddr s 0 = State.addr s.sp := by
  rw [stackArgAddr, Nat.mul_zero, BitVec.add_zero]

theorem slotsOk_iff {sig : Sig} {m : Nat} :
    slotsOk sig m = true ↔ nsaa sig = 4 * m ∧ (locs sig).all (Loc.ok (4 * m)) = true := by
  simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq]

theorem argArea_slots {sig : Sig} {m : Nat} (h : slotsOk sig m = true) (s : State) :
    argArea sig s = if m = 0 then [] else [(argsAt s.sp m, false)] := by
  rw [argArea, (slotsOk_iff.mp h).1, stackArg_zero]
  by_cases h0 : m = 0
  · subst h0; rfl
  · rw [ite_eq_right (by omega_using [h0]), ite_eq_right h0, argsAt]

/-! ## The calling conventions -/

/-- What moving the arguments needs of a calling convention `A`: `abi`'s, possibly
with `j` tables of constants and with functions' addresses and tables of
functions. -/
structure MoveAbi (A : Abi isa) (sig : Sig) (j m : Nat) : Prop where
  scr : ScrubAbi A
  slots : slotsOk sig m = true
  args : A.args = abi.args
  argArea : A.argArea = abi.argArea
  aligns : A.alignsBufs = false
  rd : ∀ s, A.rd s = s.rd.take (s.rd.length - j)
  len : ∀ ws n s, A.wf ws n s → j ≤ s.rd.length
  fits : ∀ {ws n s}, A.wf ws n s → abi.wf ws n s
  wf : ∀ {n d s σ}, A.wf (widths sig) (n + d) s → Moved d m s σ → 0 < d →
    armArgs sig σ = armArgs sig s →
    EntryLocal.AgreeLists 32 s.mem σ.mem sig.params (armArgs sig s) →
    j ≤ σ.rd.length → σ.rd.drop (σ.rd.length - j) = s.rd.drop (s.rd.length - j) →
    σ.wr = s.wr → A.wf (widths sig) n σ
  pub : ∀ {d s₁ s₂ σ₁ σ₂}, A.pub s₁ s₂ → Moved d m s₁ σ₁ → Moved d m s₂ σ₂ →
    armArgs sig σ₁ = armArgs sig s₁ → armArgs sig σ₂ = armArgs sig s₂ →
    EntryLocal.AgreeLists 32 s₁.mem σ₁.mem sig.params (armArgs sig s₁) →
    EntryLocal.AgreeLists 32 s₂.mem σ₂.mem sig.params (armArgs sig s₂) → A.pub σ₁ σ₂

theorem abi_wf_iff {ws : List Nat} {n : Nat} {s : State} :
    abi.wf ws n s ↔ n ≤ s.sp.toNat ∧ s.sp.toNat + (classify ws 0 0).2 ≤ 2 ^ 32 := by
  cases n with
  | zero => exact ⟨fun h => ⟨Nat.zero_le _, h⟩, fun h => h.2⟩
  | succ n => exact Iff.rfl

theorem Moved.toNat {d m : Nat} {s σ : State} (h : Moved d m s σ) : σ.sp.toNat = s.sp.toNat - d := by
  rw [h.sp, sub_toNat' h.room]

theorem abi_wf_moved {ws : List Nat} {n d m : Nat} {s σ : State} (h : abi.wf ws (n + d) s) (hm : Moved d m s σ) :
    abi.wf ws n σ := by
  rw [abi_wf_iff] at h ⊢
  rw [hm.toNat]
  omega_using [h]

theorem MoveAbi.plain (sig : Sig) {m : Nat} (hm : slotsOk sig m = true) : MoveAbi abi sig 0 m where
  scr := ScrubAbi.plain
  slots := hm
  args := rfl
  argArea := rfl
  aligns := rfl
  rd s := (List.take_length).symm
  len _ _ _ _ := Nat.zero_le _
  fits h := h
  wf h hm _ _ _ _ _ _ := abi_wf_moved h hm
  pub h h₁ h₂ _ _ _ _ := by
    show _ = _
    rw [h₁.sp, h₂.sp, show _ = _ from h]

/-- The `n + d` bytes below the stack pointer hold the `d` there, and the `n`
below the lower one. -/
theorem below_split {e : BitVec 32} {n d : Nat} (h : n + d ≤ e.toNat) :
    Region.Sub (belowA e d) (belowA e (n + d)) ∧ Region.Sub (belowA (e - BitVec.ofNat 32 d) n) (belowA e (n + d)) :=
  ⟨belowA_sub (Nat.le_add_left _ _) h, belowA_inner (Nat.le_of_eq rfl) h⟩

theorem reserved_mem {n : Nat} {s : State} {r : Region} (h : r ∈ abi.reserved n s) :
    0 < n ∧ (n ≤ s.sp.toNat → r = belowA s.sp n) := by
  cases n with
  | zero => simp only [abi, stackBelow, List.not_mem_nil] at h
  | succ n =>
    simp only [abi, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨Nat.succ_pos _, fun hn => by rw [h, belowA, addr_sub' hn]⟩

theorem below_reserved {n : Nat} {s : State} (h0 : 0 < n) (hn : n ≤ s.sp.toNat) :
    belowA s.sp n ∈ abi.reserved n s := by
  cases n with
  | zero => exact absurd h0 (Nat.lt_irrefl _)
  | succ n => simp only [abi, stackBelow, belowA, List.mem_cons, List.not_mem_nil, or_false]
              rw [addr_sub' hn]

/-- What is apart from the stack a contract reserves in `s` is apart from what it
reserves in `σ`, which lies within it. -/
theorem reserved_moved {n d m : Nat} {s σ : State} (hm : Moved d m s σ) (hn : n + d ≤ s.sp.toNat)
    {t : Region} (h : (belowA s.sp (n + d)).Disjoint t) : ∀ r ∈ abi.reserved n σ, r.Disjoint t := by
  intro r hr
  rw [(reserved_mem hr).2 (by rw [hm.toNat]; omega_using [hn]), hm.sp]
  exact Region.Disjoint.sub_left h (below_split hn).2

theorem consts_wf_moved {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {ws : List Nat} {n d m : Nat}
    {s σ : State} (h : (abi.withConsts (c :: cs)).wf ws (n + d) s) (hm : Moved d m s σ) (hd : 0 < d)
    (hdrop : σ.rd.drop (σ.rd.length - (c :: cs).length) = s.rd.drop (s.rd.length - (c :: cs).length))
    (hwr : σ.wr = s.wr) : (abi.withConsts (c :: cs)).wf ws n σ := by
  rw [withConsts_wf] at h ⊢
  obtain ⟨hw, hdr, hheld, hreg, hal⟩ := h
  have hroom := (abi_wf_iff.mp hw).1
  have hf : symAddr σ = symAddr s := symAddr_congr hm.syms
  have hr := constRegs_congr (K := c :: cs) hm.syms
  have hbelow := below_reserved (s := s) (n := n + d) (by omega_using [hd]) hroom
  refine ⟨abi_wf_moved hw hm, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact hdrop.trans hdr
  · rw [hf]
    intro t ht i hi
    rw [← hheld t ht i hi]
    refine EntryLocal.readW_ctx fun k hk => hm.mem _ fun hx => ?_
    refine (hreg _ (List.mem_map_of_mem ht)).2.2 _ hbelow _ ?_ ((below_split hroom).1 _ hx)
    simp only [Region.Contains]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega_using [hk, hi])
  · rw [hr]
    intro t ht
    obtain ⟨a, b, e⟩ := hreg t ht
    exact ⟨a, by rw [hwr]; exact b, fun r hr => (reserved_moved hm hroom (e _ hbelow).symm r hr).symm⟩
  · rw [hr]; exact hal

theorem MoveAbi.consts (sig : Sig) (cs : List (String × List (BitVec 64))) {m : Nat} (hm : slotsOk sig m = true) :
    MoveAbi (abi.withConsts cs) sig cs.length m := by
  cases cs with
  | nil => exact MoveAbi.plain sig hm
  | cons c cs =>
    refine ⟨ScrubAbi.consts _, hm, rfl, rfl, rfl, fun _ => rfl, fun ws n s h => ?_, fun h => h.1,
      fun h hm hd _ _ _ hdrop hwr => consts_wf_moved h hm hd hdrop hwr,
      fun h h₁ h₂ a₁ a₂ l₁ l₂ => ⟨(MoveAbi.plain sig hm).pub h.1 h₁ h₂ a₁ a₂ l₁ l₂, fun t ht => ?_⟩⟩
    · have h : (s.rd.drop (s.rd.length - (c :: cs).length)).length = (Abi.constRegions (symAddr s) (c :: cs)).length :=
        congrArg List.length h.2.1
      rw [List.length_drop, Abi.constRegions, List.length_map] at h
      omega_using [h]
    · have e := h.2 t ht
      dsimp only at e ⊢
      rw [h₁.syms, h₂.syms]; exact e

theorem MoveAbi.fns {A : Abi isa} {sig : Sig} {j m : Nat} (h : MoveAbi A sig j m) (fs : List String) :
    MoveAbi (A.withFns fs) sig j m := by
  cases fs with
  | nil => exact h
  | cons f fs =>
    have hs := h.scr
    refine ⟨⟨hs.ptrBits, hs.mem, hs.ret, hs.reserved, hs.wr, hs.wf, fun _ _ h => hs.pub _ _ h.1, hs.rdSub, hs.argsLen⟩,
      h.slots, h.args, h.argArea, h.aligns, h.rd, h.len, h.fits, h.wf, fun hp h₁ h₂ a₁ a₂ l₁ l₂ =>
        ⟨h.pub hp.1 h₁ h₂ a₁ a₂ l₁ l₂, fun g hg => ?_⟩⟩
    have e := hp.2 g hg
    dsimp only at e ⊢
    rw [h₁.syms, h₂.syms]; exact e

/-- Tables of functions are held where the memory agrees on the function's lists. -/
theorem tableHeld_moved {sig : Sig} {ts : List (String × List FnTable)} (ht : tablesFit sig.params ts = true)
    {s σ : State} (hy : σ.syms = s.syms) (ha : EntryLocal.AgreeLists 32 s.mem σ.mem sig.params (armArgs sig s)) :
    ∀ t ∈ ts, ∀ p, (Sig.wordIndex sig.params t.1).map (fun k => (armArgs sig s).getD k 0) = some p →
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
      ha _ (table_mem (pb := 32) (armArgs_length sig s) e hk) a hx
    rw [FnTable.words, List.length_append, List.length_map]; exact hT
  · cases h

theorem MoveAbi.tables {A : Abi isa} {sig : Sig} {j m : Nat} (h : MoveAbi A sig j m) (ts : List (String × List FnTable))
    (ht : tablesFit sig.params ts = true) : MoveAbi (A.withTables sig ts) sig j m := by
  cases ts with
  | nil => exact h
  | cons t ts =>
    have hpb := h.scr.ptrBits
    have hmem := h.scr.mem
    have hfn : ∀ {s σ : State} {f}, σ.syms = s.syms → isa.fnAddr σ f = isa.fnAddr s f := fun {s σ f} hy => by
      show (σ.syms f).setWidth 64 = (s.syms f).setWidth 64; rw [hy]
    have hargs : abi.args (widths sig) = some (armArgs sig) := args_arm sig
    refine ⟨h.scr.tables sig _, h.slots, h.args, h.argArea, h.aligns, h.rd, fun ws n s hw => h.len ws n s hw.1,
      fun hw => h.fits hw.1, ?_, ?_⟩
    · intro n d s σ hw hm hd ha hl hj hdrop hwr
      obtain ⟨hw, ht₁, ht₂⟩ := hw
      refine ⟨h.wf hw hm hd ha hl hj hdrop hwr, ?_, ?_⟩
      · simp only [h.args, hargs, hpb, hmem] at ht₁ ⊢
        rw [ha]
        intro u hu
        obtain ⟨p, hp, T, hT, hh⟩ := ht₁ u hu
        exact ⟨p, hp, T, hT, (tableHeld_moved ht hm.syms hl u hu p hp T hT).mp hh⟩
      · exact ht₂.imp fun {f g} hfg hne => by rw [hfn hm.syms, hfn hm.syms]; exact hfg hne
    · intro d s₁ s₂ σ₁ σ₂ hp h₁ h₂ a₁ a₂ l₁ l₂
      obtain ⟨hp, hf, hT⟩ := hp
      refine ⟨h.pub hp h₁ h₂ a₁ a₂ l₁ l₂, fun f hf' => by rw [hfn h₁.syms, hfn h₂.syms]; exact hf f hf', ?_⟩
      have hw : abi.args ((sig.words 32).map fun x => x.bits 32) = some (armArgs sig) := args_arm sig
      simp only [h.args, hpb, hmem, hw] at hT ⊢
      rw [a₁, a₂]
      intro u hu p₁ p₂ e₁ e₂ T hT'
      exact (tableHeld_moved ht h₁.syms l₁ u hu p₁ e₁ T hT').symm.trans
        ((hT u hu p₁ p₂ e₁ e₂ T hT').trans (tableHeld_moved ht h₂.syms l₂ u hu p₂ e₂ T hT'))

end VG.Arm.Rec
