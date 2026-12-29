module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Proof.Framework.X86.MoveArgs
public import VerifiedGarbage.Proof.Framework.X86.AllocFrame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.RegUpd

/-!
# The run of a function with a frame record (x86, 32-bit)

`framedThen m after c` (`Impl/Frame/X86.lean`) runs `c` from `frameEntered m s`: the
state `s` after the push of the frame record, `mov ebp, esp`, the allocation of
the second frame and the copies of the arguments. `frameEntered_moved`: that is `s`
with its arguments moved (`Moved`), so `c` runs from `movedSt`, the same state
with the permissions of `c`'s contract. `framed_run` turns such a run of `c`
into one of the framed code, and `FramedEnd` says what state it ends in.
-/

@[expose] public section

namespace VG.X86

open VG.Impl.Frame.X86
open VG.Impl.StackScratch.X86 (copyArg)

/-- How far below the caller's `esp` the function's runs. -/
abbrev argDrop (m : Nat) : Nat := argFrame m + 4

/-- What the frame of the copies satisfies. -/
theorem argFrame_ok (m : Nat) :
    4 + 4 * m ≤ argFrame m ∧ argFrame m % 4 = 0 ∧ argFrame m ≤ 4 * m + 19 ∧ argDrop m = argFrame m + 4 := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp only [argFrame] <;> omega

/-- `s` after `push ebp; mov ebp, esp`. -/
def recorded (s : State) : State := (pushed [.ebp] s).setReg .ebp ((pushed [.ebp] s).gpr .esp)

/-- `s` after the frame's record, its allocation and the copies of the arguments. -/
def frameEntered (m : Nat) (s : State) : State :=
  copiedState (argDrop m) (allocFrame (argFrame m) (recorded s)) m

/-- `frameEntered m s` with the permissions of the contract of the code in the frame. -/
def movedSt (m j : Nat) (wa : Bool) (s : State) : State :=
  (frameEntered m s).withRegions (movedRd j m wa (argDrop m) s) (movedWr m wa (argDrop m) s)

theorem copiedState_keep (bytes : Nat) (u : State) : ∀ m,
    (copiedState bytes u m).syms = u.syms ∧ (copiedState bytes u m).unknowns = u.unknowns ∧
      (copiedState bytes u m).cf = u.cf ∧ (copiedState bytes u m).zf = u.zf ∧ (copiedState bytes u m).sf = u.sf ∧
      (copiedState bytes u m).of = u.of ∧ (copiedState bytes u m).xmm = u.xmm ∧ (copiedState bytes u m).mm = u.mm ∧
      (copiedState bytes u m).mmx = u.mmx ∧ (copiedState bytes u m).mxcsr = u.mxcsr ∧
      (copiedState bytes u m).mcdt = u.mcdt
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | m + 1 => copiedState_keep bytes u m

theorem sub_drop (e : BitVec 32) (F : Nat) :
    e - BitVec.ofNat 32 (4 * 1) - BitVec.ofNat 32 F = e - BitVec.ofNat 32 (F + 4) := by
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]

theorem recorded_esp (s : State) : (recorded s).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (4 * 1) := by
  rw [recorded, RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact pushed_esp [.ebp] s

theorem entry_esp (m : Nat) (s : State) :
    (allocFrame (argFrame m) (recorded s)).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (argDrop m) := by
  rw [allocFrame_esp, recorded_esp, sub_drop]

theorem frameEntered_esp (m : Nat) (s : State) : (frameEntered m s).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (argDrop m) := by
  rw [frameEntered, copiedState_esp, entry_esp]

theorem frameEntered_ebp (m : Nat) (s : State) : (frameEntered m s).gpr .ebp = s.gpr .esp - BitVec.ofNat 32 (4 * 1) := by
  rw [frameEntered, copiedState_gpr _ _ (by decide), allocFrame_gpr _ _ (by decide), recorded, RegUpd.gpr_setReg_self,
    pushed_esp]; rfl

theorem frameEntered_gpr (m : Nat) (s : State) {r : Reg} (h0 : r ≠ .eax) (h1 : r ≠ .esp) (h2 : r ≠ .ebp) :
    (frameEntered m s).gpr r = s.gpr r := by
  rw [frameEntered, copiedState_gpr _ _ h0, allocFrame_gpr _ _ h1, recorded, RegUpd.gpr_setReg_of_ne _ _ h2,
    pushed_gpr _ _ h1]

theorem frameEntered_rd (m : Nat) (s : State) : (frameEntered m s).rd = s.rd := copiedState_rd _ _ _

/-- The writable regions in the frame. -/
theorem frameEntered_wr (m : Nat) (s : State) : (frameEntered m s).wr =
    ⟨(s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64, argFrame m⟩ :: below (s.gpr .esp) (4 * 1) :: s.wr := by
  rw [frameEntered, copiedState_wr, allocFrame_wr, recorded_esp, sub_drop]; rfl

/-- The source of slot `j`'s copy is the caller's argument. -/
theorem copy_src (e : BitVec 32) (F j : Nat) :
    addr (e - BitVec.ofNat 32 (F + 4)) (F + 4 + 4 + 4 * j) = (e + BitVec.ofNat 32 (4 + 4 * j)).setWidth 64 := by
  rw [addr, show F + 4 + 4 + 4 * j = F + 4 + (4 + 4 * j) by omega_using [], BitVec.ofNat_add (F + 4), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

theorem frameEntered_moved {m : Nat} {s : State} (hd : argDrop m ≤ (s.gpr .esp).toNat)
    (hf : (s.gpr .esp).toNat + 4 + 4 * m ≤ 2 ^ 32) : Moved (argDrop m) m s (frameEntered m s) := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  have he := entry_esp m s
  have hl := (s.gpr .esp).isLt
  have hn := sub_toNat hd
  obtain ⟨f, hv⟩ := copiedState_mem (bytes := argDrop m) (u := allocFrame (argFrame m) (recorded s)) m
    (by rw [he, hn]; omega_using [hd, hf, h4]) (by omega_using [h1, h4])
  have hp : Frame [below (s.gpr .esp) (4 * 1)] s.mem (recorded s).mem :=
    pushed_frame (rs := [.ebp]) (by decide) (by show 4 * 1 ≤ _; omega_using [hd, h4])
  refine ⟨frameEntered_esp m s, hd, fun i hi => ?_, fun x hx => ?_, (copiedState_keep _ _ _).1⟩
  · have := hv i hi
    rw [he, copy_src] at this
    show (frameEntered m s).mem.readW (((frameEntered m s).gpr .esp + BitVec.ofNat 32 (4 + 4 * i)).setWidth 64) 32 = _
    rw [frameEntered_esp]
    refine this.trans ?_
    show (recorded s).mem.readW (addr (s.gpr .esp) (4 + 4 * i)) 32 = s.mem.readW (addr (s.gpr .esp) (4 + 4 * i)) 32
    rw [addr_eq (by omega_using [hf, hi])]
    refine hp.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton.mp hr, below, Taint.sub_setWidth (by omega_using [hd, h4])]
    exact Offset.disjoint_below _ (by omega_using [hf, hi])
  · refine (f x fun r hr hc => hx ?_).trans (hp x fun r hr hc => hx ?_)
    · rw [List.mem_singleton.mp hr, he] at hc
      by_cases h0 : m = 0
      · subst h0; exact absurd hc (by simp only [Region.Contains]; omega_using [])
      · refine argsAt_sub_below hd (by omega_using [h1, h4]) (Nat.pos_of_ne_zero h0) x ?_
        have e4 : (s.gpr .esp - BitVec.ofNat 32 (argDrop m) + 4).setWidth 64 =
            (s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64 + 4 :=
          addr_eq (k := 4) (by rw [hn]; omega_using [hd, hf, h1, hl, h4])
        rw [argsAt, e4]; exact hc
    · rw [List.mem_singleton.mp hr] at hc
      exact below_sub (by omega_using [h4]) hd x hc

/-! ## Overwriting the copies -/

/-- The memory once the `m` slots from `p + 4` hold `v`. -/
def owMem (p v : BitVec 32) : Nat → Mem → Mem
  | 0, M => M
  | m + 1, M => (owMem p v m M).writeW (addr p (4 + 4 * m)) v

/-- The addresses overwriting the `m` slots accesses. -/
def owTrace (p : BitVec 32) (m : Nat) : List Leak := (List.range m).map fun j => .addr (addr p (4 + 4 * j))

theorem overwrite_run (w : State) : ∀ m, (∀ j < m, InRegions w.wr (addr (w.gpr .esp) (4 + 4 * j)) 4) →
    execBlock isa (overwriteArgs m) w =
      some ({ w with mem := owMem (w.gpr .esp) (w.gpr .ecx) m w.mem }, owTrace (w.gpr .esp) m)
  | 0, _ => rfl
  | m + 1, h => by
    have ih := overwrite_run w m fun j hj => h j (by omega_using [hj])
    rw [overwriteArgs] at ih ⊢
    rw [List.range_succ, List.map_append, execBlock_append, ih]
    simp only [Option.bind_some, List.map_cons, List.map_nil, execBlock, isa, exec, State.store32, ea_mk,
      h m (Nat.lt_succ_self m), ite_true, Option.map_some, addrs, owMem, owTrace, List.range_succ, List.map_append]
    rfl

theorem writeW_congr {m₁ m₂ : Mem} {a x : Addr} {v : BitVec 32} (h : (x - a).toNat < 4 ∨ m₁ x = m₂ x) :
    m₁.writeW a v x = m₂.writeW a v x := by
  simp only [Mem.writeW, Mem.write]
  split
  · rfl
  · next hc => exact h.resolve_left hc

/-- Two memories that agree on `x`, or if `x` is overwritten, agree on `x` after. -/
theorem owMem_congr {p v : BitVec 32} {m₁ m₂ : Mem} {x : Addr} : ∀ m, p.toNat + 4 + 4 * m ≤ 2 ^ 32 →
    ((p.toNat + 4 ≤ x.toNat ∧ x.toNat < p.toNat + 4 + 4 * m) ∨ m₁ x = m₂ x) → owMem p v m m₁ x = owMem p v m m₂ x
  | 0, _, h => h.resolve_left fun h => by omega_using [h]
  | m + 1, hp, h => by
    refine writeW_congr ?_
    by_cases hx : p.toNat + 4 + 4 * m ≤ x.toNat ∧ x.toNat < p.toNat + 4 + 4 * (m + 1)
    · left
      have hl := p.isLt
      have ha : (addr p (4 + 4 * m)).toNat = p.toNat + (4 + 4 * m) := by
        rw [addr_eq (by omega_using [hp]), BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := p.toNat) (by omega_using [hl]), Nat.mod_eq_of_lt (a := 4 + 4 * m) (by omega_using [hp]),
          Nat.mod_eq_of_lt (by omega_using [hp])]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ha]; omega_using [hx])), ha]
      omega_using [hx]
    · exact .inr (owMem_congr m (by omega_using [hp]) (h.imp_left fun h => ⟨h.1, by omega_using [h, hx]⟩))

theorem owMem_frame {p v : BitVec 32} {M : Mem} {R : Region} : ∀ m,
    (∀ j < m, R.Contains (addr p (4 + 4 * j)) 4) → Frame [R] M (owMem p v m M)
  | 0, _ => Frame.refl _ _
  | m + 1, h => (owMem_frame m fun j hj => h j (by omega_using [hj])).writeW (List.mem_singleton_self _) _
      (h m (Nat.lt_succ_self m))

/-! ## The run -/

/-- What follows the code in the frame. -/
abbrev afterOf (wa : Bool) (m : Nat) : List Instr := if wa then overwriteArgs m else []

/-- The memory that `afterOf` leaves. -/
def afterMem (wa : Bool) (m : Nat) (p v : BitVec 32) (M : Mem) : Mem := if wa then owMem p v m M else M

/-- What the framed code leaks when the code in the frame leaks `t`. -/
def framedTrace (wa : Bool) (m : Nat) (e : BitVec 32) (t : List Leak) : List Leak :=
  .addr ((e - BitVec.ofNat 32 (4 * 1)).setWidth 64) ::
    (copyTrace (argDrop m) (e - BitVec.ofNat 32 (argDrop m)) m ++
      (t ++ (if wa then owTrace (e - BitVec.ofNat 32 (argDrop m)) m else [])) ++
      [.addr ((e - BitVec.ofNat 32 (4 * 1)).setWidth 64)])

/-- The state `u` the framed code ends in, from `s`, when the code in the frame ends in `σ'`. -/
structure FramedEnd (wa : Bool) (m : Nat) (s σ' u : State) : Prop where
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  esp : u.gpr .esp = s.gpr .esp
  ebp : u.gpr .ebp = s.gpr .ebp
  gpr : ∀ r, r ≠ .esp → r ≠ .ebp → u.gpr r = σ'.gpr r
  cf : u.cf = σ'.cf
  zf : u.zf = σ'.zf
  sf : u.sf = σ'.sf
  of : u.of = σ'.of
  xmm : u.xmm = σ'.xmm
  mm : u.mm = σ'.mm
  mmx : u.mmx = σ'.mmx
  mxcsr : u.mxcsr = σ'.mxcsr
  mcdt : u.mcdt = σ'.mcdt
  mem : u.mem = lose (lose (afterMem wa m (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) (σ'.gpr .ecx) σ'.mem)
    ((s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64) (argFrame m) σ'.unknowns)
    ((s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64) 4 (fun n => σ'.unknowns (n + argFrame m / 2))

theorem mem_moveArea {j : Nat} {a r : Region} {l : List Region} (h : r ∈ moveArea j a l) : r ∈ l ∨ r = a := by
  rcases List.mem_append.mp h with h | h
  · exact .inl (List.mem_of_mem_take ((List.dropLast_sublist _).subset h))
  · rcases List.mem_cons.mp h with h | h
    · exact .inr h
    · exact .inl (List.mem_of_mem_drop h)

theorem mem_movedRd {j m d : Nat} {wa : Bool} {s : State} {r : Region} (h : r ∈ movedRd j m wa d s) :
    r ∈ s.rd ∨ (m ≠ 0 ∧ wa = false ∧ r = argsAt (s.gpr .esp - BitVec.ofNat 32 d) m) := by
  unfold movedRd at h
  split at h
  · exact .inl h
  · next hc => exact (mem_moveArea h).imp_right fun h => ⟨fun e => hc (.inl e), by simpa using fun e => hc (.inr e), h⟩

theorem mem_movedWr {m d : Nat} {wa : Bool} {s : State} {r : Region} (h : r ∈ movedWr m wa d s) :
    r ∈ s.wr ∨ (m ≠ 0 ∧ wa = true ∧ r = argsAt (s.gpr .esp - BitVec.ofNat 32 d) m) := by
  unfold movedWr at h
  split at h
  · exact .inl h
  · next hc => exact (mem_moveArea h).imp_right fun h => ⟨fun e => hc (.inl e), by simpa using fun e => hc (.inr e), h⟩

/-- Slot `i` of the copies is in the frame. -/
theorem slot_frame {m i : Nat} {e : BitVec 32} (hd : argDrop m ≤ e.toNat) (hi : i < m) :
    (⟨(e - BitVec.ofNat 32 (argDrop m)).setWidth 64, argFrame m⟩ : Region).Contains
      (addr (e - BitVec.ofNat 32 (argDrop m)) (4 + 4 * i)) 4 := by
  obtain ⟨h1, -, -, h4⟩ := argFrame_ok m
  have hl := e.isLt
  have hn := sub_toNat hd
  rw [addr_eq (by rw [hn]; omega_using [hd, h1, hi, hl, h4])]
  exact Offset.contains_base _ (by omega_using [h1, hi, h4]) (by omega_using [hl, hd, h1, hi, h4])

theorem argsAt_covers {m : Nat} {e : BitVec 32} (hd : argDrop m ≤ e.toNat) :
    Covers [argsAt (e - BitVec.ofNat 32 (argDrop m)) m]
      [⟨(e - BitVec.ofNat 32 (argDrop m)).setWidth 64, argFrame m⟩] := by
  obtain ⟨h1, -, -, h4⟩ := argFrame_ok m
  have hl := e.isLt
  have hn := sub_toNat hd
  refine Covers.of_sub fun r hr => ⟨_, List.mem_singleton_self _, 4, ?_, ?_⟩
  · rw [List.mem_singleton.mp hr]; exact addr_eq (k := 4) (by rw [hn]; omega_using [hd, hl, h1, h4])
  · rw [List.mem_singleton.mp hr]; show 4 + 4 * m ≤ _; exact h1

/-- The state after `free F` from `w`. -/
def unframed (F : Nat) (w : State) : State :=
  { w.setReg .esp (w.gpr .esp + BitVec.ofNat 32 F) with
    wr := w.wr.tail
    mem := lose w.mem ((w.gpr .esp).setWidth 64) F w.unknowns
    unknowns := fun n => w.unknowns (n + F / 2) }

theorem pop_free {F : Nat} {s₁ s₂ : State} (h0 : 0 < F) (hM : F ≤ frameMax) (h4 : F % 4 = 0)
    (hp : s₂.gpr .esp = s₁.gpr .esp) (hw : s₂.wr = s₁.wr) (hh : s₁.wr.head? = some ⟨(s₁.gpr .esp).setWidth 64, F⟩) :
    isa.pop (.free F) s₁ s₂ = some (unframed F s₂) := by
  simp only [isa, pop]
  exact ite_eq_left ⟨h0, hM, h4, hp, hw, hh⟩

/-- The state after `pop ebp` from `w`. -/
def unrecorded (w : State) : State :=
  { popReg w .ebp 1 with
    wr := w.wr.tail
    mem := lose w.mem ((w.gpr .esp).setWidth 64) (4 * 1) w.unknowns
    unknowns := fun n => w.unknowns (n + 2 * 1) }

theorem unrecorded_gpr (w : State) (r : Reg) : (unrecorded w).gpr r =
    ((w.setReg .ebp (w.mem.readW ((w.gpr .esp).setWidth 64) 32)).setReg .esp (w.gpr .esp + 4)).gpr r := rfl

theorem pop_ebp {s₁ s₂ : State} (hp : s₂.gpr .esp = s₁.gpr .esp) (hw : s₂.wr = s₁.wr)
    (hh : s₁.wr.head? = some ⟨(s₁.gpr .esp).setWidth 64, 4 * 1⟩) :
    isa.pop (.pop .ebp 1) s₁ s₂ = some (unrecorded s₂) := by
  simp only [isa, pop]
  exact ite_eq_left ⟨by decide, by decide, hp, hw, hh⟩

theorem framed_run {wa : Bool} {m j : Nat} {c : Prog isa} {s σ' : State} {t : List Leak}
    (hM : argFrame m ≤ frameMax) (hns : NoSp c) (hd : argDrop m ≤ (s.gpr .esp).toNat)
    (hf : (s.gpr .esp).toNat + 4 + 4 * m ≤ 2 ^ 32) (hargs : m ≠ 0 → argsAt (s.gpr .esp) m ∈ s.rd ++ s.wr)
    (hrec : σ'.mem.readW ((s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64) 32 = s.gpr .ebp)
    (he : Exec isa c (movedSt m j wa s) t σ') :
    ∃ u, Exec isa (framedThen m (afterOf wa m) c) s (framedTrace wa m (s.gpr .esp) t) u ∧
      FramedEnd wa m s σ' u := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  have hl := (s.gpr .esp).isLt
  have hesp := entry_esp m s
  have hn := sub_toNat hd
  -- The copies.
  have hcopy := copies_run (bytes := argDrop m) (u := allocFrame (argFrame m) (recorded s)) m
    (fun i hi => by
      rw [hesp, copy_src]
      refine ⟨argsAt (s.gpr .esp) m, ?_, ?_⟩
      · rcases List.mem_append.mp (hargs (by omega_using [hi])) with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      · have e1 : (s.gpr .esp + 4).setWidth 64 = (s.gpr .esp).setWidth 64 + BitVec.ofNat 64 4 :=
          addr_eq (k := 4) (by omega_using [hf, hi])
        have e2 : (s.gpr .esp + BitVec.ofNat 32 (4 + 4 * i)).setWidth 64 =
          (s.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 + 4 * i) := addr_eq (by omega_using [hf, hi])
        rw [argsAt, e1, e2]
        exact Offset.contains _ (by omega_using []) (by omega_using [hi]) (by omega_using [hf]))
    (fun i hi => ⟨_, List.mem_cons_self .., by
      have := slot_frame hd hi
      rw [hesp, recorded_esp, sub_drop]; exact this⟩)
  -- The run of `c`, with the permissions it has in the frame.
  have hcovW : Covers (movedSt m j wa s).wr (frameEntered m s).wr := by
    refine Covers.of_forall fun r hr => ?_
    rw [frameEntered_wr]
    rcases mem_movedWr hr with h | ⟨-, -, rfl⟩
    · exact Covers.of_mem fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact (argsAt_covers hd).trans (Covers.of_mem fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_cons_self ..)
  have hcovR : Covers (movedSt m j wa s).rd ((frameEntered m s).rd ++ (frameEntered m s).wr) := by
    refine Covers.of_forall fun r hr => ?_
    rw [frameEntered_wr, frameEntered_rd]
    rcases mem_movedRd hr with h | ⟨-, -, rfl⟩
    · exact Covers.of_mem fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_append_left _ h
    · exact (argsAt_covers hd).trans (Covers.of_mem fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hw := Exec.widen he (Covers.append_left hcovR (Covers.right hcovW)) hcovW
  rw [show (movedSt m j wa s).withRegions (frameEntered m s).rd (frameEntered m s).wr = frameEntered m s from rfl] at hw
  have hσ : σ'.gpr .esp = s.gpr .esp - BitVec.ofNat 32 (argDrop m) := (Exec.gpr hns he).trans (frameEntered_esp m s)
  -- What follows it.
  have hafter : execBlock isa (afterOf wa m) (σ'.withRegions (frameEntered m s).rd (frameEntered m s).wr) =
      some ({ σ'.withRegions (frameEntered m s).rd (frameEntered m s).wr with
        mem := afterMem wa m (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) (σ'.gpr .ecx) σ'.mem },
        if wa then owTrace (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) m else []) := by
    cases wa with
    | false => rfl
    | true =>
      have := overwrite_run (σ'.withRegions (frameEntered m s).rd (frameEntered m s).wr) m fun i hi => by
        rw [State.withRegions_wr, frameEntered_wr, State.withRegions_gpr, hσ]
        exact ⟨_, List.mem_cons_self .., slot_frame hd hi⟩
      rw [State.withRegions_gpr, hσ] at this
      exact this
  -- The frames.
  have hpush₁ : isa.push (.push [.ebp]) s = some (pushed [.ebp] s) :=
    push_pushed (by decide) (by decide) (by show 4 * 1 ≤ _; omega_using [hd, h4])
  have hr4 : (recorded s).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (4 * 1) := recorded_esp s
  have hr4n : (s.gpr .esp - BitVec.ofNat 32 (4 * 1)).toNat = (s.gpr .esp).toNat - 4 * 1 :=
    sub_toNat (by omega_using [hd, h4])
  have hpush₂ : isa.push (.alloc (argFrame m)) (recorded s) = some (allocFrame (argFrame m) (recorded s)) := by
    simp only [isa, push, show 0 < argFrame m by omega_using [h1, h4], hM, h2,
      show argFrame m ≤ ((recorded s).gpr .esp).toNat by rw [hr4, hr4n]; omega_using [hd, h4], and_self, ite_true]
    rfl
  have hesp' : s.gpr .esp - BitVec.ofNat 32 (argDrop m) + BitVec.ofNat 32 (argFrame m) =
      s.gpr .esp - BitVec.ofNat 32 (4 * 1) := by
    rw [← sub_drop, BitVec.sub_add_cancel]
  have hlose : (lose (afterMem wa m (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) (σ'.gpr .ecx) σ'.mem)
      ((s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64) (argFrame m) σ'.unknowns).readW
      ((s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64) 32 = s.gpr .ebp := by
    rw [← hrec]
    have hb : (s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64 =
        (s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64 + BitVec.ofNat 64 (argFrame m) := by
      rw [← hesp']; exact addr_eq (by rw [hn]; omega_using [hd, hl, h4])
    have hdis : (⟨(s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64, 4⟩ : Region).Disjoint
        ⟨(s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64, argFrame m⟩ := by
      rw [hb]; exact Offset.disjoint_base _ (Nat.le_refl _) (by omega_using [hl, hd, h4])
    have f : Frame [⟨(s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64, argFrame m⟩] σ'.mem
        (lose (afterMem wa m (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) (σ'.gpr .ecx) σ'.mem)
          ((s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64) (argFrame m) σ'.unknowns) := by
      refine Frame.trans ?_ (lose_frame _ _ _ _)
      cases wa with
      | false => exact Frame.refl _ _
      | true => exact owMem_frame m fun i hi => slot_frame hd hi
    exact f.readW (Region.contains_self _ _) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hdis) (by decide)
  have hpop₂ := pop_free (F := argFrame m) (s₁ := allocFrame (argFrame m) (recorded s))
    (s₂ := { σ'.withRegions (frameEntered m s).rd (frameEntered m s).wr with
        mem := afterMem wa m (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) (σ'.gpr .ecx) σ'.mem })
    (by omega_using [h1, h4]) hM h2 (hσ.trans hesp.symm) (copiedState_wr _ _ _) (by rw [hesp, allocFrame_wr, recorded_esp, sub_drop]; rfl)
  generalize hW : ({ σ'.withRegions (frameEntered m s).rd (frameEntered m s).wr with
        mem := afterMem wa m (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) (σ'.gpr .ecx) σ'.mem } : State) = w at hafter hpop₂
  have wesp : w.gpr .esp = s.gpr .esp - BitVec.ofNat 32 (argDrop m) := by rw [← hW]; exact hσ
  have uesp : (unframed (argFrame m) w).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (4 * 1) := by
    show (w.setReg .esp (w.gpr .esp + BitVec.ofNat 32 (argFrame m))).gpr .esp = _
    rw [RegUpd.gpr_setReg_self, wesp, hesp']
  have uwr : (unframed (argFrame m) w).wr = below (s.gpr .esp) (4 * 1) :: s.wr := by
    show w.wr.tail = _
    rw [← hW]; show (frameEntered m s).wr.tail = _; rw [frameEntered_wr]; rfl
  have umem : (unframed (argFrame m) w).mem = lose (afterMem wa m (s.gpr .esp - BitVec.ofNat 32 (argDrop m)) (σ'.gpr .ecx) σ'.mem)
      ((s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64) (argFrame m) σ'.unknowns := by
    show lose w.mem ((w.gpr .esp).setWidth 64) (argFrame m) w.unknowns = _
    rw [wesp, ← hW]; rfl
  have ugpr : ∀ r, r ≠ .esp → (unframed (argFrame m) w).gpr r = σ'.gpr r := fun r hr => by
    show (w.setReg .esp _).gpr r = _
    rw [RegUpd.gpr_setReg_of_ne _ _ hr, ← hW]; rfl
  have hpop₁ := pop_ebp (s₁ := pushed [.ebp] s) (s₂ := unframed (argFrame m) w)
    (uesp.trans (pushed_esp [.ebp] s).symm) (uwr.trans (pushed_wr [.ebp] s).symm)
    (by rw [pushed_wr, pushed_esp]; rfl)
  have hex := Exec.frame hpush₁ (Exec.seq (Exec.block (is := [Instr.mov .ebp (.reg .esp)]) (s' := recorded s) (t := []) rfl)
    (Exec.frame hpush₂ (Exec.seq (Exec.block hcopy) (Exec.seq hw (Exec.block hafter))) hpop₂)) hpop₁
  refine ⟨unrecorded (unframed (argFrame m) w), ?_, ?_⟩
  · refine cast (congrArg (fun T => Exec isa _ s T _) ?_) hex
    have a₁ : isa.addrs (.push [.ebp]) s = [(s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64] := rfl
    have a₂ : isa.addrs (.pop .ebp 1) (unframed (argFrame m) w) = [(s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64] := by
      rw [← uesp]; exact congrArg (fun x => [BitVec.setWidth 64 x]) (BitVec.add_zero _)
    have a₃ : isa.addrs (.alloc (argFrame m)) (recorded s) = [] := rfl
    have a₄ : isa.addrs (.free (argFrame m)) w = [] := rfl
    rw [a₁, a₂, a₃, a₄, hesp]
    simp only [framedTrace, List.map_nil, List.nil_append, List.append_nil, List.map_cons, List.cons_append]
  · refine ⟨?_, ?_, ?_, ?_, fun r h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show w.rd = _; rw [← hW]; exact frameEntered_rd m s
    · show (unframed (argFrame m) w).wr.tail = _; rw [uwr]; rfl
    · rw [unrecorded_gpr, RegUpd.gpr_setReg_self, uesp]; exact BitVec.sub_add_cancel _ _
    · rw [unrecorded_gpr, RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_setReg_self, uesp, umem]; exact hlose
    · rw [unrecorded_gpr, RegUpd.gpr_setReg_of_ne _ _ h1, RegUpd.gpr_setReg_of_ne _ _ h2]; exact ugpr r h1
    all_goals first
      | (show _ = _; rw [← hW]; rfl)
      | skip
    show lose (unframed (argFrame m) w).mem _ 4 (unframed (argFrame m) w).unknowns = _
    rw [umem, uesp, ← hW]; rfl

end VG.X86
