module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.ResidueTaintSound
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
public import VerifiedGarbage.Proof.Framework.X86_64.KeepReg
import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem

/-!
# x86-64 taint tracking with pointers kept in memory

`taintP` is `taint` (`Proof/Framework/X86_64/Taint.lean`) that also knows
which 8 bytes of the writable regions hold the address of a byte of one
(`ptrs`): a 64-bit store of a register that holds one, at a known address,
adds such an entry; a store that may overlap an entry forgets it; and a
64-bit load of one gives the register its base back (`bases`). So a
function that keeps a pointer in its scratch space while it uses the
pointer's register for data, and stores secrets through it once it has
loaded it back, forgets only the slots those stores overlap, where `taint`
forgets them all.

It also knows which SSE registers hold such an address in their low
quadword (`xb`: written by `movq xmm, r64` from a register that holds one,
given back by `movq r64, xmm`), and how much stack around `rsp` lies outside
the writable regions (`below` bytes under it and `above` from it): a call,
whose return address then lands outside them, keeps every slot and pointer,
where `taint` forgets them all. A function's contract gives the stack it
starts with (`Abi.reserved`: its return address and the stack it may use).

It is for the checks of code that calls such a function: those of code
that keeps its pointers in registers are `taint`'s, which does less at every
instruction.
-/

@[expose] public section

namespace VG.X86_64

namespace Taint

/-- `taint`'s state, and `(i, o, j, k)` in `ptrs`: the 8 bytes at offset `o`
of writable region `i` are the address of byte `k` of writable region `j`;
the `below + above` bytes from `rsp - below` lie outside the first `lens`
bytes of every writable region; `(x, j, k)` in `xb`: the low quadword of `x`
is the address of byte `k` of writable region `j`; `(r, c)` in `cs` and
`(x, c)` in `xc`: the register `r`, or the low quadword of `x`, holds `c`. -/
structure TP where
  t : T
  ptrs : List (Nat × Nat × Nat × Nat) := []
  below : Nat := 0
  above : Nat := 0
  xb : List (XReg × Nat × Nat) := []
  cs : List (Reg × Nat) := []
  xc : List (XReg × Nat) := []
  deriving DecidableEq, Lean.ToExpr

/-- What `ptrs` says about a state. -/
def PtrsOk (τ : TP) (s : State) : Prop :=
  ∀ e ∈ τ.ptrs, e.2.1 + 8 ≤ τ.t.lens.getD e.1 0 ∧
    s.mem.readW (byteAddr s e.1 e.2.1) 64 = byteAddr s e.2.2.1 e.2.2.2

/-- What `below` and `above` say about a state: every byte of the first
`lens` of each writable region is at least `below + above` bytes above
`rsp - below`. -/
def StackOk (τ : TP) (s : State) : Prop :=
  ∀ i k, k < τ.t.lens.getD i 0 →
    τ.below + τ.above ≤ (byteAddr s i k - (s.gpr .rsp - BitVec.ofNat 64 τ.below)).toNat

/-- What `xb`, `cs` and `xc` say about a state. -/
def RegsOk (τ : TP) (s : State) : Prop :=
  (∀ e ∈ τ.xb, (s.xmm e.1).extractLsb' 0 64 = byteAddr s e.2.1 e.2.2) ∧
  (∀ e ∈ τ.cs, s.gpr e.1 = BitVec.ofNat 64 e.2) ∧
  (∀ e ∈ τ.xc, (s.xmm e.1).extractLsb' 0 64 = BitVec.ofNat 64 e.2)

/-- What `τ` says about each state on its own, beyond `taint`'s. -/
def Side (τ : TP) (s : State) : Prop := PtrsOk τ s ∧ StackOk τ s ∧ RegsOk τ s

def AgreeP (τ : TP) (s₁ s₂ : State) : Prop := Agree τ.t s₁ s₂ ∧ Side τ s₁ ∧ Side τ s₂

/-- The base of the register `r`, if known. -/
def baseOf (τ : T) (r : Reg) : Option (Reg × Nat × Nat) := KList.find? (fun p => regEq p.1 r) τ.bases

/-- The pointers a store of `w` bytes at offset `d` of region `i` does not overlap. -/
def keepPtrs (ps : List (Nat × Nat × Nat × Nat)) (i d w : Nat) : List (Nat × Nat × Nat × Nat) :=
  match ps with
  | [] => []
  | ps => VG.Taint.filterKeep (fun e => !Nat.beq e.1 i || Nat.ble (e.2.1 + 8) d || Nat.ble (d + w) e.2.1) ps

/-- The pointers in memory after `i`. -/
def ptrsAfter (τ : TP) (i : Instr) : List (Nat × Nat × Nat × Nat) :=
  match RTaint.storeW i with
  | some (m, w) =>
    match addrOfK τ.t m with
    | some (ri, d) =>
      bif Nat.ble (d + w) (τ.t.lens.getD ri 0) then
        match i with
        | .store _ r =>
          match baseOf τ.t r with
          | some (_, j, k) => forceNat d fun d => forceNat k fun k => (ri, d, j, k) :: keepPtrs τ.ptrs ri d w
          | none => keepPtrs τ.ptrs ri d w
        | _ => keepPtrs τ.ptrs ri d w
      else []
    | none => []
  | none => bif RTaint.writesMem i then [] else τ.ptrs

/-- The pointer a 64-bit load at `m` gives, if it reads one. -/
def loadPtr (τ : TP) (m : MemOp) : Option (Nat × Nat × Nat × Nat) :=
  match τ.ptrs with
  | [] => none
  | ps =>
    match addrOfK τ.t m with
    | some (i, d) => KList.find? (fun e => Nat.beq e.1 i && Nat.beq e.2.1 d) ps
    | none => none

/-- `t`, with the address of byte `k` of region `j` in `r`. -/
def withBase (t : T) (r : Reg) (j k : Nat) : T :=
  match t with
  | ⟨rg, f, l, b, sl, lo, x, kr⟩ => ⟨rg, f, l, (r, j, k) :: b, sl, lo, x, kr⟩

/-- `a == b`, of SSE registers, by their indices. -/
def xregEq (a b : XReg) : Bool := Nat.beq a.ctorIdx b.ctorIdx

theorem xregEq_eq (a b : XReg) : xregEq a b = (a == b) := by
  cases a <;> cases b <;> rfl

/-- The address `x` holds, if known. -/
def xbFind (τ : TP) (x : XReg) : Option (XReg × Nat × Nat) := KList.find? (fun e => xregEq e.1 x) τ.xb

/-- The SSE registers known to hold addresses after `i`. -/
def xbAfter (τ : TP) (i : Instr) : List (XReg × Nat × Nat) :=
  match i with
  | .xop (.movq x r) =>
    match baseOf τ.t r with
    | some (_, j, k) => (x, j, k) :: KList.filter (fun e => !xregEq e.1 x) τ.xb
    | none => KList.filter (fun e => !xregEq e.1 x) τ.xb
  | i => bif KeepReg.writesVec i then [] else τ.xb

/-- The constant `r` holds, if known. -/
def csFind (τ : TP) (r : Reg) : Option (Reg × Nat) := KList.find? (fun e => regEq e.1 r) τ.cs

/-- The constant the low quadword of `x` holds, if known. -/
def xcFind (τ : TP) (x : XReg) : Option (XReg × Nat) := KList.find? (fun e => xregEq e.1 x) τ.xc

/-- The constants of the registers but `d`. -/
def csDrop (cs : List (Reg × Nat)) (d : Reg) : List (Reg × Nat) := KList.filter (fun e => !regEq e.1 d) cs

/-- The registers known to hold constants after `i`. -/
def csAfter (τ : TP) (i : Instr) : List (Reg × Nat) :=
  match i with
  | .mov32 d (.imm v) => (d, v.toNat) :: csDrop τ.cs d
  | .movImm64 d v => (d, v.toNat) :: csDrop τ.cs d
  | .mov d (.imm v) => bif v.msb then csDrop τ.cs d else (d, v.toNat) :: csDrop τ.cs d
  | .mov d (.reg r) =>
    match csFind τ r with
    | some (_, c) => (d, c) :: csDrop τ.cs d
    | none => csDrop τ.cs d
  | .mov32 d (.reg r) =>
    match csFind τ r with
    | some (_, c) => bif Nat.blt c 4294967296 then (d, c) :: csDrop τ.cs d else csDrop τ.cs d
    | none => csDrop τ.cs d
  | .movqR d x =>
    match xcFind τ x with
    | some (_, c) => (d, c) :: csDrop τ.cs d
    | none => csDrop τ.cs d
  | i => KList.filter (fun e => !clobbers i e.1) τ.cs

/-- The SSE registers known to hold constants after `i`. -/
def xcAfter (τ : TP) (i : Instr) : List (XReg × Nat) :=
  match i with
  | .xop (.movq x r) =>
    match csFind τ r with
    | some (_, c) => (x, c) :: KList.filter (fun e => !xregEq e.1 x) τ.xc
    | none => KList.filter (fun e => !xregEq e.1 x) τ.xc
  | i => bif KeepReg.writesVec i then [] else τ.xc

/-- The address the destination of `i` holds after it, where the pointers
in memory or in SSE registers, or a constant added to an address, say. -/
def baseAfter (τ : TP) (i : Instr) : Option (Reg × Nat × Nat) :=
  match i with
  | .mov d (.mem m) => (loadPtr τ m).map fun q => (d, q.2.2.1, q.2.2.2)
  | .movqR d x => (xbFind τ x).map fun q => (d, q.2.1, q.2.2)
  | .alu .add d (.reg r) =>
    match csFind τ d, baseOf τ.t r with
    | some (_, c), some (_, j, k) => some (d, j, k + c)
    | _, _ =>
      match baseOf τ.t d, csFind τ r with
      | some (_, j, k), some (_, c) => some (d, j, k + c)
      | _, _ => none
  | .alu .sub d (.reg r) =>
    match baseOf τ.t d, csFind τ r with
    | some (_, j, k), some (_, c) => bif Nat.ble c k then some (d, j, k - c) else none
    | _, _ => none
  | _ => none

/-- `taint`'s step, with the pointers, the stack that `rsp` keeps (all of
it if the instruction does not write `rsp`), the SSE registers and the
constants. -/
def stepP (τ : TP) (i : Instr) : Option TP :=
  match stepKeep τ.t i with
  | none => none
  | some t' =>
    let t'' := match baseAfter τ i with
      | some (d, j, k) => withBase t' d j k
      | none => t'
    some ⟨t'', ptrsAfter τ i, bif keepsSp i then τ.below else 0, bif keepsSp i then τ.above else 0,
      xbAfter τ i, csAfter τ i, xcAfter τ i⟩

theorem mem_keepPtrs {ps : List (Nat × Nat × Nat × Nat)} {i d w : Nat} {e : Nat × Nat × Nat × Nat}
    (h : e ∈ keepPtrs ps i d w) : e ∈ ps ∧ (e.1 ≠ i ∨ e.2.1 + 8 ≤ d ∨ d + w ≤ e.2.1) := by
  unfold keepPtrs at h
  split at h
  · cases h
  · rw [VG.Taint.filterKeep_eq, List.mem_filter] at h
    refine ⟨h.1, ?_⟩
    have := h.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at this
    rcases this with (h | h) | h
    · exact .inl fun h' => by rw [h', Nat.beq_refl] at h; cases h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem baseOf_some {τ : T} {r q : Reg} {j k : Nat} (h : baseOf τ r = some (q, j, k)) : (r, j, k) ∈ τ.bases := by
  unfold baseOf at h
  rw [KList.find?_eq] at h
  have hq := List.find?_some h
  rw [regEq_eq, beq_iff_eq] at hq
  exact hq ▸ List.mem_of_find?_eq_some h

theorem lens_step {τ τ' : T} {i : Instr} (h : stepKeep τ i = some τ') : τ'.lens = τ.lens := by
  rw [stepKeep_eq] at h
  rcases stepKD_spec τ i with ⟨h', -⟩ | ⟨a, b, h₁, h₂, hab⟩
  · rw [h'] at h; cases h
  · rw [h₁] at h; cases h
    exact hab.lens.trans (step_lens h₂)

theorem ptrsAfter_ok {τ : TP} {i : Instr} {s s' : State} (hw : Wf τ.t s) (hp : PtrsOk τ s)
    (e : exec i s = some s') :
    ∀ q ∈ ptrsAfter τ i, q.2.1 + 8 ≤ τ.t.lens.getD q.1 0 ∧
      s'.mem.readW (byteAddr s' q.1 q.2.1) 64 = byteAddr s' q.2.2.1 q.2.2.2 := by
  have hwr := (RTaint.exec_frame e).1
  have hba : ∀ j k, byteAddr s' j k = byteAddr s j k := fun j k => by simp only [byteAddr, region, hwr]
  intro q hq
  rw [hba, hba]
  unfold ptrsAfter at hq
  split at hq
  · rename_i m w hsw
    split at hq
    · rename_i ri d hm
      rw [addrOfK_eq] at hm
      have hea := ea_of_addrOf hw hm
      rw [cond_eq_ite] at hq
      split at hq <;> [rename_i hfit; cases hq]
      rw [Nat.ble_eq] at hfit
      have hk : ∀ q ∈ keepPtrs τ.ptrs ri d w, q.2.1 + 8 ≤ τ.t.lens.getD q.1 0 ∧
          s'.mem.readW (byteAddr s q.1 q.2.1) 64 = byteAddr s q.2.2.1 q.2.2.2 := fun q hq => by
        obtain ⟨hq, hsep⟩ := mem_keepPtrs hq
        obtain ⟨hf, hr⟩ := hp q hq
        refine ⟨hf, hr ▸ Mem.readW_congr fun k hk => ?_⟩
        simp only [Nat.reduceDiv] at hk
        rw [byteAddr_add]
        apply RTaint.exec_store hsw e
        rw [hea]
        exact RTaint.byte_not_in hw (RTaint.storeW_pos hsw) hfit (by omega_using [hf, hk]) (by omega_using [hsep, hk])
      split at hq
      · rename_i m' r
        split at hq
        · rename_i b j k hb
          simp only [forceNat_eq] at hq
          rcases List.mem_cons.mp hq with rfl | hq
          · simp only [RTaint.storeW, Option.some.injEq, Prod.mk.injEq] at hsw
            obtain ⟨rfl, rfl⟩ := hsw
            refine ⟨hfit, ?_⟩
            rw [RTaint.exec_store_eq e]
            simp only
            rw [← hea, BitVec.setWidth_eq]
            exact (Mem.readW_writeW_self64 s.mem _ (s.gpr r)).trans (hw.2 _ (baseOf_some hb))
          · exact hk q hq
        · exact hk q hq
      · exact hk q hq
    · cases hq
  · rw [cond_eq_ite] at hq
    split at hq
    · cases hq
    · rename_i hwm
      rw [RTaint.exec_mem (Bool.of_not_eq_true hwm) e]
      exact hp q hq

/-- A state that differs in registers only, but for memory the same. -/
theorem PtrsOk.keep {τ τ' : TP} {s s' : State} (h : PtrsOk τ s) (hp : ∀ e ∈ τ'.ptrs, e ∈ τ.ptrs)
    (hl : τ'.t.lens = τ.t.lens) (hm : s'.mem = s.mem) (hw : s'.wr = s.wr) : PtrsOk τ' s' := by
  intro e he
  have := h e (hp e he)
  simp only [byteAddr, region] at this ⊢
  rw [hl, hm, hw]
  exact this

theorem loadPtr_ok {τ : TP} {m : MemOp} {q : Nat × Nat × Nat × Nat} (h : loadPtr τ m = some q)
    {s : State} (hw : Wf τ.t s) (hp : PtrsOk τ s) : s.mem.readW (s.ea m) 64 = byteAddr s q.2.2.1 q.2.2.2 := by
  unfold loadPtr at h
  split at h <;> [cases h; skip]
  split at h <;> [rename_i i d hm; cases h]
  rw [KList.find?_eq] at h
  rw [addrOfK_eq] at hm
  have hq := List.find?_some h
  simp only [Bool.and_eq_true] at hq
  have h1 := Nat.eq_of_beq_eq_true hq.1
  have h2 := Nat.eq_of_beq_eq_true hq.2
  rw [ea_of_addrOf hw hm, ← h1, ← h2]
  exact (hp q (List.mem_of_find?_eq_some h)).2

theorem Agree.withBase {t : T} {s₁ s₂ : State} (h : Agree t s₁ s₂) {r : Reg} {j k : Nat}
    (h₁ : s₁.gpr r = byteAddr s₁ j k) (h₂ : s₂.gpr r = byteAddr s₂ j k) :
    Agree (Taint.withBase t r j k) s₁ s₂ where
  rf := h.rf
  wr := h.wr
  wf₁ := ⟨h.wf₁.1, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h₁
    · exact h.wf₁.2 p hp⟩
  wf₂ := ⟨h.wf₂.1, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h₂
    · exact h.wf₂.2 p hp⟩
  ok := h.ok
  slots := h.slots
  lo := h.lo
  xr := h.xr
  kr := h.kr

theorem withBase_lens (t : T) (r : Reg) (j k : Nat) : (withBase t r j k).lens = t.lens := by
  cases t; rfl

theorem byteAddr_wr {s s' : State} (h : s'.wr = s.wr) (i k : Nat) : byteAddr s' i k = byteAddr s i k := by
  simp only [byteAddr, region, h]

theorem stackOk_zero {τ : TP} {s : State} (hb : τ.below = 0) (ha : τ.above = 0) : StackOk τ s :=
  fun _ _ _ => by rw [hb, ha]; exact Nat.zero_le _

theorem StackOk.keep {τ τ' : TP} {s s' : State} (h : StackOk τ s) (hl : τ'.t.lens = τ.t.lens)
    (hb : τ'.below = τ.below) (ha : τ'.above = τ.above) (hsp : s'.gpr .rsp = s.gpr .rsp) (hw : s'.wr = s.wr) :
    StackOk τ' s' := by
  intro i k hk
  rw [hb, ha, byteAddr_wr hw, hsp]
  exact h i k (hl ▸ hk)

/-- The distance from `B + c` to `x`, for `c` at most the distance from `B`. -/
theorem dist_shift {x B : Addr} {c : Nat} (hc : c ≤ (x - B).toNat) :
    (x - (B + BitVec.ofNat 64 c)).toNat = (x - B).toNat - c := by
  have hlt := (x - B).isLt
  rw [Offset.toNat_sub_add x B (by omega), show 2 ^ 64 - c + (x - B).toNat = (x - B).toNat - c + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Less stack, and no more of the regions, than a state has. -/
theorem StackOk.mono {τ τ' : TP} {s : State} (h : StackOk τ s)
    (hl : ∀ i k, k < τ'.t.lens.getD i 0 → k < τ.t.lens.getD i 0)
    (hb : τ'.below ≤ τ.below) (ha : τ'.above ≤ τ.above) : StackOk τ' s := by
  intro i k hk
  have hD := h i k (hl i k hk)
  rw [Offset.sub_ofNat_eq (s.gpr .rsp) hb, dist_shift (by omega)]
  omega

theorem RegsOk.keep {τ τ' : TP} {s s' : State} (h : RegsOk τ s) (hx : ∀ e ∈ τ'.xb, e ∈ τ.xb)
    (hc : ∀ e ∈ τ'.cs, e ∈ τ.cs ∧ s'.gpr e.1 = s.gpr e.1) (hy : ∀ e ∈ τ'.xc, e ∈ τ.xc)
    (hxm : s'.xmm = s.xmm) (hw : s'.wr = s.wr) : RegsOk τ' s' := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [hxm, byteAddr_wr hw]; exact h.1 e (hx e he)
  · rw [(hc e he).2]; exact h.2.1 e (hc e he).1
  · rw [hxm]; exact h.2.2 e (hy e he)

theorem xbFind_ok {τ : TP} {x : XReg} {q : XReg × Nat × Nat} (h : xbFind τ x = some q) {s : State}
    (hx : RegsOk τ s) : (s.xmm x).extractLsb' 0 64 = byteAddr s q.2.1 q.2.2 := by
  unfold xbFind at h
  rw [KList.find?_eq] at h
  have hq := List.find?_some h
  rw [xregEq_eq, beq_iff_eq] at hq
  rw [← hq]
  exact hx.1 q (List.mem_of_find?_eq_some h)

theorem csFind_ok {τ : TP} {r : Reg} {q : Reg × Nat} (h : csFind τ r = some q) {s : State}
    (hx : RegsOk τ s) : s.gpr r = BitVec.ofNat 64 q.2 := by
  unfold csFind at h
  rw [KList.find?_eq] at h
  have hq := List.find?_some h
  rw [regEq_eq, beq_iff_eq] at hq
  rw [← hq]
  exact hx.2.1 q (List.mem_of_find?_eq_some h)

theorem xcFind_ok {τ : TP} {x : XReg} {q : XReg × Nat} (h : xcFind τ x = some q) {s : State}
    (hx : RegsOk τ s) : (s.xmm x).extractLsb' 0 64 = BitVec.ofNat 64 q.2 := by
  unfold xcFind at h
  rw [KList.find?_eq] at h
  have hq := List.find?_some h
  rw [xregEq_eq, beq_iff_eq] at hq
  rw [← hq]
  exact hx.2.2 q (List.mem_of_find?_eq_some h)

theorem mem_csDrop {cs : List (Reg × Nat)} {d : Reg} {q : Reg × Nat} (h : q ∈ csDrop cs d) : q ∈ cs ∧ q.1 ≠ d := by
  unfold csDrop at h
  rw [KList.filter_eq, List.mem_filter, regEq_eq] at h
  exact ⟨h.1, fun e => by simp [e] at h⟩

theorem mem_xfilter {α : Type} {xs : List (XReg × α)} {x : XReg} {q : XReg × α}
    (h : q ∈ KList.filter (fun e => !xregEq e.1 x) xs) : q ∈ xs ∧ q.1 ≠ x := by
  rw [KList.filter_eq, List.mem_filter, xregEq_eq] at h
  exact ⟨h.1, fun e => by simp [e] at h⟩

/-- The constants after `d` is set to `c`. -/
theorem cs_set {τ : TP} {s : State} (h : RegsOk τ s) (d : Reg) (c : Nat) :
    ∀ q ∈ (d, c) :: csDrop τ.cs d, (s.setReg d (BitVec.ofNat 64 c)).gpr q.1 = BitVec.ofNat 64 q.2 := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · simp only [State.setReg, ite_true]
  · obtain ⟨hq, hne⟩ := mem_csDrop hq
    rw [setReg_ne hne]; exact h.2.1 q hq

theorem cs_drop {τ : TP} {s : State} (h : RegsOk τ s) (d : Reg) (v : BitVec 64) :
    ∀ q ∈ csDrop τ.cs d, (s.setReg d v).gpr q.1 = BitVec.ofNat 64 q.2 := by
  intro q hq
  obtain ⟨hq, hne⟩ := mem_csDrop hq
  rw [setReg_ne hne]; exact h.2.1 q hq

theorem csAfter_ok {τ : TP} {i : Instr} {s s' : State} (h : RegsOk τ s) (e : exec i s = some s') :
    ∀ q ∈ csAfter τ i, s'.gpr q.1 = BitVec.ofNat 64 q.2 := by
  unfold csAfter
  split
  · rename_i d v
    simp only [reduceExec, readSrc32, Option.map_some, Option.some.injEq] at e
    subst e
    have : v.setWidth 64 = BitVec.ofNat 64 v.toNat := (BitVec.ofNat_toNat 64 v).symm
    simp only [State.setReg32, this]
    exact cs_set h d v.toNat
  · rename_i d v
    simp only [reduceExec, Option.some.injEq] at e
    subst e
    intro q hq
    have := cs_set h d v.toNat q hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · rename_i d v
    simp only [reduceExec, readSrc, Option.map_some, Option.some.injEq] at e
    subst e
    rw [cond_eq_ite]
    split
    · exact cs_drop h d _
    · rename_i hm
      have : v.signExtend 64 = BitVec.ofNat 64 v.toNat := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (Bool.of_not_eq_true hm), BitVec.ofNat_toNat]
      rw [this]; exact cs_set h d v.toNat
  · rename_i d r
    simp only [reduceExec, readSrc, Option.map_some, Option.some.injEq] at e
    subst e
    split
    · rename_i q c hq
      rw [csFind_ok hq h]; exact cs_set h d c
    · exact cs_drop h d _
  · rename_i d r
    simp only [reduceExec, readSrc32, Option.map_some, Option.some.injEq] at e
    subst e
    split
    · rename_i q c hq
      rw [cond_eq_ite]
      split
      · rename_i hc
        have hc' : c < 2 ^ 64 := by rw [Nat.blt_eq] at hc; omega
        have : ((s.gpr r).setWidth 32).setWidth 64 = BitVec.ofNat 64 c := by
          rw [csFind_ok hq h]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.blt_eq] at hc; omega
        simp only [State.setReg32, this]
        exact cs_set h d c
      · exact cs_drop h d _
    · exact cs_drop h d _
  · rename_i d x
    simp only [reduceExec, Option.some.injEq] at e
    subst e
    split
    · rename_i q c hq
      rw [xcFind_ok hq h]; exact cs_set h d c
    · exact cs_drop h d _
  · intro q hq
    rw [KList.filter_eq, List.mem_filter, Bool.not_eq_true'] at hq
    rw [exec_gpr hq.2 e]; exact h.2.1 q hq.1

theorem xcAfter_ok {τ : TP} {i : Instr} {s s' : State} (h : RegsOk τ s) (e : exec i s = some s') :
    ∀ q ∈ xcAfter τ i, (s'.xmm q.1).extractLsb' 0 64 = BitVec.ofNat 64 q.2 := by
  intro q hq
  unfold xcAfter at hq
  split at hq
  · rename_i x r
    simp only [reduceExec, XOp.exec, Option.some.injEq] at e
    subst e
    have hf : ∀ q ∈ KList.filter (fun e => !xregEq e.1 x) τ.xc,
        ((s.setXmm x ((0 : BitVec 64) ++ s.gpr r)).xmm q.1).extractLsb' 0 64 = BitVec.ofNat 64 q.2 := by
      intro q hq
      obtain ⟨hq, hne⟩ := mem_xfilter hq
      simp only [State.setXmm, hne, ite_false]
      exact h.2.2 q hq
    split at hq
    · rename_i b c hb
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [State.setXmm, ite_true]
        rw [← csFind_ok hb h]
        ext k hk; simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [hk]
      · exact hf q hq
    · exact hf q hq
  · rw [cond_eq_ite] at hq
    split at hq
    · cases hq
    · rename_i hv
      rw [KeepReg.exec_xmm (Bool.of_not_eq_true hv) e]
      exact h.2.2 q hq

theorem xbAfter_ok {τ : TP} {i : Instr} {s s' : State} (hw : Wf τ.t s) (hx : RegsOk τ s)
    (e : exec i s = some s') :
    ∀ q ∈ xbAfter τ i, (s'.xmm q.1).extractLsb' 0 64 = byteAddr s' q.2.1 q.2.2 := by
  have hba := byteAddr_wr (RTaint.exec_frame e).1
  intro q hq
  rw [hba]
  unfold xbAfter at hq
  split at hq
  · rename_i x r
    simp only [reduceExec, XOp.exec, Option.some.injEq] at e
    subst e
    have hf : ∀ q ∈ KList.filter (fun e => !xregEq e.1 x) τ.xb,
        ((s.setXmm x ((0 : BitVec 64) ++ s.gpr r)).xmm q.1).extractLsb' 0 64 = byteAddr s q.2.1 q.2.2 := by
      intro q hq
      obtain ⟨hq, hne⟩ := mem_xfilter hq
      simp only [State.setXmm, hne, ite_false]
      exact hx.1 q hq
    split at hq
    · rename_i b j k hb
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [State.setXmm, ite_true]
        rw [show byteAddr s j k = s.gpr r from (hw.2 _ (baseOf_some hb)).symm]
        ext k hk; simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [hk]
      · exact hf q hq
    · exact hf q hq
  · rw [cond_eq_ite] at hq
    split at hq
    · cases hq
    · rename_i hv
      rw [KeepReg.exec_xmm (Bool.of_not_eq_true hv) e]
      exact hx.1 q hq

/-- The address the destination of `i` holds, from `baseAfter`. -/
theorem baseAfter_ok {τ : TP} {i : Instr} {d : Reg} {j k : Nat} (hb : baseAfter τ i = some (d, j, k))
    {s s' : State} (hw : Wf τ.t s) (hp : PtrsOk τ s) (hx : RegsOk τ s) (e : exec i s = some s') :
    s'.gpr d = byteAddr s' j k := by
  have hwr := (RTaint.exec_frame e).1
  rw [byteAddr_wr hwr]
  unfold baseAfter at hb
  split at hb
  · rename_i d' m
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp hb
    cases h
    rw [(RTaint.exec_mov_mem e).1]
    exact loadPtr_ok hq hw hp
  · rename_i d' x
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp hb
    cases h
    simp only [reduceExec, Option.some.injEq] at e
    subst e
    simp only [State.setReg, ite_true]
    exact xbFind_ok hq hx
  · rename_i d' r
    simp only [reduceExec, execAlu, readSrc, Option.bind_some, Option.some.injEq] at e
    subst e
    have add : ∀ (c k : Nat) (a : Addr), BitVec.ofNat 64 c + (a + BitVec.ofNat 64 k) = a + BitVec.ofNat 64 (k + c) := by
      intro c k a
      rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc]
    split at hb
    · rename_i _ _ c _ j' k' hc hr
      cases hb
      simp only [State.setReg, State.setFlags, arithFlags, ite_true]
      rw [csFind_ok hc hx, hw.2 _ (baseOf_some hr)]
      exact add c k' _
    · split at hb
      · rename_i _ _ j' k' _ c hd hc
        cases hb
        simp only [State.setReg, State.setFlags, arithFlags, ite_true]
        rw [csFind_ok hc hx, hw.2 _ (baseOf_some hd), BitVec.add_comm]
        exact add c k' _
      · cases hb
  · rename_i d' r
    simp only [reduceExec, execAlu, readSrc, Option.bind_some, Option.some.injEq] at e
    subst e
    split at hb
    · rename_i _ _ j' k' _ c hd hc
      rw [cond_eq_ite] at hb
      split at hb <;> [rename_i hle; cases hb]
      cases hb
      rw [Nat.ble_eq] at hle
      simp only [State.setReg, State.setFlags, arithFlags, ite_true]
      have hk : BitVec.ofNat 64 k' = BitVec.ofNat 64 (k' - c) + BitVec.ofNat 64 c := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
      rw [csFind_ok hc hx, hw.2 _ (baseOf_some hd), hk, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      rfl
    · cases hb
  · cases hb

theorem stackOk_step {τ : TP} {t' : T} {i : Instr} {s s' : State} (h : StackOk τ s) (hl : t'.lens = τ.t.lens)
    (e : exec i s = some s') (ps : List (Nat × Nat × Nat × Nat)) (xs : List (XReg × Nat × Nat))
    (cs : List (Reg × Nat)) (ys : List (XReg × Nat)) :
    StackOk ⟨t', ps, bif keepsSp i then τ.below else 0, bif keepsSp i then τ.above else 0, xs, cs, ys⟩ s' := by
  cases hk : keepsSp i
  · exact stackOk_zero rfl rfl
  · exact h.keep hl rfl rfl (exec_rsp (SpTest.sound i hk) e) (RTaint.exec_frame e).1

theorem stepP_sound {τ τ' : TP} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : AgreeP τ s₁ s₂)
    (hs : stepP τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ AgreeP τ' s₁' s₂' := by
  obtain ⟨hA, ⟨p₁, k₁, x₁⟩, ⟨p₂, k₂, x₂⟩⟩ := ha
  unfold stepP at hs
  split at hs <;> [cases hs; rename_i t' ht]
  obtain ⟨hl, hB⟩ := taint.step_sound (i := i) hA ht e₁ e₂
  refine ⟨hl, ?_⟩
  have hlens := lens_step ht
  have side : ∀ {s s'} (t'' : T), t''.lens = τ.t.lens → Wf τ.t s → PtrsOk τ s → StackOk τ s → RegsOk τ s →
      exec i s = some s' →
      Side ⟨t'', ptrsAfter τ i, bif keepsSp i then τ.below else 0, bif keepsSp i then τ.above else 0,
        xbAfter τ i, csAfter τ i, xcAfter τ i⟩ s' := fun t'' hl hw p k x e =>
    ⟨fun q hq => hl ▸ ptrsAfter_ok hw p e q hq, stackOk_step k hl e _ _ _ _,
      xbAfter_ok hw x e, csAfter_ok x e, xcAfter_ok x e⟩
  cases hs
  split
  · rename_i d j k hb
    exact ⟨hB.withBase (baseAfter_ok hb hA.wf₁ p₁ x₁ e₁) (baseAfter_ok hb hA.wf₂ p₂ x₂ e₂),
      side _ ((withBase_lens _ _ _ _).trans hlens) hA.wf₁ p₁ k₁ x₁ e₁,
      side _ ((withBase_lens _ _ _ _).trans hlens) hA.wf₂ p₂ k₂ x₂ e₂⟩
  · exact ⟨hB, side _ hlens hA.wf₁ p₁ k₁ x₁ e₁, side _ hlens hA.wf₂ p₂ k₂ x₂ e₂⟩

/-- `ps` contains `e`. -/
def memPtr (e : Nat × Nat × Nat × Nat) (ps : List (Nat × Nat × Nat × Nat)) : Bool :=
  KList.any ps fun q => Nat.beq e.1 q.1 && Nat.beq e.2.1 q.2.1 && Nat.beq e.2.2.1 q.2.2.1 && Nat.beq e.2.2.2 q.2.2.2

theorem memPtr_mem {e : Nat × Nat × Nat × Nat} {ps : List (Nat × Nat × Nat × Nat)} (h : memPtr e ps = true) :
    e ∈ ps := by
  unfold memPtr at h
  rw [KList.any_eq, List.any_eq_true] at h
  obtain ⟨q, hq, h⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact (Prod.ext (Nat.eq_of_beq_eq_true h1) (Prod.ext (Nat.eq_of_beq_eq_true h2)
    (Prod.ext (Nat.eq_of_beq_eq_true h3) (Nat.eq_of_beq_eq_true h4))) : e = q) ▸ hq

/-- `xs` contains `e`. -/
def memXb (e : XReg × Nat × Nat) (xs : List (XReg × Nat × Nat)) : Bool :=
  KList.any xs fun q => xregEq e.1 q.1 && Nat.beq e.2.1 q.2.1 && Nat.beq e.2.2 q.2.2

theorem memXb_mem {e : XReg × Nat × Nat} {xs : List (XReg × Nat × Nat)} (h : memXb e xs = true) : e ∈ xs := by
  unfold memXb at h
  rw [KList.any_eq, List.any_eq_true] at h
  obtain ⟨q, hq, h⟩ := h
  simp only [Bool.and_eq_true, xregEq_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact (Prod.ext h1 (Prod.ext (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3)) : e = q) ▸ hq

/-- `cs` contains `e`. -/
def memCs (e : Reg × Nat) (cs : List (Reg × Nat)) : Bool :=
  KList.any cs fun q => regEq e.1 q.1 && Nat.beq e.2 q.2

theorem memCs_mem {e : Reg × Nat} {cs : List (Reg × Nat)} (h : memCs e cs = true) : e ∈ cs := by
  unfold memCs at h
  rw [KList.any_eq, List.any_eq_true] at h
  obtain ⟨q, hq, h⟩ := h
  simp only [Bool.and_eq_true, regEq_eq, beq_iff_eq] at h
  exact (Prod.ext h.1 (Nat.eq_of_beq_eq_true h.2) : e = q) ▸ hq

/-- `xs` contains `e`. -/
def memXc (e : XReg × Nat) (xs : List (XReg × Nat)) : Bool :=
  KList.any xs fun q => xregEq e.1 q.1 && Nat.beq e.2 q.2

theorem memXc_mem {e : XReg × Nat} {xs : List (XReg × Nat)} (h : memXc e xs = true) : e ∈ xs := by
  unfold memXc at h
  rw [KList.any_eq, List.any_eq_true] at h
  obtain ⟨q, hq, h⟩ := h
  simp only [Bool.and_eq_true, xregEq_eq, beq_iff_eq] at h
  exact (Prod.ext h.1 (Nat.eq_of_beq_eq_true h.2) : e = q) ▸ hq

def leP (τ σ : TP) : Bool :=
  leK τ.t σ.t && KList.all τ.ptrs (memPtr · σ.ptrs) && Nat.ble τ.below σ.below && Nat.ble τ.above σ.above &&
    KList.all τ.xb (memXb · σ.xb) && KList.all τ.cs (memCs · σ.cs) && KList.all τ.xc (memXc · σ.xc)

theorem leP_sound {τ σ : TP} {s₁ s₂ : State} (hle : leP τ σ = true) (h : AgreeP σ s₁ s₂) : AgreeP τ s₁ s₂ := by
  simp only [leP, Bool.and_eq_true, KList.all_eq, List.all_eq_true, Nat.ble_eq] at hle
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hb⟩, ha⟩, hx⟩, hc⟩, hy⟩ := hle
  have hl : τ.t.lens = σ.t.lens := by
    rw [leK_eq] at h1
    simp only [le, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1.1.1.2
  have side : ∀ {s}, Side σ s → Side τ s := fun ⟨p, k, x⟩ =>
    ⟨p.keep (fun e he => memPtr_mem (h2 e he)) hl rfl rfl, k.mono (fun i k h => hl ▸ h) hb ha,
      x.keep (fun e he => memXb_mem (hx e he)) (fun e he => ⟨memCs_mem (hc e he), rfl⟩)
        (fun e he => memXc_mem (hy e he)) rfl rfl⟩
  exact ⟨taint.le_sound h1 h.1, side h.2.1, side h.2.2⟩

def meetP (τ₁ τ₂ : TP) : TP where
  t := meet τ₁.t τ₂.t
  ptrs := if τ₁.t.lens = τ₂.t.lens then KList.filter (memPtr · τ₂.ptrs) τ₁.ptrs else []
  below := min τ₁.below τ₂.below
  above := min τ₁.above τ₂.above
  xb := KList.filter (memXb · τ₂.xb) τ₁.xb
  cs := KList.filter (memCs · τ₂.cs) τ₁.cs
  xc := KList.filter (memXc · τ₂.xc) τ₁.xc

theorem meetP_ok {τ₁ τ₂ : TP} {s : State} (h : PtrsOk τ₁ s ∨ PtrsOk τ₂ s) : PtrsOk (meetP τ₁ τ₂) s := by
  intro e he
  simp only [meetP] at he ⊢
  split at he <;> [rename_i hl; cases he]
  rw [KList.filter_eq, List.mem_filter] at he
  simp only [meet, ite_eq_left hl]
  rcases h with h | h
  · exact h e he.1
  · rw [hl]; exact h e (memPtr_mem he.2)

theorem meetP_side {τ₁ τ₂ : TP} {s : State} (h : Side τ₁ s ∨ Side τ₂ s) : Side (meetP τ₁ τ₂) s := by
  refine ⟨meetP_ok (h.imp (·.1) (·.1)), ?_, ?_⟩
  · have hl : ∀ {τ : TP}, (τ₁.t.lens = τ₂.t.lens → τ.t.lens = τ₁.t.lens) →
        ∀ i k, k < (meetP τ₁ τ₂).t.lens.getD i 0 → k < τ.t.lens.getD i 0 := by
      intro τ hτ i k hk
      simp only [meetP, meet] at hk
      split at hk
      · rename_i he; rw [hτ he]; exact hk
      · simp at hk
    rcases h with ⟨-, k, -⟩ | ⟨-, k, -⟩
    · exact k.mono (hl fun _ => rfl) (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    · exact k.mono (hl fun he => he.symm) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  · rcases h with ⟨-, -, x⟩ | ⟨-, -, x⟩
    · refine x.keep (fun e he => ?_) (fun e he => ⟨?_, rfl⟩) (fun e he => ?_) rfl rfl <;>
        simp only [meetP, KList.filter_eq, List.mem_filter] at he <;> exact he.1
    · refine x.keep (fun e he => ?_) (fun e he => ⟨?_, rfl⟩) (fun e he => ?_) rfl rfl <;>
        simp only [meetP, KList.filter_eq, List.mem_filter] at he
      · exact memXb_mem he.2
      · exact memCs_mem he.2
      · exact memXc_mem he.2

/-- What a call does to a state: it keeps the regions and the SSE
registers, moves `rsp` down by 8, and writes only the 8 bytes there. -/
theorem call_eq {s s' : State} (e : isa.call s = some s') :
    s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ s'.gpr .rsp = s.gpr .rsp - 8 ∧
      ∀ x, ¬ (x - (s.gpr .rsp - 8)).toNat < 8 → s'.mem x = s.mem x := by
  simp only [isa, call, Option.some.injEq] at e
  subst e
  refine ⟨rfl, rfl, by simp only [State.setReg, ite_true], fun x hx => ?_⟩
  simp only [Mem.writeW]
  exact Mem.write_apply hx

/-- A call where `rsp - 8` lies in the stack known to be outside the regions
keeps their first `lens` bytes. -/
theorem call_keeps {τ : TP} {s s' : State} (h : StackOk τ s) (hb : 8 ≤ τ.below) (e : isa.call s = some s')
    {i k : Nat} (hk : k < τ.t.lens.getD i 0) : s'.mem (byteAddr s' i k) = s.mem (byteAddr s i k) := by
  obtain ⟨hw, -, -, hm⟩ := call_eq e
  rw [byteAddr_wr hw]
  refine hm _ ?_
  have hD := h i k hk
  rw [show s.gpr .rsp - 8 = s.gpr .rsp - BitVec.ofNat 64 τ.below + BitVec.ofNat 64 (τ.below - 8) from
    Offset.sub_ofNat_eq (s.gpr .rsp) (a := 8) hb, dist_shift (by omega)]
  omega

/-- `taint`'s state after a call that keeps the slots. -/
def callT (t : T) : T := { t with bases := kill t .rsp, lo := .empty }

/-- A call stores its return address at `rsp - 8`: where that is known to be
outside the writable regions, it keeps every slot and pointer; else it
forgets them. -/
def callStepP (τ : TP) : Option TP :=
  if 8 ≤ τ.below then
    if pub τ.t .rsp then some ⟨callT τ.t, τ.ptrs, τ.below - 8, τ.above + 8, τ.xb, csDrop τ.cs .rsp, τ.xc⟩
    else none
  else (callStep τ.t).map fun t => ⟨t, [], 0, 0, τ.xb, csDrop τ.cs .rsp, τ.xc⟩

/-- Pointers in memory that a change of memory outside the regions' first
`lens` bytes keeps. -/
theorem PtrsOk.mem {τ τ' : TP} {s s' : State} (h : PtrsOk τ s) (hp : τ'.ptrs = τ.ptrs)
    (hl : τ'.t.lens = τ.t.lens) (hw : s'.wr = s.wr)
    (hm : ∀ i k, k < τ.t.lens.getD i 0 → s'.mem (byteAddr s i k) = s.mem (byteAddr s i k)) : PtrsOk τ' s' := by
  intro q hq
  rw [hp] at hq
  obtain ⟨hf, hr⟩ := h q hq
  refine ⟨hl ▸ hf, ?_⟩
  rw [byteAddr_wr hw, byteAddr_wr hw, ← hr]
  refine Mem.readW_congr fun n hn => ?_
  simp only [Nat.reduceDiv] at hn
  rw [byteAddr_add]
  exact hm _ _ (by omega)

theorem stackOk_call {τ : TP} {s s' : State} (h : StackOk τ s) (hb : 8 ≤ τ.below) (e : isa.call s = some s') :
    StackOk ⟨callT τ.t, τ.ptrs, τ.below - 8, τ.above + 8, τ.xb, csDrop τ.cs .rsp, τ.xc⟩ s' := by
  intro i n hn
  obtain ⟨hw, -, hsp, -⟩ := call_eq e
  have hD := h i n hn
  have hbase : s'.gpr .rsp - BitVec.ofNat 64 (τ.below - 8) = s.gpr .rsp - BitVec.ofNat 64 τ.below := by
    rw [hsp, show s.gpr .rsp - 8 = s.gpr .rsp - BitVec.ofNat 64 τ.below + BitVec.ofNat 64 (τ.below - 8) from
      Offset.sub_ofNat_eq (s.gpr .rsp) (a := 8) hb, BitVec.add_sub_cancel]
  show τ.below - 8 + (τ.above + 8) ≤ (byteAddr s' i n - (s'.gpr .rsp - BitVec.ofNat 64 (τ.below - 8))).toNat
  rw [hbase, byteAddr_wr hw]
  omega

theorem agree_call {τ : TP} {s₁ s₂ s₁' s₂' : State} (hA : Agree τ.t s₁ s₂)
    (h₂ : Agree { τ.t with bases := kill τ.t .rsp, slots := [], lo := .empty } s₁' s₂')
    (hm₁ : ∀ i k, k < τ.t.lens.getD i 0 → s₁'.mem (byteAddr s₁' i k) = s₁.mem (byteAddr s₁ i k))
    (hm₂ : ∀ i k, k < τ.t.lens.getD i 0 → s₂'.mem (byteAddr s₂' i k) = s₂.mem (byteAddr s₂ i k)) :
    Agree (callT τ.t) s₁' s₂' where
  rf := h₂.rf
  wr := h₂.wr
  wf₁ := h₂.wf₁
  wf₂ := h₂.wf₂
  ok := hA.ok
  slots sl hsl k hk₁ hk₂ := by
    have hk := hA.ok sl hsl
    rw [hm₁ _ _ (by omega), hm₂ _ _ (by omega)]
    exact hA.slots sl hsl k hk₁ hk₂
  lo := h₂.lo
  xr := h₂.xr
  kr := h₂.kr

theorem regs_rsp {τ τ' : TP} {s s' : State} (h : RegsOk τ s) (hx : τ'.xb = τ.xb) (hc : τ'.cs = csDrop τ.cs .rsp)
    (hy : τ'.xc = τ.xc) (hg : ∀ r, r ≠ .rsp → s'.gpr r = s.gpr r) (hxm : s'.xmm = s.xmm) (hw : s'.wr = s.wr) :
    RegsOk τ' s' :=
  h.keep (fun e he => hx ▸ he) (fun e he => by
    rw [hc] at he; obtain ⟨he, hne⟩ := mem_csDrop he; exact ⟨he, hg _ hne⟩) (fun e he => hy ▸ he) hxm hw

theorem call_gpr {s s' : State} (e : isa.call s = some s') {r : Reg} (h : r ≠ .rsp) : s'.gpr r = s.gpr r := by
  simp only [isa, call, Option.some.injEq] at e
  subst e
  exact setReg_ne h

theorem callP_sound {τ τ' : TP} {s₁ s₂ s₁' s₂' : State} (ha : AgreeP τ s₁ s₂) (hs : callStepP τ = some τ')
    (e₁ : isa.call s₁ = some s₁') (e₂ : isa.call s₂ = some s₂') :
    isa.callAddrs s₁ = isa.callAddrs s₂ ∧ AgreeP τ' s₁' s₂' := by
  obtain ⟨hA, ⟨p₁, k₁, x₁⟩, ⟨p₂, k₂, x₂⟩⟩ := ha
  obtain ⟨hw₁, hx₁, -, -⟩ := call_eq e₁
  obtain ⟨hw₂, hx₂, -, -⟩ := call_eq e₂
  unfold callStepP at hs
  split at hs
  · rename_i hb
    split at hs <;> [rename_i hp; cases hs]
    cases hs
    have hc : callStep τ.t = some { τ.t with bases := kill τ.t .rsp, slots := [], lo := .empty } := by
      simp only [callStep, hp, ite_true]
    obtain ⟨h₁, h₂⟩ := call_sound hA hc e₁ e₂
    have hm₁ : ∀ i k, k < τ.t.lens.getD i 0 → s₁'.mem (byteAddr s₁' i k) = s₁.mem (byteAddr s₁ i k) :=
      fun _ _ hk => call_keeps k₁ hb e₁ hk
    have hm₂ : ∀ i k, k < τ.t.lens.getD i 0 → s₂'.mem (byteAddr s₂' i k) = s₂.mem (byteAddr s₂ i k) :=
      fun _ _ hk => call_keeps k₂ hb e₂ hk
    refine ⟨h₁, agree_call hA h₂ hm₁ hm₂,
      ⟨p₁.mem rfl rfl hw₁ fun i k hk => ?_, stackOk_call k₁ hb e₁,
        regs_rsp x₁ rfl rfl rfl (fun _ h => call_gpr e₁ h) hx₁ hw₁⟩,
      ⟨p₂.mem rfl rfl hw₂ fun i k hk => ?_, stackOk_call k₂ hb e₂,
        regs_rsp x₂ rfl rfl rfl (fun _ h => call_gpr e₂ h) hx₂ hw₂⟩⟩
    · have := hm₁ i k hk; rwa [byteAddr_wr hw₁] at this
    · have := hm₂ i k hk; rwa [byteAddr_wr hw₂] at this
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨h₁, h₂⟩ := call_sound hA ht e₁ e₂
    exact ⟨h₁, h₂, ⟨fun _ h => (List.not_mem_nil h).elim, stackOk_zero rfl rfl,
        regs_rsp x₁ rfl rfl rfl (fun _ h => call_gpr e₁ h) hx₁ hw₁⟩,
      ⟨fun _ h => (List.not_mem_nil h).elim, stackOk_zero rfl rfl,
        regs_rsp x₂ rfl rfl rfl (fun _ h => call_gpr e₂ h) hx₂ hw₂⟩⟩

/-- A return moves `rsp` up by 8: the stack known below it grows by as much,
where that much was known above it. -/
def retStepP (τ : TP) : Option TP :=
  (retStep τ.t).map fun t =>
    if 8 ≤ τ.above then ⟨t, τ.ptrs, τ.below + 8, τ.above - 8, τ.xb, csDrop τ.cs .rsp, τ.xc⟩
    else ⟨t, τ.ptrs, 0, 0, τ.xb, csDrop τ.cs .rsp, τ.xc⟩

theorem retP_sound {τ τ' : TP} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (ha : AgreeP τ b₁ b₂) (hs : retStepP τ = some τ')
    (e₁ : isa.ret a₁ b₁ = some c₁) (e₂ : isa.ret a₂ b₂ = some c₂) :
    isa.retAddrs b₁ = isa.retAddrs b₂ ∧ AgreeP τ' c₁ c₂ := by
  obtain ⟨hA, ⟨p₁, k₁, x₁⟩, ⟨p₂, k₂, x₂⟩⟩ := ha
  unfold retStepP at hs
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨h₁, h₂⟩ := ret_sound hA ht e₁ e₂
  have hl : t.lens = τ.t.lens := by
    unfold retStep at ht; split at ht <;> cases ht; rfl
  have mw : ∀ {a b c : State}, isa.ret a b = some c →
      c.mem = b.mem ∧ c.wr = b.wr ∧ c.xmm = b.xmm ∧ c.gpr .rsp = b.gpr .rsp + 8 ∧
        ∀ r, r ≠ .rsp → c.gpr r = b.gpr r := fun e => by
    simp only [isa, ret] at e; split at e <;> cases e
    exact ⟨rfl, rfl, rfl, by simp only [State.setReg, ite_true], fun _ h => setReg_ne h⟩
  have side : ∀ {a b c : State}, PtrsOk τ b → StackOk τ b → RegsOk τ b → isa.ret a b = some c →
      Side (if 8 ≤ τ.above then ⟨t, τ.ptrs, τ.below + 8, τ.above - 8, τ.xb, csDrop τ.cs .rsp, τ.xc⟩
        else ⟨t, τ.ptrs, 0, 0, τ.xb, csDrop τ.cs .rsp, τ.xc⟩) c :=
    fun {a b c} p k x e => by
      obtain ⟨hm, hw, hx, hsp, hg⟩ := mw e
      split
      · rename_i h8
        refine ⟨p.keep (fun _ h => h) hl hm hw, fun i n hn => ?_, regs_rsp x rfl rfl rfl hg hx hw⟩
        have hD := k i n (hl ▸ hn)
        have hbase : c.gpr .rsp - BitVec.ofNat 64 (τ.below + 8) = b.gpr .rsp - BitVec.ofNat 64 τ.below := by
          rw [hsp, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 τ.below), ← BitVec.sub_sub]
          exact congrArg (· - BitVec.ofNat 64 τ.below) (BitVec.add_sub_cancel _ 8)
        simp only
        rw [hbase, byteAddr_wr hw]
        omega
      · exact ⟨p.keep (fun _ h => h) hl hm hw, stackOk_zero rfl rfl, regs_rsp x rfl rfl rfl hg hx hw⟩
  exact ⟨h₁, by split <;> exact h₂, side p₁ k₁ x₁ e₁, side p₂ k₂ x₂ e₂⟩

end Taint

/-- Taint tracking for x86-64, with pointers kept in memory. -/
def taintP : VG.Taint isa where
  T := Taint.TP
  Agree := Taint.AgreeP
  step := Taint.stepP
  step_sound := Taint.stepP_sound
  condPub τ _ := τ.t.flags
  cond_sound h := Taint.cond_sound h.1
  meet := Taint.meetP
  meet_left h := ⟨Taint.meet_left h.1, Taint.meetP_side (.inl h.2.1), Taint.meetP_side (.inl h.2.2)⟩
  meet_right h := ⟨Taint.meet_right h.1, Taint.meetP_side (.inr h.2.1), Taint.meetP_side (.inr h.2.2)⟩
  le := Taint.leP
  le_sound := Taint.leP_sound
  call := Taint.callStepP
  call_sound := Taint.callP_sound
  ret := Taint.retStepP
  ret_sound := Taint.retP_sound
  -- Frames are not analysed.
  push _ _ := none
  push_sound _ h := by cases h
  pop _ _ := none
  pop_sound _ h := by cases h

kernel_fn VG.Taint.check taintP

/-- Two states that `taint` relates, with no pointer or constant known in
memory or in a register, and no stack known outside the regions. -/
theorem Taint.Agree.toP {τ : Taint.T} {s₁ s₂ : State} (h : Taint.Agree τ s₁ s₂) :
    taintP.Agree ({ t := τ } : Taint.TP) s₁ s₂ :=
  have z : ∀ {α : Type} {P : α → Prop}, ∀ e ∈ ([] : List α), P e := fun _ h => (List.not_mem_nil h).elim
  ⟨h, ⟨z, Taint.stackOk_zero rfl rfl, z, z, z⟩, ⟨z, Taint.stackOk_zero rfl rfl, z, z, z⟩⟩

end VG.X86_64
