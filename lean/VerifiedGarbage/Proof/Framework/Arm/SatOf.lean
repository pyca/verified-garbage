module

public import VerifiedGarbage.Proof.Framework.Arm.MoveArgs
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-! # Satisfiable contracts on 32-bit ARM, by a state that the kernel checks

`sat_args` and `sat_consts`: a contract is satisfiable if a state of fixed
shape (`satOf`: each pointer `2²⁴ (i + 1)`, each integer the value given,
`sp` `2³¹` with the stack arguments above it, and the tables of constants at
`2³¹ + 2²⁸` on) meets what `Sig.check` evaluates and the contract's further
precondition. The same proof serves every stack up to a megabyte, so a
function given more stack for its frame record needs no other proof.
-/

@[expose] public section

namespace VG.Arm.Rec

open VG.Arm.FrameStack

/-! ## With less stack -/

theorem reserved_mono {n N : Nat} (hn : n ≤ N) {s : State} (hN : N ≤ s.sp.toNat) {t : Region}
    (h : ∀ r ∈ abi.reserved N s, r.Disjoint t) : ∀ r ∈ abi.reserved n s, r.Disjoint t := by
  intro r hr
  obtain ⟨h0, hr⟩ := reserved_mem hr
  rw [hr (Nat.le_trans hn hN)]
  exact (h _ (below_reserved (by omega_using [h0, hn]) hN)).sub_left (belowA_sub hn hN)

theorem consts_wf_mono {cs : List (String × List (BitVec 64))} {ws : List Nat} {n N : Nat} (hn : n ≤ N) {s : State}
    (h : (abi.withConsts cs).wf ws N s) : (abi.withConsts cs).wf ws n s := by
  have hp : ∀ {s}, abi.wf ws N s → abi.wf ws n s := fun h => by
    rw [abi_wf_iff] at h ⊢; exact ⟨Nat.le_trans hn h.1, h.2⟩
  cases cs with
  | nil => exact hp h
  | cons c cs =>
    rw [withConsts_wf] at h ⊢
    refine ⟨hp h.1, h.2.1, h.2.2.1, fun t ht => ?_, h.2.2.2.2⟩
    obtain ⟨a, b, e⟩ := h.2.2.2.1 t ht
    exact ⟨a, b, fun r hr => (reserved_mono hn (abi_wf_iff.mp h.1).1 (fun r hr => (e r hr).symm) r hr).symm⟩

theorem consts_abi {cs : List (String × List (BitVec 64))} {ws : List Nat} {n : Nat} {s : State}
    (h : (abi.withConsts cs).wf ws n s) : abi.wf ws n s := by
  cases cs with
  | nil => exact h
  | cons c cs => exact h.1

/-- A contract some state satisfies is satisfied with less stack. -/
theorem stackMono {cs : List (String × List (BitVec 64))} {sig : Sig}
    {pre : Curry (sig.words (abi.withConsts cs).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withConsts cs).ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words (abi.withConsts cs).ptrBits) (Mem → List Nat))} {n N : Nat} (hn : n ≤ N)
    (h : ∃ s, (sig.contract (abi.withConsts cs) pre post wa N leak).pre s) :
    ∃ s, (sig.contract (abi.withConsts cs) pre post wa n leak).pre s := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  have hr : ∀ n, (abi.withConsts cs).reserved n = abi.reserved n := fun n => by cases cs <;> rfl
  simp only [Sig.contract] at hs ⊢
  split at hs
  · exact hs.elim
  · next f e =>
    obtain ⟨hw, hrd, hwr, hpw, hres, h⟩ := hs
    refine ⟨consts_wf_mono hn hw, hrd, hwr, hpw, fun r hr' a ha => ?_, h⟩
    rw [hr] at hres hr'
    exact reserved_mono hn (abi_wf_iff.mp (consts_abi hw)).1 (fun r hr => hres r hr a ha) r hr'

/-! ## The state -/

/-- The values of the arguments: that of pointer `i` is `2²⁴ (i + 1)`, those of
the integers are `ints` (an entry for each argument word, that of a pointer unused). -/
def satVals (sig : Sig) (ints : List Nat) : List (BitVec 64) :=
  (sig.words abi.ptrBits).zipIdx.map fun (w, i) => match w with
    | .addr => BitVec.ofNat 64 (2 ^ 24 * (i + 1))
    | _ => BitVec.ofNat 64 (ints.getD i 0)

/-- The registers of the arguments `l`, with their values. -/
def satRegs (l : List (Loc × BitVec 64)) : List (Reg × BitVec 32) :=
  l.flatMap fun
    | (.reg r, v) => [(r, v.setWidth 32)]
    | (.pair lo hi, v) => [(lo, v.setWidth 32), (hi, (v >>> 32).setWidth 32)]
    | (.stack .., _) => []

/-- The stack slots of the arguments `l`, with their values. -/
def satStack (l : List (Loc × BitVec 64)) : List (Nat × BitVec 32) :=
  l.flatMap fun
    | (.stack off 64, v) => [(off / 4, v.setWidth 32), (off / 4 + 1, (v >>> 32).setWidth 32)]
    | (.stack off _, v) => [(off / 4, v.setWidth 32)]
    | _ => []

/-- The arguments' places, with their values. -/
def satPlaces (sig : Sig) (ints : List Nat) : List (Loc × BitVec 64) := (locs sig).zip (satVals sig ints)

/-- The words of the argument area. -/
def satSlots (sig : Sig) (ints : List Nat) : List (BitVec 32) :=
  (List.range (nsaa sig / 4)).map fun i => ((satStack (satPlaces sig ints)).lookup i).getD 0

/-- The address of table `i` in `tablesMem`. -/
def tableAt (i : Nat) : Addr := BitVec.ofNat 64 (2 ^ 31 + 2 ^ 28 + 2 ^ 20 * i)

/-- A memory that holds the tables `cs`, from number `i`, each at its
`tableAt`, and zeros elsewhere. -/
def tablesMem : Nat → List (String × List (BitVec 64)) → Mem
  | _, [] => fun _ => 0
  | i, c :: cs => fun a => if (a - tableAt i).toNat < 8 * c.2.length then constMem (tableAt i) c.2 a
    else tablesMem (i + 1) cs a

/-- The addresses `tablesMem` has the tables at. -/
def tablesSym : Nat → List (String × List (BitVec 64)) → String → BitVec 32
  | _, [] => fun _ => 0
  | i, c :: cs => fun n => if n = c.1 then (tableAt i).setWidth 32 else tablesSym (i + 1) cs n

/-- What `sat_of` needs of the tables, which it evaluates. -/
def tablesOk (cs : List (String × List (BitVec 64))) : Bool :=
  decide (cs.map (·.1)).Nodup && cs.all (fun c => decide (c.2.length < 2 ^ 17)) && decide (cs.length < 2 ^ 6)

/-- `tablesOk` of two tables, from their lengths: the kernel takes seconds to count the words of a large one. -/
theorem tablesOk_two {n n' : String} {w w' : List (BitVec 64)} (hn : n ≠ n') {l l' : Nat} (hw : w.length = l) (hw' : w'.length = l')
    (hl : decide (l < 2 ^ 17 ∧ l' < 2 ^ 17) = true) : tablesOk [(n, w), (n', w')] = true := by
  obtain ⟨h, h'⟩ := of_decide_eq_true hl
  simp only [tablesOk, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hn, hw ▸ h, hw' ▸ h'⟩, by decide⟩

/-- `tablesOk` of a table, from its length. -/
theorem tablesOk_one {n : String} {w : List (BitVec 64)} {l : Nat} (hw : w.length = l) (hl : decide (l < 2 ^ 17) = true) :
    tablesOk [(n, w)] = true := by
  simp only [tablesOk, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, true_and]
  exact ⟨hw ▸ of_decide_eq_true hl, by decide⟩

theorem tableAt_toNat {i : Nat} (h : i < 2 ^ 6) : (tableAt i).toNat = 2 ^ 31 + 2 ^ 28 + 2 ^ 20 * i := by
  rw [tableAt, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [h])

theorem tableAt_setWidth {i : Nat} (h : i < 2 ^ 6) : ((tableAt i).setWidth 32).setWidth 64 = tableAt i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, tableAt_toNat h]
  omega_using [h]

/-- A table's address: one of those from `i` on. -/
theorem tablesSym_eq : ∀ (i : Nat) (cs : List (String × List (BitVec 64))) (c), i + cs.length < 2 ^ 6 → c ∈ cs →
    ∃ j, i ≤ j ∧ j < i + cs.length ∧ (tablesSym i cs c.1).setWidth 64 = tableAt j
  | i, d :: cs, c, hi, hc => by
    rw [List.length_cons] at hi
    by_cases h : c.1 = d.1
    · exact ⟨i, Nat.le_refl _, by simp, by simp only [tablesSym, h, ite_true]; exact tableAt_setWidth (by omega_using [hi])⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl h
      · obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c (by omega_using [hi]) hc
        exact ⟨j, by omega_using [h₁], by rw [List.length_cons]; omega_using [h₂],
          by simp only [tablesSym, h, ite_false, h₃]⟩

theorem tablesMem_held : ∀ (i : Nat) (cs : List (String × List (BitVec 64))), i + cs.length < 2 ^ 6 →
    (∀ c ∈ cs, c.2.length < 2 ^ 17) → (cs.map (·.1)).Nodup →
    Abi.constsHeld (tablesMem i cs) (fun n => (tablesSym i cs n).setWidth 64) cs
  | i, [], _, _, _ => fun _ h => by cases h
  | i, d :: cs, hi, hl, hn => by
    rw [List.length_cons] at hi
    have hd := hl d (List.mem_cons_self ..)
    have hai := tableAt_toNat (i := i) (by omega_using [hi])
    rw [List.map_cons, List.nodup_cons] at hn
    intro c hc k hk
    show (tablesMem i (d :: cs)).readW ((tablesSym i (d :: cs) c.1).setWidth 64 + _) 64 = _
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [show (tablesSym i (c :: cs) c.1).setWidth 64 = tableAt i by
        simp only [tablesSym, ite_true]; exact tableAt_setWidth (by omega_using [hi])]
      rw [← constMem_held (tableAt i) c.2 (by omega_using [hd]) k hk]
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun j hj => ?_)
      simp only [tablesMem]
      refine ite_eq_left ?_
      bv_omega
    · have hne : c.1 ≠ d.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hc')
      have hs : tablesSym i (d :: cs) c.1 = tablesSym (i + 1) cs c.1 := by simp only [tablesSym, hne, ite_false]
      rw [hs, ← tablesMem_held (i + 1) cs (by omega_using [hi]) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        hn.2 c hc' k hk]
      obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c (by omega_using [hi]) hc'
      have haj := tableAt_toNat (i := j) (by omega_using [h₂, hi])
      have hc₂ := hl c (List.mem_cons_of_mem _ hc')
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun x hx => ?_)
      simp only [tablesMem]
      refine ite_eq_right ?_
      rw [h₃]
      have hge : 2 ^ 20 * (i + 1) ≤ 2 ^ 20 * j := Nat.mul_le_mul_left _ h₁
      generalize 2 ^ 20 * j = J at haj hge
      rw [Nat.mul_add] at hge
      generalize 2 ^ 20 * i = I at hai hge
      bv_omega

/-- The memory with the argument slots `l` above `sp` (`2³¹`), and the tables `cs`. -/
def satMem (l : List (BitVec 32)) (cs : List (String × List (BitVec 64))) : Mem := fun a =>
  let d := (a - BitVec.ofNat 64 (2 ^ 31)).toNat
  if d < 4 * l.length then (l.getD (d / 4) 0).extractLsb' (8 * (d % 4)) 8 else tablesMem 0 cs a

/-- The state, without the regions of the tables `cs`. -/
def satOf (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64))) : State :=
  let bufs := Sig.bufs sig.params (satVals sig ints)
  let l := satSlots sig ints
  let args : List Region := if l.length = 0 then [] else [⟨BitVec.ofNat 64 (2 ^ 31), 4 * l.length⟩]
  { gpr := fun r => ((satRegs (satPlaces sig ints)).lookup r).getD 0
    sp := BitVec.ofNat 32 (2 ^ 31)
    n := false, z := false, c := false, v := false
    mem := satMem l cs
    rd := (bufs.filter (!·.2)).map (·.1) ++ Sig.lists abi.ptrBits (satMem l cs) sig.params (satVals sig ints) ++ args
    wr := (bufs.filter (·.2)).map (·.1)
    syms := tablesSym 0 cs }

/-- What the kernel evaluates of the state: that its memory holds the arguments
(`armArgs`), that there are few of them, and `Sig.check`. -/
def satCheck (sig : Sig) (ints : List Nat) (wa : Bool) (cs : List (String × List (BitVec 64))) : Bool :=
  decide (armArgs sig (satOf sig ints cs) = satVals sig ints) && decide (nsaa sig ≤ 2 ^ 12) &&
    Sig.check abi sig wa (2 ^ 20) (satOf sig ints cs)

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
  {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

theorem sat_abi (ints : List Nat) (cs : List (String × List (BitVec 64)))
    (hp : Curry.apply (sig.words abi.ptrBits) pre (satVals sig ints) (satMem (satSlots sig ints) cs))
    (hc : satCheck sig ints wa cs = true) :
    (sig.contract abi pre post wa (2 ^ 20) leak).pre (satOf sig ints cs) := by
  simp only [satCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hv, hsl⟩, hc⟩ := hc
  refine Sig.contract_pre_of_check hc ?_
  have ha : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some (armArgs sig) := args_arm sig
  simp only [Sig.wfPre, ha]
  refine ⟨abi_wf_iff.mpr ⟨by show 2 ^ 20 ≤ (BitVec.ofNat 32 (2 ^ 31)).toNat; decide, ?_⟩, by rw [hv]; exact hp⟩
  show (BitVec.ofNat 32 (2 ^ 31)).toNat + nsaa sig ≤ _
  rw [show (BitVec.ofNat 32 (2 ^ 31)).toNat = 2 ^ 31 from by decide]
  omega_using [hsl]

/-- A contract is satisfiable with any stack up to a megabyte if the kernel
finds that `satOf` satisfies its fixed part (`satCheck`), and it satisfies
the further precondition. -/
theorem sat_args (ints : List Nat) (hs : stack ≤ 2 ^ 20)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (satVals sig ints) (satMem (satSlots sig ints) []))
    (hc : satCheck sig ints wa [] = true) : ∃ s, (sig.contract abi pre post wa stack leak).pre s :=
  stackMono (cs := []) hs ⟨_, sat_abi ints [] hp hc⟩

/-- `sat_args` of a contract with tables of constants. -/
theorem sat_consts (ints : List Nat) {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    (hs : stack ≤ 2 ^ 20)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (satVals sig ints) (satMem (satSlots sig ints) (c₀ :: cs)))
    (hc : satCheck sig ints wa (c₀ :: cs) = true)
    (hb : (satOf sig ints (c₀ :: cs)).wr.all (fun r => decide (r.base.toNat + r.len ≤ 2 ^ 31 + 2 ^ 28)) = true)
    (ht : tablesOk (c₀ :: cs) = true) :
    ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pre s := by
  refine stackMono (N := 2 ^ 20) hs ?_
  have hbase := sat_abi (post := post) (leak := leak) ints (c₀ :: cs) hp hc
  simp only [satCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hsl : (satSlots sig ints).length ≤ 2 ^ 10 := by
    rw [satSlots, List.length_map, List.length_range]; have := hc.1.2; omega_using [this]
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht hb
  obtain ⟨⟨hn, hlen⟩, hcs⟩ := ht
  have hrL : (Abi.constRegions (fun n => (tablesSym 0 (c₀ :: cs) n).setWidth 64) (c₀ :: cs)).length = (c₀ :: cs).length := by
    simp [Abi.constRegions]
  have hsp : (satOf sig ints (c₀ :: cs)).sp = BitVec.ofNat 32 (2 ^ 31) := rfl
  refine ⟨(satOf sig ints (c₀ :: cs)).withRegions
      ((satOf sig ints (c₀ :: cs)).rd ++ Abi.constRegions (fun n => (tablesSym 0 (c₀ :: cs) n).setWidth 64) (c₀ :: cs))
      (satOf sig ints (c₀ :: cs)).wr,
    pre_consts.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have e : stripConsts (c₀ :: cs) ((satOf sig ints (c₀ :: cs)).withRegions
        ((satOf sig ints (c₀ :: cs)).rd ++ Abi.constRegions (fun n => (tablesSym 0 (c₀ :: cs) n).setWidth 64) (c₀ :: cs))
        (satOf sig ints (c₀ :: cs)).wr) = satOf sig ints (c₀ :: cs) := by
      simp only [stripConsts, State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.take_left']
    rw [e]; exact hbase
  · simp only [State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.drop_left']
    rfl
  · intro t ht i hi
    rw [← tablesMem_held 0 (c₀ :: cs) (by omega_using [hcs]) hlen hn t ht i hi]
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ t (by omega_using [hcs]) ht
    have ha := tableAt_toNat (i := j) (by omega_using [h₂, hcs])
    have hl := hlen t ht
    refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun x hx => ?_)
    show satMem _ _ ((tablesSym 0 (c₀ :: cs) t.1).setWidth 64 + _ + _) = tablesMem 0 _ ((tablesSym 0 (c₀ :: cs) t.1).setWidth 64 + _ + _)
    rw [h₃]
    simp only [satMem]
    refine ite_eq_right ?_
    have hj : j < 2 ^ 6 := by omega_using [h₂, hcs]
    bv_omega
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c (by omega_using [hcs]) hc'
    have ha := tableAt_toNat (i := j) (by omega_using [h₂, hcs])
    have hl := hlen c hc'
    have hj : j < 2 ^ 6 := by omega_using [h₂, hcs]
    change ((tablesSym 0 (c₀ :: cs) c.1).setWidth 64).toNat + _ ≤ 2 ^ 32 ∧ _
    simp only [State.withRegions]
    change _ ∧ (∀ r ∈ _, (⟨(tablesSym 0 (c₀ :: cs) c.1).setWidth 64, _⟩ : Region).Disjoint r) ∧
      ∀ r ∈ _, (⟨(tablesSym 0 (c₀ :: cs) c.1).setWidth 64, _⟩ : Region).Disjoint r
    rw [h₃]
    refine ⟨by omega_using [ha, hl, hj], fun r hr x hx hx' => ?_, fun r hr x hx hx' => ?_⟩
    · have := hb r hr
      simp only [Region.Contains] at hx hx'
      bv_omega
    · have hr : r ∈ abi.reserved (2 ^ 20) (satOf sig ints (c₀ :: cs)) := hr
      have hr := (reserved_mem hr).2 (by rw [hsp]; decide)
      rw [hsp] at hr
      subst hr
      rw [belowA, show State.addr (BitVec.ofNat 32 (2 ^ 31) - BitVec.ofNat 32 (2 ^ 20)) = BitVec.ofNat 64 (2 ^ 31 - 2 ^ 20) by decide] at hx'
      simp only [Region.Contains] at hx hx'
      bv_omega
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c (by omega_using [hcs]) hc'
    change ((tablesSym 0 (c₀ :: cs) c.1).setWidth 64).toNat % 64 = 0
    rw [h₃, tableAt_toNat (by omega_using [h₂, hcs])]
    omega_using []

end

end VG.Arm.Rec
