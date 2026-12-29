module

public import VerifiedGarbage.Proof.Framework.X86_64.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Framed
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.Offset

-- separate module: every x86-64 family whose contract has tables of constants imports it, and `StackScratchConsts`, which all of them read, does not need its lemmas

/-! # Satisfiable contracts on x86-64, by a state that the kernel checks

`sat_regsOf` and `sat_constsOf`, as AArch64's (`Proof/Framework/AArch64/Framed.lean`): a
contract whose arguments are all in registers is satisfiable if a state of
fixed shape (`satRegsOf`: each pointer `2⁴⁰ (i + 1)`, each integer the value
given, `rsp` `2⁶³`, and the tables of constants at `2⁵⁰` on, `satTablesOf`)
meets what `Sig.check` evaluates and the contract's further precondition. The
same proof serves every stack up to a megabyte, so a function given 16 more
bytes for its frame record needs no other proof.
-/

@[expose] public section

namespace VG.X86_64

/-- `satArg` with the values `ints` for the integers. -/
def satArgOf (sig : Sig) (ints : List Nat) (i : Nat) : BitVec 64 :=
  match (sig.words abi.ptrBits)[i]? with
  | some .addr => BitVec.ofNat 64 (2 ^ 40 * (i + 1))
  | _ => BitVec.ofNat 64 (ints.getD i 0)

/-- `satRegs` with the values `ints` for the integers (an entry for each
argument word, that of a pointer unused), and the lists of slices readable. -/
def satRegsOf (sig : Sig) (ints : List Nat) : State :=
  let g : Reg → BitVec 64 := fun r => match r with
    | .rdi => satArgOf sig ints 0 | .rsi => satArgOf sig ints 1 | .rdx => satArgOf sig ints 2
    | .rcx => satArgOf sig ints 3 | .r8 => satArgOf sig ints 4 | .r9 => satArgOf sig ints 5
    | .rsp => BitVec.ofNat 64 (2 ^ 63) | _ => 0
  let vs := (argRegs.take (sig.words abi.ptrBits).length).map g
  let bufs := Sig.bufs sig.params vs
  { gpr := g, cf := none, zf := none, sf := none, of := none, mem := fun _ => 0,
    rd := (bufs.filter (!·.2)).map (·.1) ++ Sig.lists abi.ptrBits (fun _ => 0) sig.params vs,
    wr := (bufs.filter (·.2)).map (·.1) }

theorem satRegsOf_rsp (sig : Sig) (ints : List Nat) :
    ((satRegsOf sig ints).gpr .rsp).toNat = 2 ^ 63 := by
  show (BitVec.ofNat 64 (2 ^ 63)).toNat = _; decide

/-- A contract whose arguments are all in registers is satisfiable with any
stack up to a megabyte if `satRegsOf` satisfies what `Sig.check` evaluates
(at a megabyte) and its further precondition. -/
theorem sat_regsOf (ints : List Nat) {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satRegsOf sig ints) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (fun _ => 0)) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 6 := hk
    simpa [argRegs] using this
  have h : (sig.contract abi pre post wa (2 ^ 20) leak).pre (satRegsOf sig ints) := by
    refine Sig.contract_pre_of_check hc ?_
    simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
    exact ⟨by show (2 ^ 20 : Nat) ≤ ((satRegsOf sig ints).gpr .rsp).toNat; rw [satRegsOf_rsp]; decide, hp⟩
  exact ⟨_, (FrameAbi.plain).preMono hk hs h⟩

/-! ## With tables of constants -/

/-- The address of table `i` in `tablesMem`. -/
def tableAt (i : Nat) : Addr := BitVec.ofNat 64 (2 ^ 50 + 2 ^ 30 * i)

/-- A memory that holds the tables `cs`, from number `i`, each at its
`tableAt`, and zeros elsewhere. -/
def tablesMem : Nat → List (String × List (BitVec 64)) → Mem
  | _, [] => fun _ => 0
  | i, c :: cs => fun a => if (a - tableAt i).toNat < 8 * c.2.length then constMem (tableAt i) c.2 a
    else tablesMem (i + 1) cs a

/-- The addresses `tablesMem` has the tables at. -/
def tablesSym : Nat → List (String × List (BitVec 64)) → String → BitVec 64
  | _, [] => fun _ => 0
  | i, c :: cs => fun n => if n = c.1 then tableAt i else tablesSym (i + 1) cs n

/-- What `sat_constsOf` needs of the tables, which it evaluates. -/
def tablesOk (cs : List (String × List (BitVec 64))) : Bool :=
  decide (cs.map (·.1)).Nodup && cs.all (fun c => decide (c.2.length < 2 ^ 26)) && decide (cs.length < 2 ^ 10)

/-- `tablesOk` of two tables, from their lengths: the kernel takes seconds to count the words of a large one. -/
theorem tablesOk_two {n n' : String} {w w' : List (BitVec 64)} (hn : n ≠ n') {l l' : Nat} (hw : w.length = l) (hw' : w'.length = l')
    (hl : decide (l < 2 ^ 26 ∧ l' < 2 ^ 26) = true) : tablesOk [(n, w), (n', w')] = true := by
  obtain ⟨h, h'⟩ := of_decide_eq_true hl
  simp only [tablesOk, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hn, hw ▸ h, hw' ▸ h'⟩, by decide⟩

/-- `tablesOk` of three tables, from their lengths. -/
theorem tablesOk_three {n n' n'' : String} {w w' w'' : List (BitVec 64)} (hn : [n, n', n''].Nodup) {l l' l'' : Nat}
    (hw : w.length = l) (hw' : w'.length = l') (hw'' : w''.length = l'')
    (hl : decide (l < 2 ^ 26 ∧ l' < 2 ^ 26 ∧ l'' < 2 ^ 26) = true) :
    tablesOk [(n, w), (n', w'), (n'', w'')] = true := by
  subst hw hw' hw''
  have hl := of_decide_eq_true hl
  simp only [tablesOk, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hn, hl⟩, by decide⟩

/-- `tablesOk` of a table, from its length. -/
theorem tablesOk_one {n : String} {w : List (BitVec 64)} {l : Nat} (hw : w.length = l) (hl : decide (l < 2 ^ 26) = true) :
    tablesOk [(n, w)] = true := by
  simp only [tablesOk, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, true_and]
  exact ⟨hw ▸ of_decide_eq_true hl, by decide⟩

theorem tableAt_toNat {i : Nat} (h : i < 2 ^ 10) : (tableAt i).toNat = 2 ^ 50 + 2 ^ 30 * i := by
  rw [tableAt, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [h])

/-- A table's address: one of those from `i` on. -/
theorem tablesSym_eq : ∀ (i : Nat) (cs : List (String × List (BitVec 64))) (c), c ∈ cs →
    ∃ j, i ≤ j ∧ j < i + cs.length ∧ tablesSym i cs c.1 = tableAt j
  | i, d :: cs, c, hc => by
    by_cases h : c.1 = d.1
    · exact ⟨i, Nat.le_refl _, by simp, by simp [tablesSym, h]⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl h
      · obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc
        exact ⟨j, by omega_using [h₁], by rw [List.length_cons]; omega_using [h₂],
          by simp only [tablesSym, h, ite_false, h₃]⟩

theorem tablesMem_held : ∀ (i : Nat) (cs : List (String × List (BitVec 64))), i + cs.length < 2 ^ 10 →
    (∀ c ∈ cs, c.2.length < 2 ^ 26) → (cs.map (·.1)).Nodup →
    Abi.constsHeld (tablesMem i cs) (tablesSym i cs) cs
  | i, [], _, _, _ => fun _ h => by cases h
  | i, d :: cs, hi, hl, hn => by
    rw [List.length_cons] at hi
    have hd := hl d (List.mem_cons_self ..)
    have hai := tableAt_toNat (i := i) (by omega_using [hi])
    rw [List.map_cons, List.nodup_cons] at hn
    intro c hc k hk
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [show tablesSym i (c :: cs) c.1 = tableAt i by simp [tablesSym]]
      rw [← constMem_held (tableAt i) c.2 (by omega_using [hd]) k hk]
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun j hj => ?_)
      simp only [tablesMem]
      refine ite_eq_left ?_
      bv_omega
    · have hne : c.1 ≠ d.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hc')
      have hs : tablesSym i (d :: cs) c.1 = tablesSym (i + 1) cs c.1 := by simp only [tablesSym, hne, ite_false]
      rw [hs, ← tablesMem_held (i + 1) cs (by omega_using [hi]) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        hn.2 c hc' k hk]
      obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc'
      have haj := tableAt_toNat (i := j) (by omega_using [h₂, hi])
      have hc₂ := hl c (List.mem_cons_of_mem _ hc')
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun x hx => ?_)
      simp only [tablesMem]
      refine ite_eq_right ?_
      rw [h₃]
      have hge : 2 ^ 30 * (i + 1) ≤ 2 ^ 30 * j := Nat.mul_le_mul_left _ h₁
      generalize 2 ^ 30 * j = J at haj hge
      rw [Nat.mul_add] at hge
      generalize 2 ^ 30 * i = I at hai hge
      bv_omega

/-- `satRegsOf` with a memory that holds the tables `cs`, which it may not
read. -/
def satTablesOf (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64))) : State :=
  { satRegsOf sig ints with syms := tablesSym 0 cs, mem := tablesMem 0 cs }

/-- `sat_regsOf` of a contract with tables of constants. -/
theorem sat_constsOf (ints : List Nat) {sig : Sig} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satTablesOf sig ints (c₀ :: cs)) = true)
    (hb : (satRegsOf sig ints).wr.all (fun r => decide (r.base.toNat + r.len ≤ 2 ^ 50)) = true)
    (ht : tablesOk (c₀ :: cs) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (tablesMem 0 (c₀ :: cs))) :
    ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pre s := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 6 := hk
    simpa [argRegs] using this
  have hbase : (sig.contract abi pre post wa (2 ^ 20) leak).pre (satTablesOf sig ints (c₀ :: cs)) := by
    refine Sig.contract_pre_of_check hc ?_
    simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
    exact ⟨by show (2 ^ 20 : Nat) ≤ (BitVec.ofNat 64 (2 ^ 63)).toNat; decide, hp⟩
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht hb
  obtain ⟨⟨hn, hlen⟩, hcs⟩ := ht
  have hrL : (Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)).length = (c₀ :: cs).length := by
    simp [Abi.constRegions]
  have hsp : ((satTablesOf sig ints (c₀ :: cs)).gpr .rsp) = BitVec.ofNat 64 (2 ^ 63) := rfl
  refine ⟨(satTablesOf sig ints (c₀ :: cs)).withRegions
      ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr,
    (FrameAbi.consts (c₀ :: cs)).preMono hk hs (pre_consts.mpr ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
  · have e : stripConsts (c₀ :: cs) ((satTablesOf sig ints (c₀ :: cs)).withRegions
        ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr) =
        satTablesOf sig ints (c₀ :: cs) := by
      simp only [stripConsts, State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.take_left']
      rfl
    rw [e]; exact hbase
  · simp only [State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.drop_left']
    rfl
  · exact tablesMem_held 0 _ (by omega_using [hcs]) hlen hn
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    have ha := tableAt_toNat (i := j) (by omega_using [h₂, hcs])
    have hl := hlen c hc'
    have hj : j < 2 ^ 10 := by omega_using [h₂, hcs]
    change (tablesSym 0 (c₀ :: cs) c.1).toNat + _ ≤ _ ∧ _
    simp only [satTablesOf, State.withRegions, h₃]
    refine ⟨by show _ ≤ 2 ^ 64; omega_using [ha, hl, hj], fun r hr x hx hx' => ?_, fun r hr x hx hx' => ?_⟩
    · have := hb r hr
      simp only [Region.Contains] at hx hx'
      bv_omega
    · have e : r = ⟨BitVec.ofNat 64 (2 ^ 63), 8⟩ ∨
          r = ⟨BitVec.ofNat 64 (2 ^ 63) - BitVec.ofNat 64 (2 ^ 20), 2 ^ 20⟩ := by
        have : r ∈ abi.reserved (2 ^ 20) (satTablesOf sig ints (c₀ :: cs)) := hr
        simp only [abi, hsp, stackBelow_pos _ (show 0 < 2 ^ 20 by decide)] at this
        rcases List.mem_cons.mp this with h | h
        · exact .inl h
        · exact .inr (List.mem_singleton.mp h)
      rcases e with rfl | rfl <;> simp only [Region.Contains] at hx hx' <;> bv_omega
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    change (tablesSym 0 (c₀ :: cs) c.1).toNat % 64 = 0
    rw [h₃, tableAt_toNat (by omega_using [h₂, hcs])]
    omega_using []

end VG.X86_64
