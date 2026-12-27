module

public import VerifiedGarbage.Proof.Sha3.Forms
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Impl.Sha3.PPC64LE.X2
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce

/-!
# Keccak-f[1600] on two states on PPC64LE: a round's code computes the round

As on AArch64 (`Proof/Sha3/AArch64/Eval.lean`, `Rounds.lean`): `evalX` runs
a block of vector-scalar instructions over the forms of `Forms.lean`, a form
of the input lanes in every vector-scalar register (`VSR`) it knows, or a
rotation count in both its doublewords (`Val.rot`): the count `vspltisw`
splats, or that `lxvd2xTbl` loads from a static whose address and offset the
evaluator is told are in their registers (`Cfg`). `runX` says that the
machine runs the block and that its registers hold those forms of the
lanes they held, doubleword `q` of each those of state `q`.

The kernel then evaluates the round's code (`Impl.Sha3.PPC64LE.X2.core`,
θ, ρ, π and χ) from the lanes in their registers (`home`), and checks that it
leaves there the forms of the round (`Forms.chiForm`): `core_ok`.
-/

-- separate module: the kernel's evaluation of the round, which the permutation's proof only uses

@[expose] public section

namespace VG.Proof.Sha3.PPC64LE.X2

open VG VG.PPC64LE VG.Proof.Sha3.Forms
open VG.Impl.Sha3.PPC64LE.X2

/-! ## The evaluator -/

/-- What a register holds: a form of the lanes, or a rotation count. -/
inductive Val where
  | form (f : Form)
  | rot (k : Nat)
  deriving DecidableEq

/-- What each register holds, by its number (`VSR.index`). -/
abbrev File := List (Option Val)

def get (e : File) (x : VSR) : Option Val := e.getD x.index none
def set (e : File) (x : VSR) (v : Val) : File := e.set x.index (some v)

/-- The statics' addresses, and the offsets, the registers hold. -/
structure Cfg where
  bases : List (Reg × String)
  offs : List (Reg × Nat)

/-- A logical instruction: XOR and AND-with-complement of forms, and the
OR of a register with itself, a move. -/
def logic (e : File) (op : VLogic) (d n m : VSR) : Option File :=
  match op with
  | .xor =>
    match get e n, get e m with
    | some (.form a), some (.form b) => some (set e d (.form (a.xor b)))
    | _, _ => none
  | .andc =>
    match get e n, get e m with
    | some (.form a), some (.form b) => (a.bic b).map fun f => set e d (.form f)
    | _, _ => none
  | .or => if n = m then (get e n).map (set e d) else none
  | .and => none

/-- The rotation count a table's two words give, if the same. -/
def tblRot (ws : List (BitVec 64)) (o : Nat) : Option Nat :=
  if o < 2 ^ 16 ∧ o % 8 = 0 ∧ o / 8 + 2 ≤ ws.length ∧
      (ws.getD (o / 8) 0).toNat % 64 = (ws.getD (o / 8 + 1) 0).toNat % 64 then
    some ((ws.getD (o / 8) 0).toNat % 64)
  else none

/-- The instruction's effect on what the registers hold. -/
def step (c : Cfg) (e : File) : Instr → Option File
  | .xxlogic op d n m => logic e op d n m
  | .vop (.logic op d n m) => logic e op (.v d) (.v n) (.v m)
  | .vop (.rld d n m) =>
    match get e (.v n), get e (.v m) with
    | some (.form f), some (.rot k) => some (set e (.v d) (.form (f.rot k)))
    | _, _ => none
  | .vop (.splatImm w d sim) => if w = true ∧ sim = 1 then some (set e (.v d) (.rot 1)) else none
  | .lxvd2xTbl d a b name ws =>
    if a ≠ .r0 ∧ (a, name) ∈ c.bases then
      match c.offs.lookup b with
      | some o => (tblRot ws o).map fun k => set e (.v d) (.rot k)
      | none => none
    else none
  | _ => none

def evalX (c : Cfg) : List Instr → File → Option File
  | [], e => some e
  | i :: is, e => match step c e i with | some e' => evalX c is e' | none => none

/-! ## Soundness -/

/-- What the value `v` says of a register. -/
def Holds (env : Nat → Nat → BitVec 64) : Val → BitVec 128 → Prop
  | .form f, x => ∀ q < 2, Is (env q) f (vdword x q)
  | .rot k, x => ∀ q < 2, (vdword x q).toNat % 64 = k

def Rel (env : Nat → Nat → BitVec 64) (e : File) (s : State) : Prop :=
  ∀ x v, get e x = some v → Holds env v (s.readX x)

/-- The registers hold what `c` says. -/
def CfgOk (c : Cfg) (s : State) : Prop :=
  (∀ p ∈ c.bases, s.gpr p.1 = s.syms p.2) ∧ ∀ b o, c.offs.lookup b = some o → s.gpr b = BitVec.ofNat 64 o

/-- Only vector-scalar registers differ. -/
def OnlyX (s s' : State) : Prop := ∃ v f, s' = { s with vpr := v, fsr := f }

theorem OnlyX.refl (s : State) : OnlyX s s := ⟨s.vpr, s.fsr, rfl⟩

theorem OnlyX.trans {s t u : State} : OnlyX s t → OnlyX t u → OnlyX s u := by
  rintro ⟨v, f, rfl⟩ ⟨w, g, rfl⟩; exact ⟨w, g, rfl⟩

theorem OnlyX.writeX (s : State) (d : VSR) (x : BitVec 128) : OnlyX s (s.writeX d x) := by
  cases d
  · exact ⟨s.vpr, _, rfl⟩
  · exact ⟨_, s.fsr, rfl⟩

theorem CfgOk.only {c : Cfg} {s s' : State} (h : CfgOk c s) (o : OnlyX s s') : CfgOk c s' := by
  obtain ⟨v, f, rfl⟩ := o; exact h

/-- The register numbered `j`. -/
def ofIndex (j : Nat) : VSR := if j < 32 then .f (FReg.ofNat j) else .v (VReg.ofNat (j - 32))

theorem ofIndex_index : ∀ x : VSR, ofIndex x.index = x := by
  intro x; cases x <;> rename_i r <;> cases r <;> rfl

theorem index_inj {x y : VSR} (h : x.index = y.index) : x = y := by
  rw [← ofIndex_index x, h, ofIndex_index]

theorem readX_writeX (s : State) (d x : VSR) (v : BitVec 128) :
    (s.writeX d v).readX x = if x = d then v else s.readX x := by
  cases d <;> cases x <;> simp [State.writeX, State.readX, State.writeV]

theorem getD_set (e : File) (i j : Nat) (x : Option Val) :
    (e.set i x).getD j none = if i = j ∧ i < e.length then x else e.getD j none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < e.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem Rel.set {env : Nat → Nat → BitVec 64} {e : File} {s : State} (h : Rel env e s) {d : VSR} {v : Val}
    {x : BitVec 128} (hx : Holds env v x) : Rel env (X2.set e d v) (s.writeX d x) := by
  intro y w hw
  simp only [get, X2.set, getD_set] at hw
  rw [readX_writeX]
  split at hw
  · rename_i hd
    obtain rfl := index_inj hd.1.symm
    cases hw
    simp only [ite_true]; exact hx
  · rename_i hd
    by_cases hy : y = d
    · subst hy
      simp only [true_and, Nat.not_lt] at hd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hd] at hw; cases hw
    · simp only [hy, ite_false]; exact h y w hw

theorem vdword_xor (a b : BitVec 128) (q : Nat) : vdword (a ^^^ b) q = vdword a q ^^^ vdword b q := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vdword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]

theorem vdword_andc (a b : BitVec 128) {q : Nat} (hq : q < 2) :
    vdword (a &&& ~~~b) q = vdword a q &&& ~~~vdword b q := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vdword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true,
    Bool.true_and, show 64 * (1 - q) + j < 128 by omega]

theorem vdword_append0 (x y : BitVec 64) : vdword (x ++ y) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vdword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  split
  · omega
  · congr 1; omega

theorem vdword_append1 (x y : BitVec 64) : vdword (x ++ y) 1 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vdword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  split
  · congr 1; omega
  · omega

theorem splat1 : ∀ q < 2, (vdword (ofVWords fun _ => BitVec.ofInt 32 1) q).toNat % 64 = 1 := by decide

/-- What a logical instruction computes. -/
def lres (s : State) (op : VLogic) (n m : VSR) : BitVec 128 :=
  match op with
  | .and => s.readX n &&& s.readX m | .or => s.readX n ||| s.readX m
  | .xor => s.readX n ^^^ s.readX m | .andc => s.readX n &&& ~~~s.readX m

theorem exec_xx (s : State) (op : VLogic) (d n m : VSR) :
    exec (.xxlogic op d n m) s = some (s.writeX d (lres s op n m)) := by
  cases op <;> rfl

theorem exec_vlogic (s : State) (op : VLogic) (d n m : VReg) :
    exec (.vop (.logic op d n m)) s = some (s.writeX (.v d) (lres s op (.v n) (.v m))) := by
  cases op <;> rfl

theorem logic_ok {env : Nat → Nat → BitVec 64} {e e' : File} {s : State} (hr : Rel env e s) {op : VLogic}
    {d n m : VSR} (h : logic e op d n m = some e') : Rel env e' (s.writeX d (lres s op n m)) := by
  cases op with
  | and => simp only [logic, reduceCtorEq] at h
  | xor =>
    rcases ha : get e n with _ | (a | _) <;> rcases hb : get e m with _ | (b | _) <;>
      simp only [logic, ha, hb, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact hr.set fun q hq => by rw [lres, vdword_xor]; exact (hr _ _ ha q hq).xor (hr _ _ hb q hq)
  | andc =>
    rcases ha : get e n with _ | (a | _) <;> rcases hb : get e m with _ | (b | _) <;>
      simp only [logic, ha, hb, reduceCtorEq] at h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hr.set fun q hq => by rw [lres, vdword_andc _ _ hq]; exact (hr _ _ ha q hq).bic (hr _ _ hb q hq) ht
  | or =>
    simp only [logic] at h
    split at h
    · rename_i hnm
      subst hnm
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [lres, BitVec.or_self]
      exact hr.set (hr _ _ hv)
    · cases h

theorem step_ok {env : Nat → Nat → BitVec 64} {c : Cfg} {e e' : File} {s : State} (hr : Rel env e s)
    (hc : CfgOk c s) {i : Instr} (h : step c e i = some e') :
    ∃ s', exec i s = some s' ∧ Rel env e' s' ∧ OnlyX s s' := by
  unfold step at h
  split at h
  · exact ⟨_, exec_xx .., logic_ok hr h, .writeX ..⟩
  · exact ⟨_, exec_vlogic .., logic_ok hr h, .writeX ..⟩
  · rename_i d n m
    rcases hf : get e (.v n) with _ | (f | _) <;> rcases hk : get e (.v m) with _ | (_ | k) <;>
      simp only [hf, hk, reduceCtorEq, Option.some.injEq] at h
    subst h
    refine ⟨s.writeX (.v d) ((vdword (s.vpr n) 0).rotateLeft ((vdword (s.vpr m) 0).toNat % 64) ++
      (vdword (s.vpr n) 1).rotateLeft ((vdword (s.vpr m) 1).toNat % 64)), rfl,
      hr.set (d := .v d) fun q hq => ?_, .writeX ..⟩
    have hk0 := hr _ _ hk 0 (by decide)
    have hk1 := hr _ _ hk 1 (by decide)
    change (vdword (s.vpr m) 0).toNat % 64 = k at hk0
    change (vdword (s.vpr m) 1).toNat % 64 = k at hk1
    have hk64 : k < 64 := by rw [← hk0]; exact Nat.mod_lt _ (by decide)
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [vdword_append0, hk0]; exact (hr _ _ hf 0 hq).rot hk64
    · rw [vdword_append1, hk1]; exact (hr _ _ hf 1 hq).rot hk64
  · rename_i w d sim
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      cases h
      exact ⟨s.writeX (.v d) (ofVWords fun _ => BitVec.ofInt 32 1), rfl, hr.set (d := .v d) splat1, .writeX ..⟩
    · cases h
  · rename_i d a b name ws
    split at h
    · rename_i ha
      split at h
      · rename_i o ho
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        unfold tblRot at hk
        split at hk
        · rename_i hc'
          cases hk
          have hb := hc.2 b o ho
          have hto : (s.gpr b).toNat = o := by rw [hb, BitVec.toNat_ofNat]; omega
          refine ⟨s.writeX (.v d) (ws.getD (o / 8) 0 ++ ws.getD (o / 8 + 1) 0), ?_,
            hr.set (d := .v d) fun q hq => ?_, .writeX ..⟩
          · simp only [reduceExec, hto]
            have hcond : a ≠ Reg.r0 ∧ s.gpr a = s.syms name ∧ o % 8 = 0 ∧ o / 8 + 2 ≤ ws.length :=
              ⟨ha.1, hc.1 _ ha.2, hc'.2.1, hc'.2.2.1⟩
            split
            · rfl
            · exact absurd hcond ‹_›
          · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
            · simp only [vdword_append0]
            · simp only [vdword_append1]; exact hc'.2.2.2.symm
        · cases hk
      · cases h
    · cases h
  · cases h

theorem runX {env : Nat → Nat → BitVec 64} {c : Cfg} : ∀ (is : List Instr) {e e' : File} {s : State},
    Rel env e s → CfgOk c s → evalX c is e = some e' →
    ∃ s', runBlock isa is s = some s' ∧ Rel env e' s' ∧ OnlyX s s'
  | [], e, e', s, hr, _, h => by cases h; exact ⟨s, runBlock_nil, hr, .refl s⟩
  | i :: is, e, e', s, hr, hc, h => by
    simp only [evalX] at h
    split at h
    · rename_i e₁ h₁
      obtain ⟨s₁, x₁, r₁, o₁⟩ := step_ok hr hc h₁
      obtain ⟨s', x', r', o'⟩ := runX is r₁ (hc.only o₁) h
      exact ⟨s', by rw [runBlock_cons, x₁, runStep_some]; exact x', r', o₁.trans o'⟩
    · cases h

/-! ## The round -/

/-- Doublewords 0 and 1 of the lanes' registers hold the states `A` and `B`. -/
def Pairs (s : State) (A B : Spec.Sha3.State) : Prop :=
  ∀ i < 25, vdword (s.readX (home i)) 0 = A[i]! ∧ vdword (s.readX (home i)) 1 = B[i]!

/-- The lane whose register is number `j`, if any. -/
def place (j : Nat) : Option Nat := (List.range 25).find? fun i => (home i).index == j

/-- The lanes in their registers. -/
def start : File := (List.range 52).map fun j => (place j).map fun i => .form (.ofLane i)

/-- The rotation tables' addresses, and the offsets. -/
def cfg : Cfg := ⟨[(.r5, rotSymA), (.r6, rotSymB)], (List.range 12).map fun k => (offReg k, 16 * k)⟩

/-- The round's code computes the round. -/
def ok (is : List Instr) : Bool :=
  match evalX cfg is start with
  | some e => (List.range 25).all fun i => get e (home i) == some (.form (chiForm (i % 5) (i / 5)))
  | none => false

theorem round_ok {is : List Instr} (h : ok is = true) {s : State} {A B : Spec.Sha3.State}
    (hc : CfgOk cfg s) (hp : Pairs s A B) :
    ∃ s', runBlock isa is s = some s' ∧ Pairs s' (core A) (core B) ∧ OnlyX s s' := by
  unfold ok at h
  split at h
  · rename_i e he
    have hrel : Rel (fun q i => if q = 0 then A[i]! else B[i]!) start s := by
      intro x v hv
      simp only [get, start, List.getD_eq_getElem?_getD, List.getElem?_map] at hv
      rcases hj : (List.range 52)[x.index]? with _ | j
      · rw [hj] at hv; simp at hv
      rw [hj] at hv
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [List.getElem_range, Option.map_some, Option.getD_some, Option.map_eq_some_iff] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hm := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      have hx : home i = x := index_inj (beq_iff_eq.mp (List.find?_some (p := fun i => (home i).index == x.index) hi))
      subst hx
      intro q hq
      have hl := Is.lane (env := fun i => if q = 0 then A[i]! else B[i]!) hm
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · simp only [ite_true, (hp i hm).1] at hl ⊢; exact hl
      · simp only [Nat.one_ne_zero, ite_false, (hp i hm).2] at hl ⊢; exact hl
    obtain ⟨s', x', r', o'⟩ := runX is hrel hc he
    refine ⟨s', x', fun i hi => ?_, o'⟩
    have hv := beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    exact ⟨(r' _ _ hv 0 (by decide)).unique (chi_is A hi), (r' _ _ hv 1 (by decide)).unique (chi_is B hi)⟩
  · cases h

theorem core_ok : ok core = true := by lit_decide

end VG.Proof.Sha3.PPC64LE.X2
