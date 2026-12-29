module

public import VerifiedGarbage.Proof.Sha3.X86_64.Permute
public import VerifiedGarbage.Impl.Sha3.X86_64.Bmi
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha3.ComplLit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
meta import VerifiedGarbage.Proof.Sha3.X86_64.Permute
meta import VerifiedGarbage.Impl.Sha3.X86_64.Bmi
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Sha3.ComplLit

/-!
# Keccak-f[1600] on x86-64 with BMI1 and BMI2

The two rounds of an iteration are checked together, by evaluating their
code over the ANF domain (`Bitslice.Anf`, with `Straight.eval`), whatever
the order of their instructions. The lanes of the state before the first
round, between the two and after the second are atoms `32 r + i` for `r` of
0, 1 and 2, and the round constants atoms `32 r + 25`. A value that is a
lane of a round's output, as a polynomial in the lanes of its input, is
renamed to the atom of that lane when an XOR gives it (`rename`), so that
polynomials never grow past one round.

(An atom stands for a lane as `Proof/Sha3/Compl.lean` has it, complemented
if it is one of `complLanes`, whose polynomials of a round `specP` are used
here; the code keeps no lane complemented.)
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Bmi

open VG VG.X86_64 VG.X86_64.Straight VG.Bitslice VG.Bitslice.Anf VG.Impl.Sha3.X86_64.Bmi
open VG.Impl.Sha3.X86_64 hiding iota body permute
open VG.Proof.Sha3.Compl (sA sC sOut msk eval_sA eval_sC eval_sOut)
open VG.Spec.Sha3 (stateAt keccakF rnd RC)

/-! ## The domain -/

/-- `p` with atom `32 r + i` for atom `i`. -/
def at' (r : Nat) (p : Poly) : Poly :=
  ⟨p.lin.map (· + 2048 * r), p.c, p.nl.map (·.map (·.map (· + 2048 * r)))⟩

/-- Lane `i` before round `r` of the iteration. -/
def inP (r i : Nat) : Poly := at' r (sA i)

/-- Lane `i` of the output of round `r`, in the lanes before it. -/
def outP (r i : Nat) : Poly := at' r (sOut (i % 5) (i / 5))

/-- Column parity `x` before round `r`. -/
def colP (r x : Nat) : Poly := at' r (sC x)

/-- A lane of a round's output is renamed. -/
def rename (p : Poly) : Poly :=
  if p.nl.isEmpty then p else
  match (List.range 25).find? fun i => p == outP 0 i with
  | some i => inP 1 i
  | none => match (List.range 25).find? fun i => p == outP 1 i with
    | some i => inP 2 i
    | none => p

/-- The ANF domain, with `rename` after every XOR. -/
noncomputable def dom : Dom Poly 64 := { anf with xor := fun a b => seqP (rename (pxor a b)) }

section
variable (A : Nat → KState) (rc : Nat → Lane)

/-- What the atoms are: `A r` is the state before round `r`. -/
def atoms (a : Nat) : Lane :=
  if h : a % 32 < 25 then (A (a / 32))[a % 32] ^^^ msk (a % 32) else rc (a / 32)

theorem key_at (V : Nat → Lane) (r k : Nat) : key V (k + 2048 * r) = key (fun i => V (i + 32 * r)) k := by
  simp only [key, show (k + 2048 * r) / 64 = k / 64 + 32 * r by omega_using [],
    show (k + 2048 * r) % 64 = k % 64 by omega_using []]

theorem lin_at (V : Nat → Lane) (r : Nat) (l : List Nat) :
    lin V (l.map (· + 2048 * r)) = lin (fun i => V (i + 32 * r)) l := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [lin, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, key_at]

theorem mono_at (V : Nat → Lane) (r : Nat) (m : List (List Nat)) :
    mono V (m.map (·.map (· + 2048 * r))) = mono (fun i => V (i + 32 * r)) m := by
  induction m with
  | nil => rfl
  | cons a m ih => simp only [mono, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, lin_at]

theorem monos_at (V : Nat → Lane) (r : Nat) (ns : List (List (List Nat))) :
    monos V (ns.map (·.map (·.map (· + 2048 * r)))) = monos (fun i => V (i + 32 * r)) ns := by
  induction ns with
  | nil => simp only [monos, List.map_nil, List.foldr_nil]
  | cons a m ih => simp only [monos, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, mono_at]

theorem eval_at (V : Nat → Lane) (r : Nat) (p : Poly) :
    Anf.eval V (at' r p) = Anf.eval (fun i => V (i + 32 * r)) p := by
  simp only [Anf.eval, at', lin_at, monos_at]

theorem atoms_lane (r : Nat) : ∀ i (hi : i < 25), atoms A rc (i + 32 * r) = (A r)[i] ^^^ msk i := fun i hi => by
  have h1 : (i + 32 * r) % 32 = i := by omega_using [hi]
  have h2 : (i + 32 * r) / 32 = r := by omega_using [hi]
  simp only [atoms, h1, h2, hi, dite_true]

theorem atoms_rc (r : Nat) : atoms A rc (25 + 32 * r) = rc r := by
  have h1 : (25 + 32 * r) % 32 = 25 := by omega_using []
  have h2 : (25 + 32 * r) / 32 = r := by omega_using []
  simp only [atoms, h1, h2, Nat.lt_irrefl, dite_false]

theorem eval_inP (r : Nat) {i : Nat} (hi : i < 25) : Anf.eval (atoms A rc) (inP r i) = (A r)[i]! := by
  rw [inP, eval_at]; exact eval_sA (atoms_lane A rc r) hi

theorem eval_colP (r : Nat) {x : Nat} (hx : x < 5) : Anf.eval (atoms A rc) (colP r x) = C (A r) x := by
  rw [colP, eval_at]; exact eval_sC (atoms_lane A rc r) hx

theorem eval_outP (r : Nat) {i : Nat} (hi : i < 25) :
    Anf.eval (atoms A rc) (outP r i) = (outState (A r) (rc r))[i]! := by
  rw [outP, eval_at]
  refine (eval_sOut (atoms_lane A rc r) (atoms_rc A rc r) (Nat.mod_lt _ (by decide)) (by omega_using [hi])).trans ?_
  rw [getElem!_eq _ hi, outState, Vector.getElem_ofFn]

variable {A rc}

theorem eval_rename (h0 : A 1 = outState (A 0) (rc 0)) (h1 : A 2 = outState (A 1) (rc 1)) (p : Poly) :
    Anf.eval (atoms A rc) (rename p) = Anf.eval (atoms A rc) p := by
  unfold rename
  split
  · rfl
  · split
    · rename_i i h
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
      have e : p = outP 0 i := eq_of_beq (List.find?_some (p := fun i => p == outP 0 i) h)
      rw [e, eval_inP A rc 1 hi, eval_outP A rc 0 hi, h0]
    · split
      · rename_i i h
        have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
        have e : p = outP 1 i := eq_of_beq (List.find?_some (p := fun i => p == outP 1 i) h)
        rw [e, eval_inP A rc 2 hi, eval_outP A rc 1 hi, h1]
      · rfl

theorem dom_sound (h0 : A 1 = outState (A 0) (rc 0)) (h1 : A 2 = outState (A 1) (rc 1)) :
    dom.Sound (AnfRel (atoms A rc)) :=
  { anf_sound (atoms A rc) with
    xor := fun ha hb h => by
      simp only [dom, seqP_eq, Option.some.injEq] at h; subst h
      simp only [AnfRel] at *; rw [eval_rename h0 h1, eval_pxor, ha, hb] }

end

/-! ## Two rounds -/

/-- The column parities in `colReg`, and the lanes, before round `r`. -/
def envAt (r : Nat) : Straight.Env Poly :=
  { reg := fun q => ((List.range 5).find? (colReg · == q)).map (colP r)
    slot := fun i => some (inP r i) }

def noExt : Nat → Option Poly := fun _ => none

/-- `envAt r` is what `e` says. -/
def post (r : Nat) (e : Straight.Env Poly) : Bool :=
  (List.range 25).all (fun i => e.slot i == some (inP r i)) &&
    (List.range 5).all fun x => e.reg (colReg x) == some (colP r x)

/-- The code `is`, then ι of round `k`, then what `next` checks. -/
noncomputable def checkIota (is : List Instr) (k : Nat) (next : Straight.Env Poly → Bool)
    (e : Straight.Env Poly) : Bool :=
  Straight.check dom Round.sCfg noExt is e fun e => match e.reg (iotaReg k) with
    | none => false
    | some a => next (e.setReg (iotaReg k) (rename (pxor a (atom (25 + 32 * k)))))

noncomputable def check : Bool :=
  checkIota part₀ 0 (checkIota part₁ 1 fun e => Straight.check dom Round.sCfg noExt part₂ e (post 2)) (envAt 0)

theorem check_ok : check = true := by lit_decide

/-- The registers the rounds keep. -/
def kept : List Reg := [.rdi, .rsi, .r14, .rsp, .rbp]

def keeps (is : List Instr) : Bool := is.all fun i => kept.all fun r => i.dst != some r

theorem keeps_ok : (keeps part₀ && keeps part₁ && keeps part₂) = true := by decide +kernel

theorem keeps_reg {is : List Instr} (h : keeps is = true) {r : Reg} (hr : r ∈ kept) :
    is.all (fun i => i.dst != some r) = true := by
  simp only [keeps, List.all_eq_true] at h ⊢
  exact fun i hi => h i hi r hr

/-- What every part of the rounds keeps. -/
structure Kept (st : Addr) (s s' : State) : Prop where
  gpr : ∀ r ∈ kept, s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  frame : Frame [⟨st, 200⟩] s.mem s'.mem

theorem Kept.trans {st : Addr} {s₁ s₂ s₃ : State} (h : Kept st s₁ s₂) (h' : Kept st s₂ s₃) : Kept st s₁ s₃ :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr, h.frame.trans h'.frame⟩

section
variable {A : Nat → KState} {rc : Nat → Lane} {st : Addr}

/-- The abstract values are the machine's. -/
abbrev Holds (A : Nat → KState) (rc : Nat → Lane) (e : Straight.Env Poly) (s : State) : Prop :=
  Rel (AnfRel (atoms A rc)) Round.sCfg noExt e s

theorem ok_of {s : State} (hdi : s.gpr .rdi = st) (hst : (⟨st, 200⟩ : Region) ∈ s.wr) : Ok Round.sCfg s :=
  Ok.of_region hst (by simp [Round.sCfg, hdi]) (by simp [Round.sCfg]) (by decide) rfl

/-- A block without ι. -/
theorem run_ok (hD : dom.Sound (AnfRel (atoms A rc))) {is : List Instr} (hk : keeps is = true)
    {e : Straight.Env Poly} {post : Straight.Env Poly → Bool}
    (hc : Straight.check dom Round.sCfg noExt is e post = true) {s : State} (hdi : s.gpr .rdi = st)
    (hst : (⟨st, 200⟩ : Region) ∈ s.wr) (h : Holds A rc e s) :
    ∃ s' e', runBlock isa is s = some s' ∧ post e' = true ∧ Holds A rc e' s' ∧ Kept st s s' := by
  obtain ⟨e', he, hp⟩ := Straight.of_check _ _ _ hc
  obtain ⟨s', hs', p⟩ := Straight.run hD (ok_of hdi hst) h he
  refine ⟨s', e', hs', hp, p.rel, fun r hr => p.other r (by rw [keeps_reg hk hr]; decide), p.rd, p.wr, ?_⟩
  have f := p.frame
  simp only [slotRegion, Round.sCfg, hdi] at f
  exact f

theorem iotaReg_kept (k : Nat) : iotaReg k ∉ kept := by
  unfold iotaReg; split <;> decide

/-- A block with ι of round `k` after it, whose constant is at `p`. -/
theorem iota_ok (h0 : A 1 = outState (A 0) (rc 0)) (h1 : A 2 = outState (A 1) (rc 1)) {is js : List Instr}
    (hk : keeps is = true) {k : Nat} {e : Straight.Env Poly} {next : Straight.Env Poly → Bool}
    (hc : checkIota is k next e = true) {s : State} {p : Addr} (hdi : s.gpr .rdi = st)
    (hst : (⟨st, 200⟩ : Region) ∈ s.wr) (hea : s.ea (rcOp k) = p) (hin : InRegions (s.rd ++ s.wr) p 8)
    (hd : Region.Disjoint ⟨p, 8⟩ ⟨st, 200⟩) (hrc : s.mem.readW p 64 = rc k) (h : Holds A rc e s)
    {Q : State → Prop} (hQ : ∀ s' e', next e' = true → Holds A rc e' s' → Kept st s s' → WP isa (.block js) s' Q) :
    WP isa (.block (is ++ iota k :: js)) s Q := by
  have hD := dom_sound h0 h1
  obtain ⟨s₁, e₁, hs₁, hn, r₁, k₁⟩ := run_ok hD hk hc hdi hst h
  split at hn
  · cases hn
  rename_i a ha
  rw [WP.block_append_iff]
  have hea₁ : s₁.ea (rcOp k) = p := by
    rw [← hea]; simp only [State.ea, rcOp, k₁.gpr .rsi (by decide), k₁.gpr .r14 (by decide)]
  have hrc₁ : s₁.mem.readW p 64 = rc k := by
    rw [k₁.frame.readW (Region.contains_self _ _) (by simpa using hd) (by decide), hrc]
  have hin₁ : InRegions (s₁.rd ++ s₁.wr) p 8 := by rw [k₁.rd, k₁.wr]; exact hin
  let v := s₁.gpr (iotaReg k) ^^^ rc k
  have hexec : exec (iota k) s₁ = some ((arithFlags s₁ v false false).setReg (iotaReg k) v) := by
    simp [iota, reduceExec, execAlu, readSrc, State.load64, hea₁, hin₁, hrc₁, v]
  have hv : AnfRel (atoms A rc) (rename (pxor a (atom (25 + 32 * k)))) v := by
    simp only [AnfRel, eval_rename h0 h1, eval_pxor, eval_atom, atoms_rc, v]; rw [r₁.reg _ _ ha]
  have hne : ∀ r ∈ kept, r ≠ iotaReg k := fun r hr e => iotaReg_kept k (e ▸ hr)
  have hok₁ := ok_of (s := s₁) (st := st) (by rw [k₁.gpr .rdi (by decide), hdi]) (by rw [k₁.wr]; exact hst)
  have p₂ := post_setReg hok₁ r₁ hv (hne .rdi (by decide)).symm (hne .rdi (by decide)).symm
    (arithFlags s₁ v false false) ⟨rfl, rfl, rfl, rfl⟩
  refine WP.of_runBlock ⟨s₁, hs₁, WP.block_cons_iff.mpr ⟨_, hexec, hQ _ _ hn p₂.rel (k₁.trans ?_)⟩⟩
  refine ⟨fun r hr => p₂.other r (hne r hr), p₂.rd, p₂.wr, ?_⟩
  exact Frame.refl _ _

theorem holds_envAt {r : Nat} {s : State} (hdi : s.gpr .rdi = st) (hA : Lanes s.mem st (A r))
    (hC : ∀ x < 5, s.gpr (colReg x) = C (A r) x) : Holds A rc (envAt r) s where
  reg q a h := by
    simp only [envAt, Option.map_eq_some_iff] at h
    obtain ⟨x, h, rfl⟩ := h
    have hx := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have e : colReg x = q := eq_of_beq (List.find?_some (p := fun x => colReg x == q) h)
    rw [AnfRel, eval_colP A rc r hx, ← e, hC x hx]
  slot i a hi h := by
    simp only [envAt, Option.some.injEq] at h; subst h
    simp only [Round.sCfg] at hi ⊢
    rw [AnfRel, eval_inP A rc r hi, hdi, getElem!_eq _ hi]; exact (hA i hi).symm
  ext _ _ _ h := by cases h

theorem of_post {r : Nat} {e : Straight.Env Poly} {s : State} (hp : post r e = true) (h : Holds A rc e s)
    (hdi : s.gpr .rdi = st) : Lanes s.mem st (A r) ∧ ∀ x < 5, s.gpr (colReg x) = C (A r) x := by
  simp only [post, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hp
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · have := h.slot i _ (by simp only [Round.sCfg]; exact hi) (hp.1 i hi)
    simp only [AnfRel, eval_inP A rc r hi, Round.sCfg, hdi, getElem!_eq _ hi] at this
    exact this.symm
  · have := h.reg _ _ (hp.2 x hx)
    rw [AnfRel, eval_colP A rc r hx] at this
    exact this.symm

end

/-! ## The whole function -/

/-- The column parities of the state at `state`, in the prologue. -/
def columns : List Instr := (List.range 5).flatMap column

theorem columns_check : Straight.check dom Round.sCfg noExt columns
    { reg := fun _ => none, slot := fun i => some (inP 0 i) } (post 0) = true := by lit_decide

theorem columns_keeps : keeps columns = true := by decide +kernel

/-- The rounds' invariant, before iteration `j` (round `2j`): the state is at
`state`, and its column parities in `colReg`. -/
structure LInv (s₀ : State) (j : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = st s₀
  rsi : s.gpr .rsi = scr s₀
  r14 : s.gpr .r14 = r15At j
  rsp : s.gpr .rsp = s₀.gpr .rsp
  rbp : s.gpr .rbp = s₀.gpr .rbp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  state : Lanes s.mem (st s₀) ((List.range (2 * j)).foldl rnd (A₀ s₀))
  col : ∀ x < 5, s.gpr (colReg x) = C ((List.range (2 * j)).foldl rnd (A₀ s₀)) x
  aux : Aux s₀ s.mem
  frame : Frame [stR s₀, scrR s₀] s₀.mem s.mem

/-- The state before round `r` of iteration `j`. -/
def stAt (s₀ : State) (j r : Nat) : KState := (List.range (2 * j + r)).foldl rnd (A₀ s₀)

theorem stAt_succ (s₀ : State) (j r : Nat) : stAt s₀ j (r + 1) = outState (stAt s₀ j r) (RC (2 * j + r)) := by
  rw [outState_eq, stAt, ← Nat.add_assoc, foldl_succ]; rfl

theorem aux_kept {s₀ : State} (hp : Pre s₀) {s s' : State} (h : Aux s₀ s.mem) (k : Kept (st s₀) s s') :
    Aux s₀ s'.mem :=
  h.frame (fun d hd hd' => (hp.region_off (.inl rfl) hd (by omega_arith)).symm) k.frame

theorem frame_kept {s₀ s s' : State} (h : Frame [stR s₀, scrR s₀] s₀.mem s.mem) (k : Kept (st s₀) s s') :
    Frame [stR s₀, scrR s₀] s₀.mem s'.mem :=
  h.trans (k.frame.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨stR s₀, by simp, fun _ h => h⟩)

theorem prologue_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (setup ++ columns)) s₀ (LInv s₀ 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (setup_ok hp) fun s₁ h₁ => ?_
  have hwr : (stR s₀) ∈ s₁.wr := by rw [h₁.wr, hp.wr]; simp
  have hs : ∀ r, stAt s₀ 0 (r + 1) = outState (stAt s₀ 0 r) (RC (2 * 0 + r)) := stAt_succ s₀ 0
  have hL : Holds (stAt s₀ 0) (fun r => RC (2 * 0 + r)) { reg := fun _ => none, slot := fun i => some (inP 0 i) } s₁ :=
    { reg := fun _ _ h => by cases h
      slot := fun i a hi h => by
        simp only [Option.some.injEq] at h; subst h
        simp only [Round.sCfg] at hi ⊢
        rw [AnfRel, eval_inP _ _ 0 hi, h₁.rdi, getElem!_eq _ hi]; exact (h₁.state i hi).symm
      ext := fun _ _ _ h => by cases h }
  obtain ⟨s₂, e₂, hs₂, hp₂, r₂, k₂⟩ :=
    run_ok (A := stAt s₀ 0) (rc := fun r => RC (2 * 0 + r)) (dom_sound (hs 0) (hs 1)) columns_keeps columns_check
      h₁.rdi hwr hL
  have ⟨l₂, c₂⟩ := of_post (st := st s₀) hp₂ r₂ (by rw [k₂.gpr .rdi (by decide), h₁.rdi])
  exact WP.of_runBlock ⟨s₂, hs₂, by rw [k₂.gpr .rdi (by decide), h₁.rdi], by rw [k₂.gpr .rsi (by decide), h₁.rsi],
    by rw [k₂.gpr .r14 (by decide), h₁.r14], by rw [k₂.gpr .rsp (by decide), h₁.rsp],
    by rw [k₂.gpr .rbp (by decide), h₁.rbp], k₂.rd.trans h₁.rd, k₂.wr.trans h₁.wr, l₂, c₂,
    aux_kept hp h₁.aux k₂, frame_kept h₁.frame k₂⟩

/-- Two rounds, from iteration `j`. -/
theorem body_ok {s₀ : State} (hp : Pre s₀) {j : Nat} (hj : j < 12) {s : State} (hL : LInv s₀ j s) :
    WP isa (.block body) s fun s' =>
      X86_64.eval .ne s' = some (!decide (j + 1 = 12)) ∧ LInv s₀ (j + 1) s' := by
  have hs := stAt_succ s₀ j
  have hk := keeps_ok
  simp only [Bool.and_eq_true] at hk
  have hrd : ∀ k < 2, ∀ {t : State}, t.rd = s₀.rd → t.wr = s₀.wr →
      InRegions (t.rd ++ t.wr) (off s₀ (200 + 8 * (2 * j + k))) 8 := fun k hk' t h h' => by
    rw [h, h']; exact hp.in_all (hp.off_in (by omega_arith))
  have hdj : ∀ k < 2, Region.Disjoint ⟨off s₀ (200 + 8 * (2 * j + k)), 8⟩ (stR s₀) := fun k hk' =>
    (hp.region_off (.inl rfl) (by omega_arith) (by omega_arith)).symm
  have hst : (stR s₀) ∈ s.wr := by rw [hL.wr, hp.wr]; simp
  unfold body
  refine iota_ok (A := stAt s₀ j) (rc := fun r => RC (2 * j + r)) (hs 0) (hs 1) hk.1.1 check_ok hL.rdi hst
    (ea_rcOp hj (by omega_arith) hL.rsi hL.r14) (hrd 0 (by omega_arith) hL.rd hL.wr) (hdj 0 (by omega_arith))
    (hL.aux.2 (2 * j + 0) (by omega_arith)) (holds_envAt hL.rdi hL.state hL.col) fun s₁ e₁ hc₁ h₁ k₁ => ?_
  have di₁ : s₁.gpr .rdi = st s₀ := by rw [k₁.gpr .rdi (by decide), hL.rdi]
  refine iota_ok (A := stAt s₀ j) (rc := fun r => RC (2 * j + r)) (hs 0) (hs 1) hk.1.2 hc₁ di₁ (by rw [k₁.wr]; exact hst)
    (ea_rcOp hj (by omega_arith) (by rw [k₁.gpr .rsi (by decide), hL.rsi]) (by rw [k₁.gpr .r14 (by decide), hL.r14]))
    (hrd 1 (by omega_arith) (k₁.rd.trans hL.rd) (k₁.wr.trans hL.wr)) (hdj 1 (by omega_arith))
    ((aux_kept hp hL.aux k₁).2 (2 * j + 1) (by omega_arith)) h₁ fun s₂ e₂ hc₂ h₂ k₂ => ?_
  have k₁₂ := k₁.trans k₂
  obtain ⟨s₃, e₃, hs₃, hp₃, h₃, k₃⟩ :=
    run_ok (A := stAt s₀ j) (rc := fun r => RC (2 * j + r)) (dom_sound (hs 0) (hs 1)) hk.2 hc₂
    (by rw [k₁₂.gpr .rdi (by decide), hL.rdi]) (by rw [k₁₂.wr]; exact hst) h₂
  have k := k₁₂.trans k₃
  have ⟨l₃, c₃⟩ := of_post (st := st s₀) hp₃ h₃ (by rw [k.gpr .rdi (by decide), hL.rdi])
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨s₃, hs₃, wp_addi_zf fun s₄ u₄ z₄ => wp_nil ⟨?_, ?_⟩⟩
  · simp only [X86_64.eval, z₄, k.gpr .r14 (by decide), hL.r14, r15At_succ j hj, r15At_zero j hj, Option.map_some]
  · have keep : ∀ r ∈ kept, r ≠ .r14 → s₄.gpr r = s.gpr r := fun r hr h => by rw [u₄.other r h, k.gpr r hr]
    have hcol : ∀ x < 5, colReg x ≠ .r14 := by decide
    exact ⟨by rw [keep .rdi (by decide) (by decide), hL.rdi], by rw [keep .rsi (by decide) (by decide), hL.rsi],
      by rw [u₄.gpr, k.gpr .r14 (by decide), hL.r14, r15At_succ j hj],
      by rw [keep .rsp (by decide) (by decide), hL.rsp], by rw [keep .rbp (by decide) (by decide), hL.rbp],
      by rw [u₄.rd, k.rd, hL.rd], by rw [u₄.wr, k.wr, hL.wr], by rw [u₄.mem]; exact l₃,
      fun x hx => by rw [u₄.other _ (hcol x hx)]; exact c₃ x hx,
      by rw [u₄.mem]; exact aux_kept hp hL.aux k, by rw [u₄.mem]; exact frame_kept hL.frame k⟩

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa permute s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sha3.permuteX86_64.post s₀ s' := by
  refine WP.seq (WP.mono (prologue_ok hp) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (Q := LInv s₀ 12) ?_ fun s₂ h => restore_ok hp
    ⟨h.rdi, h.rsi, h.rsp, h.rbp, h.rd, h.wr, h.state, h.aux, h.frame⟩)
  let Inv : Nat → State → Prop := fun n s => ∃ j, n = 12 - j ∧ j < 12 ∧ LInv s₀ j s
  refine WP.loop (M := isa) Inv (fun n s ⟨j, hn, hj, hL⟩ => ?_) 12 s₁ ⟨0, rfl, by omega_arith, h₁⟩
  refine WP.mono (body_ok hp hj hL) fun s' ⟨he, hl⟩ => ?_
  by_cases hlast : j + 1 = 12
  · exact .inl ⟨by show X86_64.eval .ne s' = _; rw [he, hlast]; rfl, hlast ▸ hl⟩
  · exact .inr ⟨by show X86_64.eval .ne s' = _; rw [he]; simp [hlast], 12 - (j + 1), by omega_arith, j + 1, rfl,
      by omega_arith, hl⟩

theorem permute_correct (s : State) (hs : Proof.Sha3.permuteX86_64.pre s) :
    ∃ t s', Exec isa permute s t s' ∧ abiPreserved s s' ∧ Proof.Sha3.permuteX86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct (pre_of s hs)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he h.1, h.2⟩

theorem permute_nosp : NoSp permute := by
  have h : ((instrs permute).all fun i => !Taint.clobbers i .rsp) = true := by
    rw [← Code.allInstrs_eq]; decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp h i hi

theorem permute_depth : permute.depth = 0 := by decide +kernel

end VG.Proof.Sha3.X86_64.Bmi
