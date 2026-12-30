module

public import VerifiedGarbage.Proof.TripleDes.PPC64LE.Bitsliced.Machine
public import VerifiedGarbage.Proof.TripleDes.Bitslice.Io
public import VerifiedGarbage.Proof.Framework.Bitslice.Atoms
public import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
public import VerifiedGarbage.Proof.TripleDes.PPC64LE.Bitsliced.SboxLit
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.TripleDes.PPC64LE.Bitsliced.SboxLit
meta import VerifiedGarbage.Proof.TripleDes.PPC64LE.Bitsliced.Machine
meta import VerifiedGarbage.Proof.Framework.Bitslice.Atoms
meta import VerifiedGarbage.Proof.Framework.Bitslice.Lanes

/-!
# The transposition of the state, by evaluation

The groups' code (`columnCode`, `rowCode`) only moves, shifts, rotates and
XORs bits of the words from `r25`, and masks them with the constants of
`maskRegs`: the lane domain evaluates it on words of atoms (bit `t` of word
`k` is atom `64 k + t`), and the check that bit `p` of word `k` is then atom
`g k p` says what it does to any words (`group_run`). The first three stages
move bits within the words `i + 8 k` of each `i` (`colW`), the last three
within the words `8 i + k` (`rowW`); together they transpose
(`rowW_colW`). `transpose_ok` runs the calls, one group after the other.
-/

-- separate module: builds in parallel with `Pass`, which does not import it

@[expose] public section

namespace VG.Proof.TripleDes.PPC64LE.Bitsliced

open VG VG.PPC64LE VG.PPC64LE.Straight VG.PPC64LE.RegUpd VG.Bitslice VG.Impl.TripleDes.PPC64LE.Bitslice
open VG.Proof.TripleDes.Bitslice (transposeW)

/-! ## A group -/

/-- `n` words at `r25`. -/
def grpCfg (n : Nat) : Cfg := { base := .r25, slots := n, ext := .r25, exts := 0 }

/-- The masks, and the words at `r25`. -/
def grpEnv (n : Nat) : Env (Nat × Nat) :=
  { reg := fun r => (maskRegs.find? (·.1 == r)).map fun p => (p.2.toNat, 0),
    slot := fun k => if k < n then some (inWord k) else none }

/-- Bit `p` of word `k` is atom `g k p`. -/
def grpPost (n : Nat) (g : Nat → Nat → Nat) (e : Env (Nat × Nat)) : Bool :=
  (List.range n).all fun k => e.slot k == some (outWord fun p => [g k p])

/-- The registers the groups leave alone. -/
def grpKept : List Reg :=
  [.r3, .r4, .r5, .r7, .r8, .r9, .r10, .r26] ++ maskRegs.map (·.1)

def keeps (is : List Instr) : Bool := grpKept.all fun r => is.all fun i => dst i != some r

/-- Bit `p` of word `k` of a column's group: only every eighth word changes. -/
def colBit (k p : Nat) : Nat := if k % 8 = 0 then 64 * (8 * (p / 8)) + (k + p % 8) else 64 * k + p

/-- Bit `p` of word `k` of a row's group. -/
def rowBit (k p : Nat) : Nat := 64 * (p % 8) + (8 * (p / 8) + k)

theorem column_check :
    check (lanes 64 12) (grpCfg 57) (fun _ => none) (instrs columnProg.lit) (grpEnv 57) (grpPost 57 colBit) = true ∧
      keeps (instrs columnProg.lit) = true := by
  constructor <;> lit_decide

theorem row_check :
    check (lanes 64 12) (grpCfg 8) (fun _ => none) (instrs rowProg.lit) (grpEnv 8) (grpPost 8 rowBit) = true ∧
      keeps (instrs rowProg.lit) = true := by
  constructor <;> lit_decide

theorem column_code : instrs columnProg.lit = columnCode := by
  rw [← columnProg.lit_eq]; rfl

theorem row_code : instrs rowProg.lit = rowCode := by
  rw [← rowProg.lit_eq]; rfl

/-- The masks are in their registers. -/
def Masks (s : State) : Prop := ∀ p ∈ maskRegs, s.gpr p.1 = p.2

/-- The `k`th word from `r25`. -/
abbrev grpW (s : State) (k : Nat) : BitVec 64 := s.mem.readW (wordAddr (s.gpr .r25) k) 64

theorem group_run {n : Nat} {g : Nat → Nat → Nat} {is : List Instr} (hn : n ≤ 64)
    (hg : ∀ k < n, ∀ p < 64, g k p < 64 * n)
    (hchk : check (lanes 64 12) (grpCfg n) (fun _ => none) is (grpEnv n) (grpPost n g) = true ∧ keeps is = true)
    {s : State} (hm : Masks s) (hin : ∀ k < n, InRegions s.wr (wordAddr (s.gpr .r25) k) 8) :
    ∃ s', runBlock isa is s = some s' ∧
      (∀ k < n, ∀ p < 64, (grpW s' k).getLsbD p = bitOf (grpW s) (g k p)) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.lr = s.lr ∧ s'.gpr .r25 = s.gpr .r25 ∧
      (∀ r ∈ grpKept, s'.gpr r = s.gpr r) ∧ Frame [⟨s.gpr .r25, 8 * n⟩] s.mem s'.mem := by
  have hok : Ok (grpCfg n) s :=
    { slotIn := hin
      extIn := fun k hk => absurd hk (Nat.not_lt_zero k)
      slots := by show 8 * n < 2 ^ 64; omega_using [hn]
      sep := fun _ _ j hj => absurd hj (Nat.not_lt_zero j) }
  have hrel : Rel (LaneRel 12 (assign (grpW s) (2 ^ 12))) (grpCfg n) (fun _ => none) (grpEnv n) s := by
    refine ⟨fun r a h => ?_, fun k a hk h => ?_, fun _ _ _ h => by cases h⟩
    · simp only [grpEnv, Option.map_eq_some_iff] at h
      obtain ⟨⟨r', v⟩, hf, rfl⟩ := h
      have hr : r' = r := by simpa using List.find?_some hf
      subst hr
      rw [hm _ (List.mem_of_find?_eq_some hf)]
      exact ⟨v.isLt, fun q _ => by simp [par_zero, BitVec.testBit_toNat]⟩
    · have hk' : k < n := hk
      simp only [grpEnv, hk', ite_true, Option.some.injEq] at h
      subst h
      exact inWord_rel (grpW s) (by omega_using [hk', hn])
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ hchk.1
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  have hb : s'.gpr .r25 = s.gpr .r25 := p.base
  refine ⟨s', hs', fun k hk q hq => ?_, p.rd, p.wr, p.sp, p.lr, hb, fun r hr => ?_, p.frame⟩
  · have hs := p.rel.slot k _ (show k < n from hk) (beq_iff_eq.mp (List.all_eq_true.mp hpost k (List.mem_range.mpr hk)))
    have bits := outWord_rel (fun q hq a ha => by simp at ha; rw [ha]; have := hg k hk q hq; omega_using [this, hn]) hs q hq
    simp only [xorBits_cons, xorBits_nil, Bool.xor_false] at bits
    exact bits
  · have h1 := List.all_eq_true.mp hchk.2 r hr
    exact p.other r (by rw [h1]; decide)

/-! ## The calls -/

/-- Between the calls: the state words are `W`, the masks are there, and the
rest is as at `s₀`, whose link register is in `r26`. -/
structure At (s₀ : State) (W : Nat → BitVec 64) (s : State) : Prop where
  words : ∀ j < 64, words s j = W j
  masks : Masks s
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.gpr .r26 = s₀.lr
  base : s.gpr .r10 = s₀.gpr .r10
  kept : ∀ r ∈ [Reg.r3, .r4, .r5, .r7, .r8, .r9], s.gpr r = s₀.gpr r
  frame : Frame [stR s₀] s₀.mem s.mem

theorem maskRegs_kept : ∀ p ∈ maskRegs, p.1 ≠ .r25 ∧ p.1 ∉ linkRegs ∧ p.1 ∈ grpKept := by decide

/-- One call, on the `n` words from word `o`. -/
theorem call_ok {s₀ s : State} (h : Room s₀) {W : Nat → BitVec 64} (a : At s₀ W s) {name : String} {n o : Nat}
    (ho : o + n ≤ 64) {g : Nat → Nat → Nat} {is : List Instr} (hg : ∀ k < n, ∀ p < 64, g k p < 64 * n)
    (hchk : check (lanes 64 12) (grpCfg n) (fun _ => none) is (grpEnv n) (grpPost n g) = true ∧ keeps is = true)
    {W' : Nat → BitVec 64}
    (hW : ∀ j < 64, if o ≤ j ∧ j < o + n then
      ∀ p < 64, (W' j).getLsbD p = bitOf (fun k => W (o + k)) (g (j - o) p) else W' j = W j) :
    WP isa (.seq (.block [.addi .r25 base (stOff o)]) (.call name (.block is))) s (At s₀ W') := by
  let s₁ := s.write .r25 (s.gpr .r10 + BitVec.ofNat 64 (stOff o))
  refine WP.seq (WP.of_runBlock ⟨s₁, by
    rw [show base = .r10 from rfl, runBlock_cons, exec_addi (by decide) (by unfold stOff; omega_using [ho]),
      runStep_some, runBlock_nil], WP.callOf ?_⟩)
  have g₁ : ∀ r, r ≠ .r25 → r ∉ linkRegs → s₁.callEntry.gpr r = s.gpr r := fun r h1 h2 => by
    rw [State.callEntry_gpr _ h2]; exact gpr_write_of_ne _ _ h1
  have b₁ : s₁.callEntry.gpr .r25 = wordAddr (s₀.gpr .r10) o := by
    rw [State.callEntry_gpr _ (by decide), ← a.base]; exact gpr_write_self _ _ _
  have e : ∀ k, wordAddr (s₁.callEntry.gpr .r25) k = wordAddr (s₀.gpr .r10) (o + k) := fun k => by
    simp only [b₁, wordAddr]; rw [Offset.add_add]; congr 2; omega_using []
  have hsW : ∀ j < 64, s.mem.readW (wordAddr (s₀.gpr .r10) j) 64 = W j := fun j hj => by
    rw [← a.base]; exact a.words j hj
  obtain ⟨s₂, run₂, w₂, rd₂, wr₂, sp₂, lr₂, b₂, k₂, f₂⟩ := group_run (n := n) (by omega_using [ho]) hg hchk
    (s := s₁.callEntry)
    (fun p hp => (g₁ _ (maskRegs_kept p hp).1 (maskRegs_kept p hp).2.1).trans (a.masks p hp))
    (fun k hk => by rw [e]; show InRegions s.wr _ 8; rw [a.wr]; exact slot_in h (by omega_using [hk, ho]))
  have g₂ : ∀ r ∈ grpKept, r ≠ .r25 → r ∉ linkRegs → s₂.gpr r = s.gpr r := fun r h1 h2 h3 =>
    (k₂ r h1).trans (g₁ r h2 h3)
  have b10 : s₂.gpr .r10 = s₀.gpr .r10 := (g₂ _ (by decide) (by decide) (by decide)).trans a.base
  have f₂' : Frame [⟨wordAddr (s₀.gpr .r10) o, 8 * n⟩] s.mem s₂.mem := by rw [← b₁]; exact f₂
  refine WP.of_runBlock ⟨s₂, run₂, lr₂, fun j hj => ?_, fun p hp => ?_, rd₂.trans a.rd, wr₂.trans a.wr,
    sp₂.trans a.sp, (g₂ _ (by decide) (by decide) (by decide)).trans a.lr, b10, fun r hr => ?_, ?_⟩
  · have hj' := hW j hj
    show s₂.mem.readW (wordAddr (s₂.gpr .r10) j) 64 = _
    rw [b10]
    split at hj'
    · rename_i hoj
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      have := w₂ (j - o) (by omega_using [hoj]) p hp
      simp only [grpW, b₂, e, Nat.add_sub_cancel' hoj.1] at this
      rw [this, hj' p hp]
      have hb := hg (j - o) (by omega_using [hoj]) p hp
      show (s.mem.readW (wordAddr (s₁.callEntry.gpr .r25) (g (j - o) p / 64)) 64).getLsbD _ = _
      rw [e, hsW _ (by omega_using [hb, ho])]; rfl
    · rename_i hoj
      rw [hj', ← hsW j hj]
      refine f₂'.readW (Region.contains_self _ 8) (fun r hr => ?_) (by decide)
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (by omega_using [hoj]) (by omega_using [hj]) (by omega_using [ho])
  · have m := maskRegs_kept p hp
    exact (g₂ _ m.2.2 m.1 m.2.1).trans (a.masks p hp)
  · rw [← a.kept r hr]
    exact g₂ r (by revert hr; decide +revert) (by revert hr; decide +revert) (by revert hr; decide +revert)
  · exact a.frame.trans (f₂'.sub fun r hr => ⟨stR s₀, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub_base _ (by omega_using [ho])⟩)

/-! ## The stages -/

/-- What the first three stages do. -/
def colW (W : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  ofBits 64 fun p => (W (j % 8 + 8 * (p / 8))).getLsbD (8 * (j / 8) + p % 8)

/-- What the last three stages do. -/
def rowW (W : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  ofBits 64 fun p => (W (8 * (j / 8) + p % 8)).getLsbD (8 * (p / 8) + j % 8)

theorem rowW_colW (W : Nat → BitVec 64) (j : Nat) : rowW (colW W) j = transposeW W j := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  simp only [rowW, colW, transposeW, getLsbD_ofBits, hp, decide_true, Bool.true_and,
    show 8 * (p / 8) + j % 8 < 64 by omega_using [hp]]
  rw [show (8 * (j / 8) + p % 8) % 8 + 8 * ((8 * (p / 8) + j % 8) / 8) = p by omega_using [],
    show 8 * ((8 * (j / 8) + p % 8) / 8) + (8 * (p / 8) + j % 8) % 8 = j by omega_using []]

/-- The words after the first `n` columns' calls. -/
def colsW (W : Nat → BitVec 64) (n j : Nat) : BitVec 64 := if j % 8 < n then colW W j else W j

/-- The words after the first `n` rows' calls. -/
def rowsW (W : Nat → BitVec 64) (n j : Nat) : BitVec 64 := if j < 8 * n then rowW W j else W j

variable {s₀ : State} (h : Room s₀) {W : Nat → BitVec 64}
include h

theorem column_ok {i : Nat} (hi : i < 8) {s : State} (a : At s₀ (colsW W i) s) :
    WP isa (column i) s (At s₀ (colsW W (i + 1))) := by
  have hc := column_check
  rw [column_code] at hc
  refine call_ok h a (n := 57) (by omega_using [hi]) (g := colBit) (fun k hk p hp => by
    unfold colBit; split <;> omega_using [hk, hp]) hc fun j hj => ?_
  split
  · rename_i hij
    intro p hp
    unfold colBit
    split
    · rename_i hk
      rw [bitOf_word _ _ _ (by omega_using [hk, hij, hj, hi])]
      simp only [colsW, show j % 8 < i + 1 by omega_using [hk, hij, hi], ite_true, colW, getLsbD_ofBits, hp,
        decide_true, Bool.true_and, show ¬ (i + 8 * (p / 8)) % 8 < i by omega_using [hi], ite_false]
      rw [show j % 8 = i by omega_using [hk, hij, hi], show 8 * (j / 8) = j - i by omega_using [hk, hij, hi]]
    · rename_i hk
      rw [bitOf_word _ _ _ hp]
      simp only [colsW, Nat.add_sub_cancel' hij.1]
      by_cases hlt : j % 8 < i
      · simp only [hlt, Nat.lt_succ_of_lt hlt, ite_true]
      · simp only [hlt, show ¬ j % 8 < i + 1 by omega_using [hk, hij, hi, hlt], ite_false]
  · rename_i hij
    simp only [colsW]
    by_cases hlt : j % 8 < i
    · simp only [hlt, Nat.lt_succ_of_lt hlt, ite_true]
    · simp only [hlt, show ¬ j % 8 < i + 1 by omega_using [hij, hi, hlt, hj], ite_false]

theorem row_ok {i : Nat} (hi : i < 8) {s : State} (a : At s₀ (rowsW W i) s) :
    WP isa (row i) s (At s₀ (rowsW W (i + 1))) := by
  have hc := row_check
  rw [row_code] at hc
  refine call_ok h a (n := 8) (by omega_using [hi]) (g := rowBit) (fun k hk p hp => by
    unfold rowBit; omega_using [hk, hp]) hc fun j hj => ?_
  split
  · rename_i hij
    intro p hp
    unfold rowBit
    rw [bitOf_word _ _ _ (by omega_using [hij, hp])]
    simp only [rowsW, show j < 8 * (i + 1) by omega_using [hij], ite_true, rowW, getLsbD_ofBits, hp,
      decide_true, Bool.true_and, show ¬ 8 * i + p % 8 < 8 * i by omega_using [], ite_false]
    rw [show 8 * (j / 8) = 8 * i by omega_using [hij], show j % 8 = j - 8 * i by omega_using [hij]]
  · rename_i hij
    simp only [rowsW]
    by_cases hlt : j < 8 * i
    · simp only [hlt, show j < 8 * (i + 1) by omega_using [hlt], ite_true]
    · simp only [hlt, show ¬ j < 8 * (i + 1) by omega_using [hij, hlt], ite_false]

omit h in
theorem upTo_ok {f : Nat → Prog isa} {P : Nat → State → Prop} {m : Nat}
    (hf : ∀ i < m, ∀ s, P i s → WP isa (f i) s (P (i + 1))) {s : State} (h0 : P 0 s) :
    ∀ n ≤ m, WP isa (upTo f n) s (P n)
  | 0, _ => WP.block_nil (M := isa) h0
  | n + 1, hn => WP.seq (WP.mono (upTo_ok hf h0 n (by omega_using [hn])) fun s' hs' =>
      hf n (by omega_using [hn]) s' hs')

omit h in
theorem masks_ok (s : State) : ∃ s', runBlock isa (.mflr .r26 :: masks) s = some s' ∧ Masks s' ∧
    s'.gpr .r26 = s.lr ∧ (∀ r, r ≠ .r26 → r ∉ maskRegs.map (·.1) → s'.gpr r = s.gpr r) ∧
    s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  simp only [masks, runBlock_cons, runStep_some, runBlock_nil, exec_mflr, exec_lis, exec_ori,
    exec_lsr_d, exec_lsl, exec_logic, Nat.reduceLT]
  refine ⟨_, rfl, fun p hp => ?_, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [maskRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [gpr_write, reduceCtorEq, ite_true, ite_false]
        decide
  · simp only [gpr_write, reduceCtorEq, ite_true, ite_false]
  · simp only [maskRegs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    simp only [gpr_write, h1, h2, ite_false]

theorem transpose_ok :
    WP isa transpose s₀ fun s' => (∀ j < 64, words s' j = transposeW (words s₀) j) ∧
      s'.rd = s₀.rd ∧ s'.wr = s₀.wr ∧ s'.sp = s₀.sp ∧ s'.lr = s₀.lr ∧ s'.gpr .r10 = s₀.gpr .r10 ∧
      (∀ r ∈ [Reg.r3, .r4, .r5, .r7, .r8, .r9], s'.gpr r = s₀.gpr r) ∧ Frame [stR s₀] s₀.mem s'.mem := by
  obtain ⟨s₁, run₁, m₁, lr₁, g₁, mem₁, rd₁, wr₁, sp₁⟩ := masks_ok s₀
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  have b₁ : s₁.gpr .r10 = s₀.gpr .r10 := g₁ _ (by decide) (by decide)
  have a₁ : At s₀ (colsW (words s₀) 0) s₁ :=
    { words := fun j _ => by
        show s₁.mem.readW (wordAddr (s₁.gpr .r10) j) 64 = _
        rw [b₁, mem₁]; rfl
      masks := m₁, rd := rd₁, wr := wr₁, sp := sp₁, lr := lr₁, base := b₁
      kept := fun r hr => g₁ r (by revert hr; decide +revert) (by revert hr; decide +revert)
      frame := by rw [mem₁]; exact Frame.refl _ _ }
  refine WP.seq (WP.mono (upTo_ok (fun i hi _ a => column_ok h hi a) a₁ 8 (Nat.le_refl _)) fun s₂ a₂ => ?_)
  have a₂' : At s₀ (rowsW (colW (words s₀)) 0) s₂ :=
    { a₂ with words := fun j hj => (a₂.words j hj).trans (by
        simp only [colsW, rowsW, Nat.mod_lt j (show 0 < 8 by decide), Nat.mul_zero, Nat.not_lt_zero, ite_true, ite_false]) }
  refine WP.seq (WP.mono (upTo_ok (fun i hi _ a => row_ok h hi a) a₂' 8 (Nat.le_refl _)) fun s₃ a₃ => ?_)
  refine WP.of_runBlock ⟨{ s₃ with lr := s₃.gpr .r26 }, by
    rw [runBlock_cons, exec_mtlr, runStep_some, runBlock_nil],
    fun j hj => (a₃.words j hj).trans ?_, a₃.rd, a₃.wr, a₃.sp, a₃.lr, a₃.base, a₃.kept, a₃.frame⟩
  rw [rowsW, ite_eq_left (show j < 8 * 8 from hj), rowW_colW]

end VG.Proof.TripleDes.PPC64LE.Bitsliced
