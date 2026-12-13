module

public import VerifiedGarbage.Proof.CmacTripleDes.Arm.RoundLit
public import VerifiedGarbage.Impl.CmacTripleDes.Arm
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Framework.Arm.Spill
public import VerifiedGarbage.Proof.CmacTripleDes.Block
public import VerifiedGarbage.Proof.CmacTripleDes.Des
public import VerifiedGarbage.Proof.CmacTripleDes.Rows
public import VerifiedGarbage.Proof.Framework.Arm.Linear
public import VerifiedGarbage.Proof.Framework.Bitslice.Rows
public import VerifiedGarbage.Proof.TripleDes.SboxTables
import VerifiedGarbage.Proof.CmacTripleDes.IndexLit
import VerifiedGarbage.Proof.CmacTripleDes.Words
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint

/-!
# A DES round on 32-bit ARM

Untrusted: everything here is checked by Lean.

As on x86-64 (`Proof/CmacTripleDes/X86_64/Contract.lean`): the round's parts are
checked by evaluation (`Straight.check`), the broadcast inputs (`inputs`)
and the output (`output`) over the lane domain, and each half's S-boxes
(`mux`) over the row domain (`Bitslice.rows`), on all 64 values of a box's
input at once. A half's slots hold, at each position, the bits of one box's
input, so each half is checked on its own. `round_ok` composes them: `R` and
`L ⊕ f(R, K)`, with `K` the round key's low word and the low 16 bits of its
high word.
-/

@[expose] public section

namespace VG.Proof.CmacTripleDes.Arm

open VG VG.Arm VG.Arm.Straight VG.Bitslice VG.Impl.CmacTripleDes VG.Impl.CmacTripleDes.Arm

/-- The round's memory: the broadcast inputs and half 0's outputs in slots
0–12 at `r10`, and the round key's two words at `r9`. -/
def rCfg : Cfg := { base := .r10, slots := 13, ext := .r9, exts := 2 }

/-- Slot `k` of the scratch buffer. -/
abbrev slotW (s : State) (k : Nat) : BitVec 32 := s.mem.readW (wordAddr (s.gpr .r10) k) 32

/-- The round key's words. -/
abbrev keyLo (s : State) : BitVec 32 := s.mem.readW (wordAddr (s.gpr .r9) 0) 32
abbrev keyHi (s : State) : BitVec 32 := s.mem.readW (wordAddr (s.gpr .r9) 1) 32

/-- The round key: the low 16 bits of its high word, and its low word. -/
abbrev key48 (s : State) : BitVec 48 := (keyHi s).setWidth 16 ++ keyLo s

/-! ## The inputs -/

/-- Bit `b` of the round key, as an atom: of its low word (input word 1) or
its high word (input word 2). -/
def keyAtom (b : Nat) : Nat := if b < 32 then 32 + b else 64 + (b - 32)

/-- Bit `p` of slot `t` (half `t / 6`, input bit `t % 6`): in lane `p / 6`,
below its fifth bit, `R`'s bit (atom `0 … 31`) XOR the key's. -/
def inG (t p : Nat) : List Nat :=
  if p < 24 ∧ p % 6 < 4 then
    [expSrc (24 * (t / 6) + 6 * (p / 6) + t % 6), keyAtom (24 * (t / 6) + 6 * (p / 6) + t % 6)]
  else []

def inPost (e : Env (Nat × Nat)) : Bool :=
  (List.range 12).all fun t => e.slot t == some (outWord (inG t))

theorem inputs_check :
    check (lanes 32 7) rCfg (linExt 1) inputs (linEnv [(.r8, 0)]) inPost = true := by
  lit_decide

theorem inG_lt : ∀ t < 12, ∀ p < 32, ∀ a ∈ inG t p, a < 2 ^ 7 := by lit_decide

/-- The registers the round keeps. -/
def kept : List Reg := [.r9, .r10, .r11, .r12, .lr]

theorem inputs_kept :
    (.r7 :: .r8 :: kept).all (fun r => inputs.all fun i => !clobbers i r) = true := by
  lit_decide

/-- The inputs of `inputs`: `R` and the round key's words. -/
def inW (s : State) (i : Nat) : BitVec 32 := if i = 0 then s.gpr .r8 else if i = 1 then keyLo s else keyHi s

theorem inputs_ok {s : State} (hok : Ok rCfg s) :
    ∃ s', runBlock isa inputs s = some s' ∧
      (∀ t < 12, ∀ p < 32, (slotW s' t).getLsbD p = xorBits (inW s) (inG t p)) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ (∀ r ∈ .r7 :: .r8 :: kept, s'.gpr r = s.gpr r) ∧
      Frame [slotRegion rCfg s] s.mem s'.mem := by
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ inputs_check
  obtain hrel : Rel (LaneRel 7 (assign (inW s) (2 ^ 7))) rCfg (linExt 1) (linEnv [(.r8, 0)]) s := by
    refine ⟨fun r a h => ?_, (fun _ _ _ h => by cases h), fun j a hj h => ?_, fun _ _ h => by cases h⟩
    · simp only [linEnv, List.find?, Option.map_eq_some_iff] at h
      split at h
      · rename_i hr
        simp only [beq_iff_eq] at hr; subst hr
        simp only [Option.some.injEq, exists_eq_left'] at h; subst h
        exact inWord_rel (inW s) (i := 0) (by decide)
      · simp at h
    · simp only [rCfg] at hj
      simp only [linExt, Option.some.injEq] at h; subst h
      rcases (by omega_arith : j = 0 ∨ j = 1) with rfl | rfl
      · exact inWord_rel (inW s) (i := 1) (by decide)
      · exact inWord_rel (inW s) (i := 2) (by decide)
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  refine ⟨s', hs', fun t ht q hq => ?_, p.rd, p.wr, p.sp, fun r hr => p.other r ?_, p.frame⟩
  · have h := List.all_eq_true.mp hpost t (List.mem_range.mpr ht)
    simp only [beq_iff_eq] at h
    exact outWord_rel (inG_lt t ht) (p.rel.slot t _ (by simp only [rCfg]; omega_arith) h) q hq
  · rw [List.all_eq_true.mp inputs_kept r hr]; decide

/-! ## The S-boxes -/

/-- Slot `t` on row `c`, at every position: bit `t % 6` of `c`. -/
def rowIn (t : Nat) : Nat := rowsOf 32 (fun c => c.testBit (t % 6)) 64

/-- Half `h`'s slots. -/
def sbEnv (h : Nat) : Env Nat :=
  { reg := fun _ => none, slot := fun t => if 6 * h ≤ t ∧ t < 6 * h + 6 then some (rowIn t) else none }

theorem sboxes_eq : sboxes = sbCode 0 ++ ([.str .r0 .r10 48] : List Instr) ++ sbCode 1 := rfl

/-- At bit `6 j + off i b` (`i` the box in lane `j` of half `h`), output bit
`b` of box `i`, on every row. -/
def sbPost (h : Nat) (e : Env Nat) : Bool :=
  match e.reg .r0 with
  | some F => (List.range 4).all fun j => (List.range 4).all fun b => (List.range 64).all fun c =>
      F.testBit (32 * c + (6 * j + off (boxOf h j) b)) ==
        (Proof.TripleDes.outputTable (boxOf h j) b).testBit c
  | none => false

/-- The slots half `h` reads: the broadcast inputs up to its own. -/
def sCfg (h : Nat) : Cfg := { base := .r10, slots := 6 * h + 6, ext := .r9, exts := 0 }

theorem sbox0_check : check (rows 32 6) (sCfg 0) (fun _ => none) (sbCode 0) (sbEnv 0) (sbPost 0) = true := by
  lit_decide

theorem sbox1_check : check (rows 32 6) (sCfg 1) (fun _ => none) (sbCode 1) (sbEnv 1) (sbPost 1) = true := by
  lit_decide

theorem sbox_kept (h : Nat) (hh : h < 2) :
    (.r7 :: .r8 :: kept).all (fun r => (sbCode h).all fun i => !clobbers i r) = true := by
  rcases (by omega_arith : h = 0 ∨ h = 1) with rfl | rfl <;> lit_decide

/-- The input of the box whose lane of half `h` holds bit `p`, from bit `p`
of the slots. -/
def boxIn (h : Nat) (s : State) (p : Nat) : BitVec 6 := ofBits 6 fun t => (slotW s (6 * h + t)).getLsbD p

theorem off_lt4 : ∀ h < 2, ∀ j < 4, ∀ b < 4, off (boxOf h j) b < 4 := by decide

theorem sbox_ok {h : Nat} (hh : h < 2) {s : State} (hok : Ok (sCfg h) s) :
    ∃ s', runBlock isa (sbCode h) s = some s' ∧
      (∀ j < 4, ∀ b < 4, (s'.gpr .r0).getLsbD (6 * j + off (boxOf h j) b) =
        (Spec.TripleDes.sBox (boxOf h j) (boxIn h s (6 * j + off (boxOf h j) b))).getLsbD b) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ (∀ r ∈ .r7 :: .r8 :: kept, s'.gpr r = s.gpr r) ∧
      Frame [slotRegion (sCfg h) s] s.mem s'.mem := by
  obtain hchk : check (rows 32 6) (sCfg h) (fun _ => none) (sbCode h) (sbEnv h) (sbPost h) = true := by
    rcases (by omega_arith : h = 0 ∨ h = 1) with rfl | rfl
    · exact sbox0_check
    · exact sbox1_check
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ hchk
  obtain ⟨F, hF, hout⟩ : ∃ F, e'.reg .r0 = some F ∧ ∀ j < 4, ∀ b < 4, ∀ c < 64,
      F.testBit (32 * c + (6 * j + off (boxOf h j) b)) =
        (Spec.TripleDes.sBox (boxOf h j) (BitVec.ofNat 6 c)).getLsbD b := by
    simp only [sbPost] at hpost
    split at hpost
    · rename_i F hF
      refine ⟨F, hF, fun j hj b hb c hc => ?_⟩
      have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hpost j
        (List.mem_range.mpr hj)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc)
      rw [← Proof.TripleDes.testBit_outputTable hc]
      simpa using this
    · cases hpost
  obtain key : ∀ p < 32, ∃ s', runBlock isa (sbCode h) s = some s' ∧
      Post (RowRel p (boxIn h s p).toNat) (sCfg h) (fun _ => none) e' s s'
        (fun r => ((sbCode h).all fun i => !clobbers i r) = false) := by
    intro p hp
    refine run (rows_sound hp (boxIn h s p).isLt) hok
      ⟨fun r a h => by simp [sbEnv] at h, fun t a ht h' => ?_, (fun _ _ _ h => by cases h),
        fun _ _ h => by cases h⟩ he
    simp only [sbEnv] at h'
    split at h'
    · rename_i ht6
      cases h'
      show (rowIn t).testBit (32 * (boxIn h s p).toNat + p) = (slotW s t).getLsbD p
      obtain hc := (boxIn h s p).isLt
      obtain ⟨u, rfl, hu⟩ : ∃ u, t = 6 * h + u ∧ u < 6 := ⟨t - 6 * h, by omega_arith, by omega_arith⟩
      rw [rowIn, testBit_rowsOf, decide_eq_true (by omega_arith : 32 * (boxIn h s p).toNat + p < 32 * 64),
        Bool.true_and, show (32 * (boxIn h s p).toNat + p) / 32 = (boxIn h s p).toNat by omega_arith,
        BitVec.testBit_toNat, boxIn, getLsbD_ofBits, show (6 * h + u) % 6 = u by omega_arith,
        decide_eq_true hu, Bool.true_and]
    · cases h'
  obtain ⟨s', hs', p₀⟩ := key 0 (by omega_arith)
  refine ⟨s', hs', fun j hj b hb => ?_, p₀.rd, p₀.wr, p₀.sp, fun r hr => p₀.other r ?_, p₀.frame⟩
  · have hp : 6 * j + off (boxOf h j) b < 32 := by have := off_lt4 h hh j hj b hb; omega_arith
    obtain ⟨s'', hs'', p₁⟩ := key _ hp
    obtain rfl := run_unique hs'' hs'
    obtain h' := p₁.rel.reg .r0 F hF
    simp only [RowRel] at h'
    rw [← h', hout j hj b hb _ (boxIn h s _).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [List.all_eq_true.mp (sbox_kept h hh) r hr]; decide

/-! ## The output -/

/-- The atom of output bit `u` of the S-boxes: bit `outPos u` of half 1's
outputs (`r0`, input word 0) or of half 0's (slot 12, input word 3). -/
def sAtom (u : Nat) : Nat := if outHalf u = 0 then 96 + outPos u else outPos u

/-- `r7`: `R` (input word 2). -/
def oG7 (p : Nat) : List Nat := [64 + p]

/-- `r8`: bit `j` of `L` (input word 1) XOR the S-boxes' bit `pSrc j`. -/
def oG8 (p : Nat) : List Nat := if p < 32 then [sAtom (pSrc p), 32 + p] else [32 + p]

def oEnv : Env (Nat × Nat) :=
  { reg := fun r => if r = .r0 then some (inWord 0) else if r = .r7 then some (inWord 1)
      else if r = .r8 then some (inWord 2) else none,
    slot := fun k => if k = 12 then some (inWord 3) else none }

def oPost (e : Env (Nat × Nat)) : Bool :=
  e.reg .r7 == some (outWord oG7) && e.reg .r8 == some (outWord oG8)

/-- The slots of the output: half 0's outputs, in slot 12. -/
def oCfg : Cfg := { base := .r10, slots := 13, ext := .r9, exts := 0 }

theorem output_check : check (lanes 32 7) oCfg (fun _ => none) output oEnv oPost = true := by
  lit_decide

theorem oG_lt : ∀ p < 32, (∀ a ∈ oG7 p, a < 2 ^ 7) ∧ ∀ a ∈ oG8 p, a < 2 ^ 7 := by lit_decide

theorem output_kept : kept.all (fun r => output.all fun i => !clobbers i r) = true := by
  lit_decide

/-- The inputs of `output`. -/
def oW (s : State) (i : Nat) : BitVec 32 :=
  if i = 0 then s.gpr .r0 else if i = 1 then s.gpr .r7 else if i = 2 then s.gpr .r8 else slotW s 12

theorem output_ok {s : State} (hok : Ok oCfg s) :
    ∃ s', runBlock isa output s = some s' ∧
      (∀ p < 32, (s'.gpr .r7).getLsbD p = xorBits (oW s) (oG7 p)) ∧
      (∀ p < 32, (s'.gpr .r8).getLsbD p = xorBits (oW s) (oG8 p)) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      Frame [slotRegion oCfg s] s.mem s'.mem := by
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ output_check
  obtain hrel : Rel (LaneRel 7 (assign (oW s) (2 ^ 7))) oCfg (fun _ => none) oEnv s := by
    refine ⟨fun r a h => ?_, fun k a hk h => ?_, (fun _ _ _ h => by cases h), fun _ _ h => by cases h⟩
    · simp only [oEnv] at h
      split at h
      · rename_i hr; subst hr; cases h; exact inWord_rel (oW s) (i := 0) (by decide)
      · split at h
        · rename_i _ hr; subst hr; cases h; exact inWord_rel (oW s) (i := 1) (by decide)
        · split at h
          · rename_i _ _ hr; subst hr; cases h; exact inWord_rel (oW s) (i := 2) (by decide)
          · cases h
    · simp only [oEnv] at h
      split at h
      · rename_i hk; subst hk; cases h; exact inWord_rel (oW s) (i := 3) (by decide)
      · cases h
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  simp only [oPost, Bool.and_eq_true, beq_iff_eq] at hpost
  refine ⟨s', hs', fun q hq => ?_, fun q hq => ?_, p.rd, p.wr, p.sp, fun r hr => p.other r ?_, p.frame⟩
  · exact outWord_rel (fun p hp => (oG_lt p hp).1) (p.rel.reg .r7 _ hpost.1) q hq
  · exact outWord_rel (fun p hp => (oG_lt p hp).2) (p.rel.reg .r8 _ hpost.2) q hq
  · rw [List.all_eq_true.mp output_kept r hr]; decide

/-! ## The round -/

theorem runBlock_append (a b : List Instr) (s : State) :
    runBlock isa (a ++ b) s = (runBlock isa a s).bind (runBlock isa b) := by
  induction a generalizing s with
  | nil => rw [List.nil_append, runBlock_nil]; rfl
  | cons i is ih =>
    rw [List.cons_append, runBlock_cons, runBlock_cons]
    cases exec i s with
    | none => rfl
    | some s' => rw [runStep_some, runStep_some, ih]

theorem wordAddr_eq (b : BitVec 32) {k : Nat} (h : b.toNat + 4 * k < 2 ^ 32) :
    wordAddr b k = State.addr b + BitVec.ofNat 64 (4 * k) := addr_add h

/-- Word `k` of the slots is outside a frame on the first `n` words. -/
theorem slot_frame {m m' : Mem} {b : BitVec 32} {n k : Nat} (hf : Frame [⟨State.addr b, 4 * n⟩] m m')
    (hk : n ≤ k) (hb : b.toNat + 4 * k + 4 ≤ 2 ^ 32) :
    m'.readW (wordAddr b k) 32 = m.readW (wordAddr b k) 32 := by
  rw [wordAddr_eq b (by omega_arith)]
  refine hf.readW (r := ⟨State.addr b + BitVec.ofNat 64 (4 * k), 4⟩) (Region.contains_self _ _)
    (fun r hr => ?_) (by decide)
  simp only [List.mem_singleton] at hr; subst hr
  exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)

/-- Words `j` and `k` of the slots are apart. -/
theorem slot_word_sep (b : BitVec 32) {j k : Nat} (h : j ≠ k) (hj : b.toNat + 4 * j + 4 ≤ 2 ^ 32)
    (hk : b.toNat + 4 * k + 4 ≤ 2 ^ 32) : Mem.Sep (wordAddr b j) (32 / 8) (wordAddr b k) (32 / 8) := by
  rw [wordAddr_eq b (by omega_arith), wordAddr_eq b (by omega_arith)]
  exact Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith)

theorem expSrc_lt : ∀ q < 48, expSrc q < 32 := by lit_decide

/-- The box inputs that `inputs` broadcasts. -/
theorem boxIn_eq {s s₁ : State}
    (hx : ∀ t < 12, ∀ p < 32, (slotW s₁ t).getLsbD p = xorBits (inW s) (inG t p))
    {h j o : Nat} (hh : h < 2) (hj : j < 4) (ho : o < 4) :
    boxIn h s₁ (6 * j + o) = chunk (s.gpr .r8) (key48 s) (boxOf h j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  obtain hb : 6 * (7 - boxOf h j) = 24 * h + 6 * j := by simp only [boxOf]; omega_arith
  obtain hE := expSrc_lt (24 * h + 6 * j + t) (by omega_arith)
  rw [boxIn, getLsbD_ofBits, decide_eq_true ht, Bool.true_and, hx (6 * h + t) (by omega_arith) _ (by omega_arith),
    getLsbD_chunk _ _ (by simp only [boxOf]; omega_arith) ht, inG, ite_eq_left (by omega_arith), hb,
    show (6 * h + t) / 6 = h by omega_arith, show (6 * h + t) % 6 = t by omega_arith, show (6 * j + o) / 6 = j by omega_arith]
  simp only [xorBits_cons, xorBits_nil, Bool.xor_false, bitOf, inW, keyAtom]
  rw [Nat.div_eq_of_lt (show expSrc (24 * h + 6 * j + t) < 32 by omega_arith),
    Nat.mod_eq_of_lt (show expSrc (24 * h + 6 * j + t) < 32 by omega_arith), ite_eq_left rfl]
  congr 1
  rw [BitVec.getLsbD_append]
  by_cases h32 : 24 * h + 6 * j + t < 32
  · rw [ite_eq_left h32, ite_eq_left h32, show (32 + (24 * h + 6 * j + t)) / 32 = 1 by omega_arith,
      show (32 + (24 * h + 6 * j + t)) % 32 = 24 * h + 6 * j + t by omega_arith]
    rfl
  · rw [ite_eq_right h32, ite_eq_right h32, show (64 + (24 * h + 6 * j + t - 32)) / 32 = 2 by omega_arith,
      show (64 + (24 * h + 6 * j + t - 32)) % 32 = 24 * h + 6 * j + t - 32 by omega_arith,
      BitVec.getLsbD_setWidth, decide_eq_true (by omega_arith : 24 * h + 6 * j + t - 32 < 16), Bool.true_and]
    rfl

theorem pSrc_lt : ∀ j < 32, pSrc j < 32 := by lit_decide

theorem rCfg_s0 {s : State} (hok : Ok rCfg s) : Ok (sCfg 0) s :=
  ⟨fun k hk => hok.slotIn k (by simp only [sCfg, rCfg] at hk ⊢; omega_arith), fun k hk => absurd hk (by simp [sCfg]),
    by have := hok.slots; simp only [sCfg, rCfg] at this ⊢; omega_arith, fun k _ j hj => absurd hj (by simp [sCfg])⟩

/-- One round: `(L, R) := (R, L ⊕ f(R, K))` on `r7` and `r8`, with the round
key at `r9`. -/
theorem round_ok {s : State} (hok : Ok rCfg s) :
    ∃ s', runBlock isa round s = some s' ∧
      s'.gpr .r7 = s.gpr .r8 ∧
      s'.gpr .r8 = s.gpr .r7 ^^^ Spec.TripleDes.roundFunction (s.gpr .r8) (key48 s) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      Frame [slotRegion rCfg s] s.mem s'.mem := by
  have hsl := hok.slots
  simp only [rCfg] at hsl
  obtain hb10 : ∀ k ≤ 12, (s.gpr .r10).toNat + 4 * k + 4 ≤ 2 ^ 32 := fun k hk => by
    have := hok.slots; simp only [rCfg] at this; omega_arith
  obtain ⟨s₁, h₁, hx, rd₁, wr₁, sp₁, k₁, f₁⟩ := inputs_ok hok
  obtain r10₁ : s₁.gpr .r10 = s.gpr .r10 := k₁ .r10 (by simp [kept])
  obtain hok₁ : Ok rCfg s₁ := hok.congr r10₁ (k₁ .r9 (by simp [kept])) rd₁ wr₁
  obtain ⟨s₂, h₂, y₂, rd₂, wr₂, sp₂, k₂, f₂⟩ := sbox_ok (h := 0) (by decide) (rCfg_s0 hok₁)
  obtain r10₂ : s₂.gpr .r10 = s.gpr .r10 := (k₂ .r10 (by simp [kept])).trans r10₁
  -- The store of half 0's outputs.
  obtain w48 : InRegions s₂.wr (State.addr (s₂.gpr .r10 + BitVec.ofNat 32 48)) 4 := by
    rw [wr₂, r10₂, ← r10₁]; exact hok₁.slotIn 12 (by decide)
  let s₃ : State := { s₂ with mem := s₂.mem.writeW (State.addr (s₂.gpr .r10 + BitVec.ofNat 32 48)) (s₂.gpr .r0) }
  obtain h₃ : runBlock isa [.str .r0 .r10 48] s₂ = some s₃ := by
    rw [runBlock_cons, exec_str (by decide) w48, runStep_some, runBlock_nil]
  obtain hok₃ : Ok (sCfg 1) s₃ :=
    ⟨fun k hk => by
      show InRegions s₂.wr _ 4
      rw [wr₂, show s₃.gpr (sCfg 1).base = s₁.gpr .r10 from r10₂.trans r10₁.symm]
      exact hok₁.slotIn k (by simp only [sCfg, rCfg] at hk ⊢; omega_arith),
     fun k hk => absurd hk (by simp [sCfg]),
     by show (s₂.gpr .r10).toNat + 4 * 12 ≤ 2 ^ 32; rw [r10₂]; omega_arith,
     fun k _ j hj => absurd hj (by simp [sCfg])⟩
  obtain ⟨s₄, h₄, y₄, rd₄, wr₄, sp₄, k₄, f₄⟩ := sbox_ok (h := 1) (by decide) hok₃
  obtain r10₄ : s₄.gpr .r10 = s.gpr .r10 := (k₄ .r10 (by simp [kept])).trans r10₂
  obtain hok₄ : Ok oCfg s₄ :=
    ⟨fun k hk => by
      rw [wr₄]; show InRegions s₂.wr _ 4
      rw [wr₂, show s₄.gpr oCfg.base = s₁.gpr .r10 from r10₄.trans r10₁.symm]
      exact hok₁.slotIn k (by simp only [oCfg, rCfg] at hk ⊢; omega_arith),
     fun k hk => absurd hk (by simp [oCfg]),
     by show (s₄.gpr .r10).toNat + 4 * 13 ≤ 2 ^ 32; rw [r10₄]; omega_arith,
     fun k _ j hj => absurd hj (by simp [oCfg])⟩
  obtain ⟨s₅, h₅, o7, o8, rd₅, wr₅, sp₅, k₅, f₅⟩ := output_ok hok₄
  -- The slots through the S-boxes.
  obtain slot₃ : ∀ k, 6 ≤ k → k < 12 → slotW s₃ k = slotW s₁ k := fun k hk₁ hk₂ => by
    show (s₂.mem.writeW _ _).readW (wordAddr (s₂.gpr .r10) k) 32 = _
    rw [Mem.readW_writeW_sep (by
        rw [r10₂]
        have := slot_word_sep (s.gpr .r10) (j := k) (k := 12) (by omega_arith) (hb10 k (by omega_arith)) (hb10 12 (by decide))
        rwa [wordAddr] at this) (by decide), r10₂, ← r10₁]
    have := slot_frame (n := 6) (k := k) (b := s₁.gpr .r10) f₂ hk₁ (by rw [r10₁]; exact hb10 k (by omega_arith))
    exact this
  obtain slot12 : slotW s₄ 12 = s₂.gpr .r0 := by
    show s₄.mem.readW (wordAddr (s₄.gpr .r10) 12) 32 = _
    rw [r10₄, ← r10₂]
    have := slot_frame (n := 12) (k := 12) (b := s₃.gpr .r10) f₄ (by decide) (by rw [r10₂]; exact hb10 12 (by decide))
    rw [show s₃.gpr .r10 = s₂.gpr .r10 from rfl] at this
    rw [this]
    exact Mem.readW_writeW_self32 _ _ _
  obtain box₄ : ∀ p, boxIn 1 s₃ p = boxIn 1 s₁ p := fun p => by
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [boxIn, boxIn, getLsbD_ofBits, getLsbD_ofBits, slot₃ (6 * 1 + t) (by omega_arith) (by omega_arith)]
  obtain r0₄ : s₄.gpr .r7 = s.gpr .r7 ∧ s₄.gpr .r8 = s.gpr .r8 := by
    refine ⟨?_, ?_⟩
    · rw [k₄ .r7 (by simp), show s₃.gpr .r7 = s₂.gpr .r7 from rfl, k₂ .r7 (by simp), k₁ .r7 (by simp)]
    · rw [k₄ .r8 (by simp), show s₃.gpr .r8 = s₂.gpr .r8 from rfl, k₂ .r8 (by simp), k₁ .r8 (by simp)]
  refine ⟨s₅, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_⟩
  · rw [round, sboxes_eq, runBlock_append, runBlock_append, h₁, Option.bind_some, runBlock_append,
      runBlock_append, h₂, Option.bind_some, h₃, Option.bind_some, h₄, Option.bind_some, h₅]
  · apply BitVec.eq_of_getLsbD_eq
    intro p hp
    rw [o7 p hp, oG7]
    simp (config := {decide := true}) only [xorBits_cons, xorBits_nil, Bool.xor_false, bitOf, oW,
      show (64 + p) / 32 = 2 by omega_arith, show (64 + p) % 32 = p by omega_arith, ite_true, ite_false]
    rw [r0₄.2]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    obtain hu := pSrc_lt j hj
    rw [o8 j hj, oG8, ite_eq_left hj, BitVec.getLsbD_xor, getLsbD_roundFunction _ _ hj, xorBits_cons,
      xorBits_cons, xorBits_nil, Bool.xor_false]
    obtain hL : bitOf (oW s₄) (32 + j) = (s.gpr .r7).getLsbD j := by
      simp (config := {decide := true}) only [bitOf, oW, show (32 + j) / 32 = 1 by omega_arith,
        show (32 + j) % 32 = j by omega_arith, ite_true, ite_false]
      rw [r0₄.1]
    rw [hL, Bool.xor_comm]
    congr 1
    obtain ⟨b, hb, hbe⟩ : ∃ b, b < 4 ∧ pSrc j % 4 = b := ⟨_, Nat.mod_lt _ (by decide), rfl⟩
    by_cases hh : pSrc j / 4 < 4
    · -- Half 0, in slot 12.
      obtain hi : boxOf 0 (pSrc j / 4) = 7 - pSrc j / 4 := by simp [boxOf]
      obtain ho := off_lt4 0 (by decide) _ hh b hb
      obtain hpos : sAtom (pSrc j) = 96 + (6 * (pSrc j / 4) + off (boxOf 0 (pSrc j / 4)) b) := by
        rw [sAtom, outHalf, ite_eq_left hh, ite_eq_left rfl, outPos, hi, Nat.mod_eq_of_lt hh, hbe]
      obtain hbit : bitOf (oW s₄) (sAtom (pSrc j)) =
          (slotW s₄ 12).getLsbD (6 * (pSrc j / 4) + off (boxOf 0 (pSrc j / 4)) b) := by
        rw [hpos]
        simp (config := {decide := true}) only [bitOf, oW,
          show (96 + (6 * (pSrc j / 4) + off (boxOf 0 (pSrc j / 4)) b)) / 32 = 3 by omega_arith,
          show (96 + (6 * (pSrc j / 4) + off (boxOf 0 (pSrc j / 4)) b)) % 32 =
            6 * (pSrc j / 4) + off (boxOf 0 (pSrc j / 4)) b by omega_arith, ite_false]
      rw [hbit, slot12, y₂ _ hh b hb, boxIn_eq hx (by decide) hh ho, hi]
      simp only [hbe]
    · -- Half 1, in `r0`.
      obtain hh8 : pSrc j / 4 < 8 := by omega_arith
      obtain hm : pSrc j / 4 % 4 < 4 := Nat.mod_lt _ (by decide)
      obtain hi : boxOf 1 (pSrc j / 4 % 4) = 7 - pSrc j / 4 := by simp only [boxOf]; omega_arith
      obtain ho := off_lt4 1 (by decide) _ hm b hb
      obtain hpos : sAtom (pSrc j) = 6 * (pSrc j / 4 % 4) + off (boxOf 1 (pSrc j / 4 % 4)) b := by
        rw [sAtom, outHalf, ite_eq_right hh, ite_eq_right (by decide), outPos, hi, hbe]
      obtain hbit : bitOf (oW s₄) (sAtom (pSrc j)) =
          (s₄.gpr .r0).getLsbD (6 * (pSrc j / 4 % 4) + off (boxOf 1 (pSrc j / 4 % 4)) b) := by
        rw [hpos]
        simp (config := {decide := true}) only [bitOf, oW,
          Nat.div_eq_of_lt (show 6 * (pSrc j / 4 % 4) + off (boxOf 1 (pSrc j / 4 % 4)) b < 32 by omega_arith),
          Nat.mod_eq_of_lt (show 6 * (pSrc j / 4 % 4) + off (boxOf 1 (pSrc j / 4 % 4)) b < 32 by omega_arith),
          ite_true]
      rw [hbit, y₄ _ hm b hb, box₄, boxIn_eq hx (by decide) hm ho, hi]
      simp only [hbe]
  · rw [rd₅, rd₄]; exact rd₂.trans rd₁
  · rw [wr₅, wr₄]; exact wr₂.trans wr₁
  · rw [sp₅, sp₄]; exact sp₂.trans sp₁
  · rw [k₅ r hr, k₄ r (by simp [hr]), show s₃.gpr r = s₂.gpr r from rfl, k₂ r (by simp [hr]),
      k₁ r (by simp [hr])]
  · have R : ∀ (c : Cfg) (t : State), c.base = .r10 → c.slots ≤ 13 → t.gpr .r10 = s.gpr .r10 →
        ∀ r ∈ [slotRegion c t], ∃ r' ∈ [slotRegion rCfg s], Region.Sub r r' := fun c t hc hn ht r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [slotRegion, hc, ht]
      exact Region.sub_prefix (by simp only [rCfg]; omega_arith)
    obtain c12 : (slotRegion rCfg s).Contains (State.addr (s₂.gpr .r10 + BitVec.ofNat 32 48)) (32 / 8) := by
      rw [r10₂, show (48 : Nat) = 4 * 12 from rfl, ← wordAddr, wordAddr_eq _ (by omega_arith)]
      exact Offset.contains_base _ (by simp only [rCfg]; omega_arith) (by omega_arith)
    obtain f₃ : Frame [slotRegion rCfg s] s₂.mem s₃.mem :=
      (Frame.refl _ _).writeW (List.mem_singleton_self _) _ c12
    exact (((f₁.trans (f₂.sub (R _ _ rfl (by decide) r10₁))).trans f₃).trans
      (f₄.sub (R _ _ rfl (by decide) r10₂))).trans (f₅.sub (R _ _ rfl (by decide) r10₄))

end VG.Proof.CmacTripleDes.Arm

end

/-!
# TDEA on 32-bit ARM: the passes and the block

Untrusted: everything here is checked by Lean.

As on AArch64 (`Proof/CmacTripleDes/AArch64/Block.lean`): `block` encrypts
the 64-bit block in `r0:r1` with the key schedule at `r9` (`block_ok`): `IP`
into `r7` and `r8`, three passes of sixteen rounds (`pass_ok`, the round
keys `lr` bytes apart, the halves exchanged after each pass), and `IP⁻¹`.
During the block, `r9` points to slot `kpos p j` of the key schedule before
round `j` of pass `p`. The block uses every register but `r10`.
-/

@[expose] public section

namespace VG.Proof.CmacTripleDes.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Arm.Straight VG.Bitslice VG.Impl.CmacTripleDes
  VG.Impl.CmacTripleDes.Arm VG.Proof.CmacTripleDes

/-- What the block needs: the key schedule at `r9` readable, and the words
0–12 of the scratch buffer at `r10` writable, apart from it. -/
structure BlockPre (s : State) : Prop where
  sched : ∃ len, (⟨State.addr (s.gpr .r9), len⟩ : Region) ∈ s.rd ++ s.wr ∧ 384 ≤ len ∧
    (s.gpr .r9).toNat + len ≤ 2 ^ 32
  scr : ∃ len, (⟨State.addr (s.gpr .r10), len⟩ : Region) ∈ s.wr ∧ 52 ≤ len ∧
    (s.gpr .r10).toNat + len ≤ 2 ^ 32
  disj : Region.Disjoint ⟨State.addr (s.gpr .r10), 52⟩ ⟨State.addr (s.gpr .r9), 384⟩

/-- The block's words of the scratch buffer. -/
abbrev xR (s₀ : State) : Region := ⟨State.addr (s₀.gpr .r10), 52⟩

/-- What the block keeps. -/
structure Same (s₀ s : State) : Prop where
  r10 : s.gpr .r10 = s₀.gpr .r10
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [xR s₀] s₀.mem s.mem

/-- The key schedule. -/
abbrev sch (s₀ : State) : Spec.TripleDes.Schedule := Spec.TripleDes.scheduleAt s₀.mem (State.addr (s₀.gpr .r9))

theorem ok_at {s₀ s : State} (hp : BlockPre s₀) (h : Same s₀ s) {n : Nat} (hn : n < 48)
    (hk : s.gpr .r9 = s₀.gpr .r9 + BitVec.ofNat 32 (8 * n)) : Ok rCfg s := by
  obtain ⟨lR, hR, hRl, hRw⟩ := hp.sched
  obtain ⟨lX, hX, hXl, hXw⟩ := hp.scr
  refine ⟨fun k hk' => ?_, fun k hk' => ?_, ?_, fun k hk' j hj => ?_⟩
  · simp only [rCfg] at hk'
    rw [h.wr, show rCfg.base = .r10 from rfl, h.r10]
    exact in_off hX hXw (by omega_arith) (by omega_arith)
  · simp only [rCfg] at hk'
    rw [h.rd, h.wr, show rCfg.ext = .r9 from rfl, hk, wordAddr, add_ofNat_ofNat]
    exact in_off hR hRw (by omega_arith) (by omega_arith)
  · show (s.gpr .r10).toNat + 4 * 13 ≤ 2 ^ 32
    rw [h.r10]; omega_arith
  · simp only [rCfg] at hk' hj
    rw [show rCfg.base = .r10 from rfl, show rCfg.ext = .r9 from rfl, h.r10, hk, wordAddr, wordAddr,
      add_ofNat_ofNat]
    exact hp.disj.sep (contains_off (len := 52) (by omega_arith) (by omega_arith) (by omega_arith))
      (contains_off (len := 384) (by omega_arith) (by omega_arith) (by omega_arith))

theorem key_at {s₀ s : State} (hp : BlockPre s₀) (h : Same s₀ s) {n : Nat} (hn : n < 48)
    (hk : s.gpr .r9 = s₀.gpr .r9 + BitVec.ofNat 32 (8 * n)) : key48 s = ((sch s₀).getD n 0).setWidth 48 := by
  obtain ⟨lR, hR, hRl, hRw⟩ := hp.sched
  have hW := (s₀.gpr .r9).isLt
  rw [scheduleAt_getD _ _ hn, setWidth48_readW]
  have rd : ∀ d, d + 4 ≤ 384 → s.mem.readW (State.addr (s₀.gpr .r9 + BitVec.ofNat 32 d)) 32 =
      s₀.mem.readW (State.addr (s₀.gpr .r9 + BitVec.ofNat 32 d)) 32 := fun d hd =>
    h.frame.readW (r := ⟨State.addr (s₀.gpr .r9 + BitVec.ofNat 32 d), 4⟩) (Region.contains_self _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine (hp.disj.symm.sub_left ?_)
        rw [addr_add (by omega_arith)]
        exact Offset.sub_base _ (by omega_arith)) (by decide)
  have e0 : wordAddr (s.gpr .r9) 0 = State.addr (s₀.gpr .r9 + BitVec.ofNat 32 (8 * n)) := by
    rw [wordAddr, hk, add_ofNat_ofNat, show 8 * n + 4 * 0 = 8 * n by omega_arith]
  have e1 : wordAddr (s.gpr .r9) 1 = State.addr (s₀.gpr .r9 + BitVec.ofNat 32 (8 * n + 4)) := by
    rw [wordAddr, hk, add_ofNat_ofNat]
  rw [key48, keyLo, keyHi, e0, e1, rd _ (by omega_arith), rd _ (by omega_arith), addr_add (by omega_arith), addr_add (by omega_arith),
    BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The rounds of a pass -/

theorem roundTail_ok (s : State) :
    ∃ s', runBlock isa roundTail s = some s' ∧
      s'.gpr .r9 = s.gpr .r9 + s.gpr .lr ∧ s'.gpr .r11 = s.gpr .r11 - 1 ∧ s'.z = (s.gpr .r11 - 1 == 0) ∧
      (∀ r, r ≠ .r9 → r ≠ .r11 → s'.gpr r = s.gpr r) ∧
      s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [roundTail, runBlock_cons, runStep_some, exec,
      Op2.eval, Option.map_some]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, fun r h₁ h₂ => ?_, rfl, rfl, rfl, rfl⟩
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags, h₁, h₂]

theorem ofNat_sub_one {k : Nat} (hk : 1 ≤ k) (hk' : k < 2 ^ 32) :
    BitVec.ofNat 32 k - 1 = BitVec.ofNat 32 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_arith

theorem ofNat_beq_zero {k : Nat} (hk : k < 2 ^ 32) : (BitVec.ofNat 32 k == 0) = decide (k = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- The key schedule's slot before round `j` of pass `p`. -/
def kpos (p j : Nat) : Nat := if p % 2 = 1 then 16 * p + 15 - j else 16 * p + j

/-- The distance from one round key to the next in pass `p`. -/
def stride (p : Nat) : BitVec 32 := if p % 2 = 1 then BitVec.ofNat 32 (2 ^ 32 - 8) else BitVec.ofNat 32 8

theorem kpos_succ_addr (a : BitVec 32) {p j : Nat} (hp : p < 3) (hj : j < 16) :
    a + BitVec.ofNat 32 (8 * kpos p j) + stride p = a + BitVec.ofNat 32 (8 * kpos p (j + 1)) := by
  rw [BitVec.add_assoc, stride, kpos, kpos]
  congr 1
  split
  · rw [← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_arith
  · rw [← BitVec.ofNat_add]
    congr 1

/-- After `j` rounds of pass `p`, from the halves `lr`. -/
structure PInv (s₀ : State) (p : Nat) (lr : BitVec 32 × BitVec 32) (j : Nat) (s : State) : Prop where
  same : Same s₀ s
  r9 : s.gpr .r9 = s₀.gpr .r9 + BitVec.ofNat 32 (8 * kpos p j)
  str : s.gpr .lr = stride p
  r12 : s.gpr .r12 = BitVec.ofNat 32 (3 - p)
  r11 : s.gpr .r11 = BitVec.ofNat 32 (16 - j)
  halves : (s.gpr .r7, s.gpr .r8) = rounds (passKeys (sch s₀) p) j lr

theorem kpos_lt {p j : Nat} (hp : p < 3) (hj : j < 16) : kpos p j < 48 := by
  simp only [kpos]; split <;> omega_arith

theorem passKeys_at (s₀ : State) {p j : Nat} (hj : j < 16) :
    passKeys (sch s₀) p j = ((sch s₀).getD (kpos p j) 0).setWidth 48 := by
  rw [passKeys_eq _ hj, kpos]
  by_cases h : p % 2 = 1
  · rw [ite_eq_left h, ite_eq_left h, show 16 * p + (15 - j) = 16 * p + 15 - j by omega_arith]
  · rw [ite_eq_right h, ite_eq_right h]

/-- One round of pass `p`. -/
theorem roundStep_ok {s₀ : State} (hp : BlockPre s₀) {p : Nat} (hp3 : p < 3) {lr : BitVec 32 × BitVec 32}
    {j : Nat} (hj : j < 16) {s : State} (h : PInv s₀ p lr j s) :
    WP isa (.block (round ++ roundTail)) s fun s' => s'.z = decide (j + 1 = 16) ∧ PInv s₀ p lr (j + 1) s' := by
  rw [WP.block_append_iff]
  obtain ⟨s₁, h₁, e7, e8, rd₁, wr₁, sp₁, k₁, f₁⟩ := round_ok (ok_at hp h.same (kpos_lt hp3 hj) h.r9)
  refine WP.of_runBlock ⟨s₁, h₁, WP.of_runBlock ?_⟩
  obtain ⟨s₂, h₂, t9, t11, tz, tk, tsp, tm, trd, twr⟩ := roundTail_ok s₁
  have kk : ∀ r ∈ kept, s₁.gpr r = s.gpr r := k₁
  refine ⟨s₂, h₂, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [tz, kk .r11 (by simp [kept]), h.r11, ofNat_sub_one (by omega_arith) (by omega_arith), ofNat_beq_zero (by omega_arith)]
    exact decide_eq_decide.mpr (by omega_arith)
  · rw [tk .r10 (by decide) (by decide), kk .r10 (by simp [kept]), h.same.r10]
  · rw [tsp, sp₁, h.same.sp]
  · rw [trd, rd₁, h.same.rd]
  · rw [twr, wr₁, h.same.wr]
  · rw [tm]
    have hr : slotRegion rCfg s = xR s₀ := by
      simp only [slotRegion, xR]; rw [show rCfg.base = .r10 from rfl, h.same.r10]; rfl
    rw [hr] at f₁
    exact h.same.frame.trans f₁
  · rw [t9, kk .r9 (by simp [kept]), kk .lr (by simp [kept]), h.r9, h.str, kpos_succ_addr _ hp3 hj]
  · rw [tk .lr (by decide) (by decide), kk .lr (by simp [kept]), h.str]
  · rw [tk .r12 (by decide) (by decide), kk .r12 (by simp [kept]), h.r12]
  · rw [t11, kk .r11 (by simp [kept]), h.r11, ofNat_sub_one (by omega_arith) (by omega_arith)]
    congr 1
  · rw [rounds_succ, ← h.halves, tk .r7 (by decide) (by decide), tk .r8 (by decide) (by decide), e7, e8,
      key_at hp h.same (kpos_lt hp3 hj) h.r9, passKeys_at s₀ hj]

theorem eval_ne (s : State) : isa.eval .ne s = some !s.z := rfl

/-- Pass `p`: sixteen rounds from the halves `lr`. -/
theorem pass_ok {s₀ : State} (hp : BlockPre s₀) {p : Nat} (hp3 : p < 3) {lr : BitVec 32 × BitVec 32}
    {s : State} (h : Same s₀ s) (h9 : s.gpr .r9 = s₀.gpr .r9 + BitVec.ofNat 32 (8 * kpos p 0))
    (hlr : s.gpr .lr = stride p) (h12 : s.gpr .r12 = BitVec.ofNat 32 (3 - p))
    (hh : (s.gpr .r7, s.gpr .r8) = lr) :
    WP isa pass s (PInv s₀ p lr 16) := by
  refine WP.seq (WP.of_runBlock ⟨_, by
    simp only [runBlock_cons, exec, Op2.eval,
      ]
    rfl, ?_⟩)
  have g : ∀ r, r ≠ .r11 → (s.setReg .r11 16).gpr r = s.gpr r := fun r hr => gpr_setReg_of_ne _ _ hr
  have hI : PInv s₀ p lr 0 (s.setReg .r11 16) :=
    ⟨⟨by rw [g _ (by decide), h.r10], h.sp, h.rd, h.wr, h.frame⟩, by rw [g _ (by decide), h9],
      by rw [g _ (by decide), hlr], by rw [g _ (by decide), h12], by rw [gpr_setReg_self]; rfl,
      by rw [g _ (by decide), g _ (by decide), hh]; rfl⟩
  refine WP.loop (M := isa) (body := .block (round ++ roundTail)) (c := .ne) (Q := PInv s₀ p lr 16)
    (fun (n : Nat) (t : State) => ∃ j, n = 16 - j ∧ j < 16 ∧ PInv s₀ p lr j t) ?_ 16 _ ⟨0, rfl, by decide, hI⟩
  rintro n t ⟨j, rfl, hj, ht⟩
  refine WP.mono (roundStep_ok hp hp3 hj ht) fun t' ⟨z', h'⟩ => ?_
  by_cases hz : j + 1 = 16
  · left
    refine ⟨by rw [eval_ne, z']; simp [hz], ?_⟩
    rwa [hz] at h'
  · right
    exact ⟨by rw [eval_ne, z']; simp [hz], 16 - (j + 1), by omega_arith, j + 1, rfl, by omega_arith, h'⟩

/-! ## The passes -/

theorem passTail_ok (s : State) :
    ∃ s', runBlock isa passTail s = some s' ∧
      s'.gpr .r9 = s.gpr .r9 + (128 - s.gpr .lr) ∧ s'.gpr .lr = 0 - s.gpr .lr ∧
      s'.gpr .r7 = s.gpr .r8 ∧ s'.gpr .r8 = s.gpr .r7 ∧ s'.gpr .r12 = s.gpr .r12 - 1 ∧
      s'.z = (s.gpr .r12 - 1 == 0) ∧
      (∀ r, r ∉ [Reg.r0, .r7, .r8, .r9, .r12, .lr] → s'.gpr r = s.gpr r) ∧
      s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [passTail, mov, runBlock_cons, exec,
      Op2.eval]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags]
  · simp [State.setReg, subFlags]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [State.setReg, subFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]

/-- After `p` passes, from the block `x`. -/
structure OInv (s₀ : State) (x : BitVec 64) (p : Nat) (s : State) : Prop where
  same : Same s₀ s
  r9 : s.gpr .r9 = s₀.gpr .r9 + BitVec.ofNat 32 (8 * kpos p 0)
  str : s.gpr .lr = stride p
  r12 : s.gpr .r12 = BitVec.ofNat 32 (3 - p)
  halves : (s.gpr .r7, s.gpr .r8) = passes (sch s₀) p (split (Spec.TripleDes.permute Spec.TripleDes.ip x))

theorem kpos_tail_addr (a : BitVec 32) {p : Nat} (hp : p < 3) :
    a + BitVec.ofNat 32 (8 * kpos p 16) + (128 - stride p) = a + BitVec.ofNat 32 (8 * kpos (p + 1) 0) := by
  rw [BitVec.add_assoc]
  congr 1
  rcases (by omega_arith : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> decide

theorem stride_succ {p : Nat} (hp : p < 3) : 0 - stride p = stride (p + 1) := by
  rcases (by omega_arith : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> decide

/-- One pass and the exchange after it. -/
theorem passBody_ok {s₀ : State} (hp : BlockPre s₀) {x : BitVec 64} {p : Nat} (hp3 : p < 3) {s : State}
    (h : OInv s₀ x p s) :
    WP isa (.seq pass (.block passTail)) s fun s' => s'.z = decide (p + 1 = 3) ∧ OInv s₀ x (p + 1) s' := by
  refine WP.seq (WP.mono (pass_ok hp hp3 h.same h.r9 h.str h.r12 h.halves) fun s₁ h₁ => ?_)
  obtain ⟨s₂, h₂, t9, tlr, t7, t8, t12, tz, tk, tsp, tm, trd, twr⟩ := passTail_ok s₁
  refine WP.of_runBlock ⟨s₂, h₂, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [tz, h₁.r12, ofNat_sub_one (by omega_arith) (by omega_arith), ofNat_beq_zero (by omega_arith)]
    exact decide_eq_decide.mpr (by omega_arith)
  · rw [tk .r10 (by decide), h₁.same.r10]
  · rw [tsp, h₁.same.sp]
  · rw [trd, h₁.same.rd]
  · rw [twr, h₁.same.wr]
  · rw [tm]; exact h₁.same.frame
  · rw [t9, h₁.r9, h₁.str, kpos_tail_addr _ hp3]
  · rw [tlr, h₁.str, stride_succ hp3]
  · rw [t12, h₁.r12, ofNat_sub_one (by omega_arith) (by omega_arith)]
    congr 1
  · rw [t7, t8, passes, ← h₁.halves]
    rfl

/-- The three passes. -/
theorem passes_ok {s₀ : State} (hp : BlockPre s₀) {x : BitVec 64} {s : State} (h : OInv s₀ x 0 s) :
    WP isa (.loop (.seq pass (.block passTail)) .ne) s (OInv s₀ x 3) := by
  refine WP.loop (M := isa) (body := .seq pass (.block passTail)) (c := .ne) (Q := OInv s₀ x 3)
    (fun (n : Nat) (t : State) => ∃ p, n = 3 - p ∧ p < 3 ∧ OInv s₀ x p t) ?_ 3 _ ⟨0, rfl, by decide, h⟩
  rintro n t ⟨p, rfl, hp3, ht⟩
  refine WP.mono (passBody_ok hp hp3 ht) fun t' ⟨z', h'⟩ => ?_
  by_cases hz : p + 1 = 3
  · left
    refine ⟨by rw [eval_ne, z']; simp [hz], ?_⟩
    rwa [hz] at h'
  · right
    exact ⟨by rw [eval_ne, z']; simp [hz], 3 - (p + 1), by omega_arith, p + 1, rfl, by omega_arith, h'⟩

/-! ## `IP` and `IP⁻¹` -/

/-- Bit `b` of a block `hi ‖ lo`, as an atom: of `hi` (input word 0) or `lo`
(input word 1). -/
def xAtom (b : Nat) : Nat := if 32 ≤ b then b - 32 else 32 + b

/-- `IP`'s high half into `r7`, its low half into `r8`. -/
def ipG7 (t : Nat) : List Nat := if t < 32 then [xAtom (ipSrc (32 + t))] else []
def ipG8 (t : Nat) : List Nat := if t < 32 then [xAtom (ipSrc t)] else []

/-- No memory. -/
def zCfg : Cfg := { base := .r10, slots := 0, ext := .r9, exts := 0 }

theorem zCfg_ok (s : State) : Ok zCfg s :=
  ⟨fun k hk => absurd hk (by simp [zCfg]), fun k hk => absurd hk (by simp [zCfg]),
    by have := (s.gpr zCfg.base).isLt; simp only [zCfg] at this ⊢; omega_arith, fun k hk => absurd hk (by simp [zCfg])⟩

theorem frame_zCfg {s : State} {m m' : Mem} (h : Frame [slotRegion zCfg s] m m') : m' = m := by
  funext a
  exact h a fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; simp [slotRegion, zCfg, Region.Contains]

theorem ip_check :
    check (lanes 32 6) zCfg (linExt 2) ipCode (linEnv [(.r0, 0), (.r1, 1)])
      (linPost 6 [(.r7, ipG7), (.r8, ipG8)]) = true := by
  lit_decide

/-- `IP⁻¹(R ‖ L)` into `r0` (high word) and `r1` (low word), from `R` in `r7`
(input word 0) and `L` in `r8` (input word 1). -/
def fpG0 (t : Nat) : List Nat := if t < 32 then [xAtom (fpSrc (32 + t))] else []
def fpG1 (t : Nat) : List Nat := if t < 32 then [xAtom (fpSrc t)] else []

theorem fp_check :
    check (lanes 32 6) zCfg (linExt 2) fpCode (linEnv [(.r7, 0), (.r8, 1)])
      (linPost 6 [(.r0, fpG0), (.r1, fpG1)]) = true := by
  lit_decide

theorem ip_kept : [Reg.r9, .r10].all (fun r => ipCode.all fun i => !clobbers i r) = true := by lit_decide

theorem fp_kept : [Reg.r9, .r10].all (fun r => fpCode.all fun i => !clobbers i r) = true := by lit_decide

theorem ipSrc_lt : ∀ j < 64, ipSrc j < 64 := by lit_decide

theorem fpSrc_lt : ∀ j < 64, fpSrc j < 64 := by lit_decide

/-- A bit of `hi ‖ lo`. -/
theorem bit_xAtom (W : Nat → BitVec 32) {b : Nat} (hb : b < 64) :
    bitOf W (xAtom b) = (W 0 ++ W 1).getLsbD b := by
  rw [BitVec.getLsbD_append, xAtom]
  by_cases h : 32 ≤ b
  · rw [ite_eq_left h, ite_eq_right (by omega_arith), bitOf, Nat.div_eq_of_lt (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]
  · rw [ite_eq_right h, ite_eq_left (by omega_arith), bitOf, show (32 + b) / 32 = 1 by omega_arith,
      show (32 + b) % 32 = b by omega_arith]

theorem ip_ok (s : State) :
    ∃ s', runBlock isa ipCode s = some s' ∧
      (s'.gpr .r7, s'.gpr .r8) = split (Spec.TripleDes.permute Spec.TripleDes.ip (s.gpr .r0 ++ s.gpr .r1)) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.gpr .r9 = s.gpr .r9 ∧ s'.gpr .r10 = s.gpr .r10 ∧
      s'.mem = s.mem := by
  let W : Nat → BitVec 32 := fun i => if i = 0 then s.gpr .r0 else s.gpr .r1
  obtain ⟨s', hs', hout, hrd, hwr, hsp, hoth, hfr⟩ := linear_ok ip_check (zCfg_ok s) W
    (fun r i hri => by
      simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hri
      rcases hri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩)
    (fun j hj => absurd hj (by simp [zCfg]))
  refine ⟨s', hs', ?_, hrd, hwr, hsp, hoth _ (List.all_eq_true.mp ip_kept _ (by simp)),
    hoth _ (List.all_eq_true.mp ip_kept _ (by simp)), frame_zCfg hfr⟩
  have hx : W 0 ++ W 1 = s.gpr .r0 ++ s.gpr .r1 := rfl
  simp only [split, Prod.mk.injEq]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro t ht
  · rw [hout .r7 ipG7 (by simp) t ht, ipG7, ite_eq_left ht, xorBits_cons, xorBits_nil, Bool.xor_false,
      bit_xAtom W (ipSrc_lt _ (by omega_arith)), hx, BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and,
      BitVec.getLsbD_ushiftRight, getLsbD_permute _ _ (by decide) (show 32 + t < 64 by omega_arith)]
    rfl
  · rw [hout .r8 ipG8 (by simp) t ht, ipG8, ite_eq_left ht, xorBits_cons, xorBits_nil, Bool.xor_false,
      bit_xAtom W (ipSrc_lt _ (by omega_arith)), hx, BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and,
      getLsbD_permute _ _ (by decide) (show t < 64 by omega_arith)]
    rfl

theorem fp_ok (s : State) :
    ∃ s', runBlock isa fpCode s = some s' ∧
      s'.gpr .r0 ++ s'.gpr .r1 = Spec.TripleDes.permute Spec.TripleDes.fp (s.gpr .r7 ++ s.gpr .r8) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.gpr .r9 = s.gpr .r9 ∧ s'.gpr .r10 = s.gpr .r10 ∧
      s'.mem = s.mem := by
  let W : Nat → BitVec 32 := fun i => if i = 0 then s.gpr .r7 else s.gpr .r8
  obtain ⟨s', hs', hout, hrd, hwr, hsp, hoth, hfr⟩ := linear_ok fp_check (zCfg_ok s) W
    (fun r i hri => by
      simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hri
      rcases hri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩)
    (fun j hj => absurd hj (by simp [zCfg]))
  refine ⟨s', hs', ?_, hrd, hwr, hsp, hoth _ (List.all_eq_true.mp fp_kept _ (by simp)),
    hoth _ (List.all_eq_true.mp fp_kept _ (by simp)), frame_zCfg hfr⟩
  have hx : W 0 ++ W 1 = s.gpr .r7 ++ s.gpr .r8 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_append, getLsbD_permute _ _ (by decide) hj,
    show 64 - Spec.TripleDes.fp.getD (64 - 1 - j) 1 = fpSrc j from rfl]
  by_cases h32 : j < 32
  · rw [ite_eq_left h32, hout .r1 fpG1 (by simp) j h32, fpG1, ite_eq_left h32, xorBits_cons, xorBits_nil,
      Bool.xor_false, bit_xAtom W (fpSrc_lt _ hj), hx]
  · rw [ite_eq_right h32, hout .r0 fpG0 (by simp) (j - 32) (by omega_arith), fpG0, ite_eq_left (by omega_arith),
      xorBits_cons, xorBits_nil, Bool.xor_false, show 32 + (j - 32) = j by omega_arith, bit_xAtom W (fpSrc_lt _ hj), hx]

/-- TDEA encryption of the block in `r0:r1` (its high and low words) with the
key schedule at `r9`, into `r0:r1`. -/
theorem block_ok {s₀ : State} (hp : BlockPre s₀) :
    WP isa block s₀ fun s =>
      Same s₀ s ∧ s.gpr .r9 = s₀.gpr .r9 ∧
        s.gpr .r0 ++ s.gpr .r1 = tdes (sch s₀) (s₀.gpr .r0 ++ s₀.gpr .r1) := by
  obtain ⟨s₁, h₁, hal₁, rd₁, wr₁, sp₁, r9₁, r10₁, m₁⟩ := ip_ok s₀
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨s₁, h₁, WP.of_runBlock ⟨_, by
    simp (config := {decide := true}) only [runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval,
      Option.map_some, ite_true]
    rfl, ?_⟩⟩
  have g : ∀ r, r ≠ .r12 → r ≠ .lr → ((s₁.setReg .r12 3).setReg .lr 8).gpr r = s₁.gpr r := fun r h1 h2 => by
    rw [gpr_setReg_of_ne _ _ h2, gpr_setReg_of_ne _ _ h1]
  have hO : OInv s₀ (s₀.gpr .r0 ++ s₀.gpr .r1) 0 ((s₁.setReg .r12 3).setReg .lr 8) :=
    ⟨⟨by rw [g _ (by decide) (by decide), r10₁], sp₁, rd₁, wr₁,
      by show Frame [xR s₀] s₀.mem s₁.mem; rw [m₁]; exact Frame.refl _ _⟩,
      by rw [g _ (by decide) (by decide), r9₁]; simp [kpos],
      by rw [gpr_setReg_self]; rfl,
      by rw [gpr_setReg_of_ne _ _ (by decide), gpr_setReg_self]; rfl,
      by rw [g _ (by decide) (by decide), g _ (by decide) (by decide), hal₁]; rfl⟩
  refine WP.seq (WP.mono (passes_ok hp hO) fun s₃ h₃ => ?_)
  rw [WP.block_append_iff]
  let s₄ := s₃.setReg .r9 (s₃.gpr .r9 - 504)
  have h₄ : runBlock isa [.dp .sub .r9 .r9 (.imm 504)] s₃ = some s₄ := by
    simp (config := {decide := true}) only [runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval,
      Option.map_some, ite_true]
    rfl
  obtain ⟨s₅, h₅, ax₅, rd₅, wr₅, sp₅, r9₅, r10₅, m₅⟩ := fp_ok s₄
  have g₄ : ∀ r, r ≠ .r9 → s₄.gpr r = s₃.gpr r := fun r hr => gpr_setReg_of_ne _ _ hr
  refine WP.of_runBlock ⟨s₄, h₄, WP.of_runBlock ⟨s₅, h₅, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [r10₅, g₄ _ (by decide), h₃.same.r10]
  · rw [sp₅]; exact h₃.same.sp
  · rw [rd₅]; exact h₃.same.rd
  · rw [wr₅]; exact h₃.same.wr
  · rw [m₅]; exact h₃.same.frame
  · rw [r9₅, gpr_setReg_self, h₃.r9, show 8 * kpos 3 0 = 504 from rfl,
      show (504 : BitVec 32) = BitVec.ofNat 32 504 from rfl, BitVec.add_sub_cancel]
  · rw [ax₅, g₄ _ (by decide), g₄ _ (by decide), tdes_eq, ← h₃.halves]

/-- The key schedule is unchanged outside a frame. -/
theorem scheduleAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, (⟨p, 384⟩ : Region).Disjoint r) :
    Spec.TripleDes.scheduleAt m' p = Spec.TripleDes.scheduleAt m p := by
  apply Vector.ext
  intro n hn
  rw [← vgetD _ hn 0, ← vgetD _ hn 0, scheduleAt_getD _ _ hn, scheduleAt_getD _ _ hn]
  exact hf.readW (r := ⟨p + BitVec.ofNat 64 (8 * n), 8⟩) (Region.contains_self _ _)
    (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega_using [hn]))) (by decide)

/-! ## `vg_cmac_triple_des_block` -/

/-- The bytes of the scratch buffer where `blockFn` keeps registers. -/
abbrev xS (s₀ : State) : Region := ⟨State.addr (s₀.gpr .r10) + BitVec.ofNat 64 132, 28⟩

/-- `vg_cmac_triple_des_block`'s precondition: the key schedule, read only,
and the block's words and the saved registers' bytes of the scratch buffer,
written. -/
structure FnPre (s : State) : Prop where
  rd : s.rd = [⟨State.addr (s.gpr .r9), 384⟩]
  wr : s.wr = [xR s, xS s]
  schFit : (s.gpr .r9).toNat + 384 ≤ 2 ^ 32
  scrFit : (s.gpr .r10).toNat + 160 ≤ 2 ^ 32
  disj : Region.Disjoint (xR s) ⟨State.addr (s.gpr .r9), 384⟩
  disjS : Region.Disjoint (xS s) ⟨State.addr (s.gpr .r9), 384⟩

/-- The contract of `vg_cmac_triple_des_block`, an internal function. -/
def blockContract : Contract isa where
  pre := FnPre
  post s s' := s'.gpr .r0 ++ s'.gpr .r1 = tdes (sch s) (s.gpr .r0 ++ s.gpr .r1)
  pub _ _ := True

theorem blockSaved_slots : Spill.Slots 132 160 blockSaved := by decide

theorem blockFn_wp {s : State} (hp : FnPre s) :
    WP isa blockFn s fun s' => (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧
      s'.gpr .r0 ++ s'.gpr .r1 = tdes (sch s) (s.gpr .r0 ++ s.gpr .r1) := by
  obtain hin : ∀ d, 132 ≤ d → d + 4 ≤ 160 →
      InRegions s.wr (State.addr (s.gpr .r10) + BitVec.ofNat 64 d) 4 := fun d h₁ h₂ => by
    rw [hp.wr]
    exact ⟨xS s, List.mem_cons_of_mem _ List.mem_cons_self, Offset.contains _ h₁ (by omega_arith) (by decide)⟩
  refine WP.seq (WP.mono (Spill.save_block_ok blockSaved_slots hp.scrFit hin) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ => ?_)
  obtain sf₁ : Frame [⟨State.addr (s.gpr .r10) + BitVec.ofNat 64 132, 160 - 132⟩] s.mem s₁.mem := by
    rw [m₁]; exact Spill.saveMem_frame_slots blockSaved_slots _ _ _
  obtain bp : BlockPre s₁ :=
    { sched := ⟨384, by rw [rd₁, hp.rd, g₁]; exact List.mem_append_left _ List.mem_cons_self, Nat.le_refl _,
        by rw [g₁]; exact hp.schFit⟩
      scr := ⟨52, by rw [wr₁, hp.wr, g₁]; exact List.mem_cons_self, Nat.le_refl _,
        by rw [g₁]; omega_using [hp.scrFit]⟩
      disj := by rw [g₁]; exact hp.disj }
  refine WP.seq (WP.mono (block_ok bp) fun s₂ ⟨same₂, r9₂, ax₂⟩ => ?_)
  obtain sv₂ : Spill.Saved s₂.mem (State.addr (s.gpr .r10)) s.gpr blockSaved := by
    have h := Spill.saveMem_saved (State.addr (s.gpr .r10)) s.gpr s.mem blockSaved blockSaved_slots
    rw [← m₁] at h
    refine h.frame blockSaved_slots same₂.frame fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    rw [xR, g₁]
    exact Offset.disjoint_base _ (by decide) (by decide)
  obtain r10₂ : s₂.gpr .r10 = s.gpr .r10 := by rw [same₂.r10, g₁]
  refine WP.mono (Spill.restore_block_ok blockSaved_slots (by decide) (g := s.gpr) (by rw [r10₂]; exact hp.scrFit)
    (fun d h₁ h₂ => by
      rw [same₂.rd, same₂.wr, rd₁, wr₁, r10₂]
      obtain ⟨r, hr, hc⟩ := hin d h₁ h₂
      exact ⟨r, List.mem_append_right _ hr, hc⟩) (by rw [r10₂]; exact sv₂))
    fun s₃ ⟨hl, ho, _, _, _, _⟩ => ⟨fun r hr => ?_, ?_⟩
  · by_cases hm : r ∈ blockSaved.map Prod.fst
    · exact Spill.restored_reg hl hm
    · rw [ho r hm]
      obtain key : ∀ r ∈ preserved, r ∉ blockSaved.map Prod.fst → r = .r9 ∨ r = .r10 := by decide
      rcases key r hr hm with rfl | rfl
      · rw [r9₂, g₁]
      · exact r10₂
  · obtain hsch : sch s₁ = sch s := by
      show Spec.TripleDes.scheduleAt s₁.mem (State.addr (s₁.gpr .r9)) = Spec.TripleDes.scheduleAt s.mem _
      rw [g₁, scheduleAt_frame sf₁ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hp.disjS.symm]
    rw [ho .r0 (by decide), ho .r1 (by decide), ax₂, hsch, g₁]

theorem blockFn_correct (s : State) (hs : blockContract.pre s) :
    ∃ t s', Exec isa blockFn s t s' ∧ abiPreserved s s' ∧ blockContract.post s s' := by
  obtain ⟨t, s', he, hr, hq⟩ := blockFn_wp hs
  exact ⟨t, s', he, ⟨hr, VG.Arm.Exec.sp he⟩, hq⟩

/-- What a call of the block needs: `BlockPre`, with 160 bytes of scratch
buffer. -/
structure CallPre (s : State) : Prop where
  sched : ∃ len, (⟨State.addr (s.gpr .r9), len⟩ : Region) ∈ s.rd ++ s.wr ∧ 384 ≤ len ∧
    (s.gpr .r9).toNat + len ≤ 2 ^ 32
  scr : ∃ len, (⟨State.addr (s.gpr .r10), len⟩ : Region) ∈ s.wr ∧ 160 ≤ len ∧
    (s.gpr .r10).toNat + len ≤ 2 ^ 32
  disj : Region.Disjoint ⟨State.addr (s.gpr .r10), 160⟩ ⟨State.addr (s.gpr .r9), 384⟩

/-- What a call of the block keeps. -/
structure CSame (s₀ s : State) : Prop where
  r10 : s.gpr .r10 = s₀.gpr .r10
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [xR s₀, xS s₀] s₀.mem s.mem

/-- TDEA encryption of the block in `r0:r1` by a call of
`vg_cmac_triple_des_block`. -/
theorem blockCall_ok {s₀ : State} (hp : CallPre s₀) :
    WP isa blockCall s₀ fun s =>
      CSame s₀ s ∧ s.gpr .r9 = s₀.gpr .r9 ∧
        s.gpr .r0 ++ s.gpr .r1 = tdes (sch s₀) (s₀.gpr .r0 ++ s₀.gpr .r1) := by
  obtain ⟨lR, hR, hRl, hRw⟩ := hp.sched
  obtain ⟨lX, hX, hXl, hXw⟩ := hp.scr
  obtain e9 : s₀.callEntry.gpr .r9 = s₀.gpr .r9 := State.callEntry_gpr _ (by decide)
  obtain e10 : s₀.callEntry.gpr .r10 = s₀.gpr .r10 := State.callEntry_gpr _ (by decide)
  obtain sX : ∀ {d n}, d + n ≤ 160 → ∃ off, State.addr (s₀.gpr .r10) + BitVec.ofNat 64 d =
      State.addr (s₀.gpr .r10) + BitVec.ofNat 64 off ∧ off + n ≤ lX := fun {d n} h => ⟨d, rfl, by omega_arith⟩
  refine WP.call (k := blockContract) blockFn_correct
    (rd := [⟨State.addr (s₀.gpr .r9), 384⟩]) (wr := [xR s₀, xS s₀]) ?_ ?_ ?_ ?_
  · exact { rd := by rw [State.withRegions_rd, State.withRegions_gpr, e9]
            wr := by rw [State.withRegions_wr, xR, xS, xR, xS, State.withRegions_gpr, e10]
            schFit := by rw [State.withRegions_gpr, e9]; omega_arith
            scrFit := by rw [State.withRegions_gpr, e10]; omega_arith
            disj := by
              rw [xR, State.withRegions_gpr, e9, e10]
              exact hp.disj.sub_left (Region.sub_prefix (by decide))
            disjS := by
              rw [xS, State.withRegions_gpr, e9, e10]
              exact hp.disj.sub_left (Offset.sub_base _ (by decide)) }
  · refine Covers.of_sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, hR, 0, (BitVec.add_zero _).symm, by show 0 + 384 ≤ lR; omega_arith⟩
    · exact ⟨_, List.mem_append_right _ hX, 0, (BitVec.add_zero _).symm, by show 0 + 52 ≤ lX; omega_arith⟩
    · exact ⟨_, List.mem_append_right _ hX, 132, rfl, by show 132 + 28 ≤ lX; omega_arith⟩
  · refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hX, 0, (BitVec.add_zero _).symm, by show 0 + 52 ≤ lX; omega_arith⟩
    · exact ⟨_, hX, 132, rfl, by show 132 + 28 ≤ lX; omega_arith⟩
  · intro s' rd' wr' sp' fr regs _ post
    refine ⟨⟨regs .r10 (by decide) (by decide), sp', rd', wr', fr⟩, regs .r9 (by decide) (by decide), ?_⟩
    simp only [blockContract, sch, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
      State.callEntry_gpr _ (by decide : Reg.r0 ∉ linkRegs), State.callEntry_gpr _ (by decide : Reg.r1 ∉ linkRegs),
      e9] at post
    exact post

end VG.Proof.CmacTripleDes.Arm
