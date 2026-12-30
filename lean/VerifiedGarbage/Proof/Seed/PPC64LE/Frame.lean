module

public import VerifiedGarbage.Spec.Seed.Contract
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Impl.Seed.PPC64LE.ExpandKey
public import VerifiedGarbage.Impl.Seed.PPC64LE.Modes
public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.Proof.Seed.Scratch
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Seed.PPC64LE.Verified
import VerifiedGarbage.Proof.Seed.ModeBytes
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Seed.PPC64LE.Lit
meta import VerifiedGarbage.Impl.Seed.PPC64LE.Modes
meta import VerifiedGarbage.Proof.Seed.Scratch
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.Seed.PPC64LE.Verified
meta import VerifiedGarbage.Proof.Seed.ModeBytes
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Call
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Seed.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.TCB.PPC64LE.Isa
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Impl.Seed.PPC64LE.ExpandKey
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
public import VerifiedGarbage.Proof.Seed.PPC64LE.Ecb
public import VerifiedGarbage.Proof.Seed.KeySchedule
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Seed.Memory
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Seed.SboxLit
import VerifiedGarbage.Proof.Framework.PPC64LE.Straight
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Spec.Seed
meta import VerifiedGarbage.Proof.Seed.PPC64LE.Ecb
meta import VerifiedGarbage.Proof.Seed.KeySchedule
meta import VerifiedGarbage.Proof.Framework.PlainSimp
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Seed.Memory
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Seed.SboxLit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Straight
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Spec.Seed
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.VBlocks.PPC64LE.Copy
/-!
# SEED's key schedule on PPC64LE

`expandKey_wp`: `r6` and `r7` hold the key words of the round (`keyWords`) and
`r8` its constant, and every step of the loop writes the round keys of two
rounds (`keyPair_run`), `G` of the four words that `keyInputs_run` computes.
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd VG.Impl.Seed.PPC64LE VG.Proof.Seed
open VG.Impl.Aes.PPC64LE (shrI rorI)
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

theorem hi_append (a b : BitVec 32) : ((a ++ b) >>> 32).setWidth 32 = a := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  simp [show ¬ (32 + i < 32) by omega_using [], hi]

theorem split64 (t : BitVec 64) : t.extractLsb' 32 32 ++ t.setWidth 32 = t := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  split <;> simp_all <;> (congr 1; omega_arith)

theorem ror56 (t : BitVec 64) : t.rotateRight 56 = t.rotateLeft 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]

/-- The key words `k` as `r6` and `r7` hold them. -/
def kx (k : Quad) : BitVec 64 := k.1 ++ k.2.1
def ky (k : Quad) : BitVec 64 := k.2.2.1 ++ k.2.2.2

theorem key_even {j : Nat} (h : j % 2 = 0) (key : Spec.Seed.Block) : kx (keyWords key (j + 1)) = (kx (keyWords key j)).rotateRight 8 ∧
    ky (keyWords key (j + 1)) = ky (keyWords key j) := by
  rw [keyWords, keyStep, ite_eq_left h]
  exact ⟨split64 _, rfl⟩

theorem key_odd {j : Nat} (h : ¬ j % 2 = 0) (key : Spec.Seed.Block) : kx (keyWords key (j + 1)) = kx (keyWords key j) ∧
    ky (keyWords key (j + 1)) = (ky (keyWords key j)).rotateRight 56 := by
  rw [keyWords, keyStep, ite_eq_right h, ror56]
  exact ⟨rfl, split64 _⟩

theorem low_add (a b : BitVec 64) : (a + b).setWidth 32 = a.setWidth 32 + b.setWidth 32 := BitVec.setWidth_add _ _ (by decide)

theorem low_sub (a b : BitVec 64) : (a - b).setWidth 32 = a.setWidth 32 - b.setWidth 32 := by
  rw [BitVec.sub_eq_add_neg, low_add, BitVec.setWidth_neg_of_le (by decide), ← BitVec.sub_eq_add_neg]

/-- The two inputs in one register. -/
theorem or_cat (a b : BitVec 64) : ((a.setWidth 32 >>> 0).setWidth 64 : BitVec 64) ||| b <<< 32 = b.setWidth 32 ++ a.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 32
  · simp only [h, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, ite_true]
  · simp only [h, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, ite_false,
      show i - 32 < 32 by omega_using [hi], decide_true]

/-- `KC` of round `j + 1`, from round `j`'s. -/
theorem kc_succ : ∀ j < 15, (Spec.Seed.kc.getD j 0).rotateRight 31 = Spec.Seed.kc.getD (j + 1) 0 := by decide

theorem gInput_pair (key : Spec.Seed.Block) (j : Nat) :
    gInput key (2 * j) = (keyWords key j).1 + (keyWords key j).2.2.1 - Spec.Seed.kc.getD j 0 ∧
    gInput key (2 * j + 1) = (keyWords key j).2.1 - (keyWords key j).2.2.2 + Spec.Seed.kc.getD j 0 := by
  constructor
  · simp only [gInput, show 2 * j / 2 = j by omega_using [], show 2 * j % 2 = 0 by omega_using [], ite_true]
  · simp only [gInput, show (2 * j + 1) / 2 = j by omega_using [], show (2 * j + 1) % 2 = 1 by omega_using []]
    rfl

/-- Round `j + 1`'s inputs of `G`. -/
theorem keyInputs_run {key : Spec.Seed.Block} {j : Nat} {s : State} (h6 : s.gpr .r6 = kx (keyWords key j))
    (h7 : s.gpr .r7 = ky (keyWords key j)) (h8 : (s.gpr .r8).setWidth 32 = Spec.Seed.kc.getD j 0) :
    ∃ t, runBlock isa keyInputs s = some t ∧ Same [.r8, .r10, .r11] [] s t ∧ t.mem = s.mem ∧
      t.gpr .r10 = gInput key (2 * j + 1) ++ gInput key (2 * j) ∧
      (t.gpr .r8).setWidth 32 = (Spec.Seed.kc.getD j 0).rotateRight 31 := by
  let a := s.write .r10 (s.gpr .r6 >>> 32)
  let b := a.write .r11 (a.gpr .r7 >>> 32)
  let c := b.write .r10 (b.gpr .r10 + b.gpr .r11)
  let d := c.write .r10 (c.gpr .r10 - c.gpr .r8)
  let e := d.write .r10 (((d.gpr .r10).setWidth 32 >>> 0).setWidth 64)
  let f := e.write .r11 (e.gpr .r6 - e.gpr .r7)
  let g := f.write .r11 (f.gpr .r11 + f.gpr .r8)
  let i := g.write .r11 (g.gpr .r11 <<< 32)
  let k := i.write .r10 (i.gpr .r10 ||| i.gpr .r11)
  let l := k.write .r8 ((((k.gpr .r8).setWidth 32).rotateRight 31).setWidth 64)
  have o : ∀ r, r ≠ .r10 → r ≠ .r11 → k.gpr r = s.gpr r ∧ f.gpr r = s.gpr r ∧ e.gpr r = s.gpr r ∧ c.gpr r = s.gpr r ∧
      a.gpr r = s.gpr r := fun r h10 h11 => by
    simp only [k, i, g, f, e, d, c, b, a, gpr_write, h10, h11, ite_false, and_self]
  have d10 : d.gpr .r10 = s.gpr .r6 >>> 32 + s.gpr .r7 >>> 32 - s.gpr .r8 := by
    have b10 : b.gpr .r10 = s.gpr .r6 >>> 32 := (gpr_write_of_ne a (r := .r11) (r' := .r10) _ (by decide)).trans (gpr_write_self s _ _)
    have b11 : b.gpr .r11 = s.gpr .r7 >>> 32 :=
      (gpr_write_self a _ _).trans (by rw [(o _ (by decide) (by decide)).2.2.2.2])
    have c10 : c.gpr .r10 = b.gpr .r10 + b.gpr .r11 := gpr_write_self b _ _
    rw [gpr_write_self, (o .r8 (by decide) (by decide)).2.2.2.1, c10, b10, b11]
  have g11 : g.gpr .r11 = s.gpr .r6 - s.gpr .r7 + s.gpr .r8 := by
    rw [gpr_write_self, gpr_write_self, (o .r8 (by decide) (by decide)).2.1, (o .r6 (by decide) (by decide)).2.2.1,
      (o .r7 (by decide) (by decide)).2.2.1]
  have i10 : i.gpr .r10 = ((d.gpr .r10).setWidth 32 >>> 0).setWidth 64 := by
    rw [gpr_write_of_ne g _ (by decide), gpr_write_of_ne f _ (by decide), gpr_write_of_ne e _ (by decide), gpr_write_self]
  have i11 : i.gpr .r11 = g.gpr .r11 <<< 32 := gpr_write_self g _ _
  refine ⟨l, by
    rw [keyInputs, runBlock_cons, shrI, exec_lsr_d (by decide), runStep_some, runBlock_cons, shrI, exec_lsr_d (by decide), runStep_some,
      runBlock_cons, exec_add, runStep_some, runBlock_cons, exec_sub, runStep_some, runBlock_cons, exec_lsr_w (by decide), runStep_some,
      runBlock_cons, exec_sub, runStep_some, runBlock_cons, exec_add, runStep_some, runBlock_cons, exec_lsl (by decide), runStep_some,
      runBlock_cons, exec_logic, runStep_some, runBlock_cons, exec_rotr_w (by decide), runStep_some, runBlock_nil],
    ⟨fun r hr => ?_, fun x _ => ?_, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [gpr_write_of_ne k _ hr.1, (o r hr.2.1 hr.2.2).1]
  · cases x <;> rfl
  · rw [gpr_write_of_ne k _ (by decide), gpr_write_self, i10, i11, or_cat, d10, g11]
    simp only [low_add, low_sub, h6, h7, h8, kx, ky, hi_append, BitVec.setWidth_append_eq_right, gInput_pair]
  · rw [gpr_write_self, (o _ (by decide) (by decide)).1, h8]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)

/-- `mtvsrd`, as far as the high doubleword goes. -/
theorem mtvsrd_run (s : State) (d : VReg) (n : Reg) : ∃ t, exec (.mtvsrd d n) s = some t ∧ Same [] [.v d] s t ∧ t.mem = s.mem ∧
    vword (t.readX (.v d)) 0 = (s.gpr n).extractLsb' 32 32 ∧ vword (t.readX (.v d)) 1 = (s.gpr n).extractLsb' 0 32 := by
  let v := s.gpr n ++ s.undef (s.unknowns 0) (s.gpr n) (s.vpr d)
  have sv := Same.writeX s (.v d) v
  refine ⟨_, exec_mtvsrd, ⟨sv.gpr, fun y hy => (by cases y <;> rfl : _ = (s.writeX (.v d) v).readX y).trans (sv.vec y hy),
    rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  have e : ({ s.writeV d v with unknowns := fun i => s.unknowns (i + 1) } : State).readX (.v d) = v := readX_writeX_self s (.v d) v
  rw [e]
  exact vword_hi _ _

theorem cat_words (a b : BitVec 32) : (a ++ b).extractLsb' 32 32 = a ∧ (a ++ b).extractLsb' 0 32 = b := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append,
      show ¬ 32 + i < 32 by omega_using [], ite_false, Nat.add_sub_cancel_left]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append, Nat.zero_add, ite_true]

/-! ## The loop -/

/-- The registers the key schedule writes. -/
def keyGs : List Reg := [.r4, .r6, .r7, .r8, .r9, .r10, .r11]
def keyXs : List VSR := .v .v5 :: (consts ++ tmps)

/-- After `m` times two rounds: `8 - m` are left. -/
structure KInv (s : State) (S : Addr) (key : Spec.Seed.Block) (m : Nat) (t : State) : Prop where
  same : Same keyGs keyXs s t
  frame : Frame [⟨S, 128⟩] s.mem t.mem
  regs : Regs t.readX
  hi : TabOk (t.readX (.v .v5)) ctlHi
  r4 : t.gpr .r4 = S + BitVec.ofNat 64 (16 * m)
  r9 : t.gpr .r9 = BitVec.ofNat 64 (8 - m)
  r6 : t.gpr .r6 = kx (keyWords key (2 * m))
  r7 : t.gpr .r7 = ky (keyWords key (2 * m))
  r8 : m < 8 → (t.gpr .r8).setWidth 32 = Spec.Seed.kc.getD (2 * m) 0
  sched : ∀ i < 4 * m, t.mem.readW (S + BitVec.ofNat 64 (4 * i)) 32 = Spec.Seed.g (gInput key i)

theorem keyPair_run {s t : State} {S : Addr} {key : Spec.Seed.Block} (hw : (⟨S, 128⟩ : Region) ∈ s.wr) {m : Nat} (hm : m < 8)
    (h : KInv s S key m t) : ∃ u, runBlock isa keyPair t = some u ∧ KInv s S key (m + 1) u := by
  -- the first round
  obtain ⟨a, ea, sa, ma, a10, a8⟩ := keyInputs_run h.r6 h.r7 (h.r8 hm)
  obtain ⟨b, eb, sb, mb, b0, b1⟩ := mtvsrd_run a .v0 .r10
  rw [a10, (cat_words _ _).1] at b0
  rw [a10, (cat_words _ _).2] at b1
  let c := b.write .r6 ((b.gpr .r6).rotateRight 8)
  have sac : Same [.r6, .r8, .r10, .r11] [.v .v0] t c := (sa.imp (by decide) nil_sub).trans ((sb.imp nil_sub fun _ h => h).trans
    ((Same.write b _ _).imp (by decide) nil_sub))
  have xc : ∀ x, c.readX x = b.readX x := fun x => readX_write b _ _ x
  have c6 : c.gpr .r6 = kx (keyWords key (2 * m + 1)) := by
    rw [gpr_write_self, sb.gpr _ List.not_mem_nil, sa.gpr _ (by decide), h.r6, (key_even (j := 2 * m) (by omega_using []) key).1]
  have c7 : c.gpr .r7 = ky (keyWords key (2 * m + 1)) := by
    rw [sac.gpr _ (by decide), h.r7, (key_even (j := 2 * m) (by omega_using []) key).2]
  have c8 : (c.gpr .r8).setWidth 32 = Spec.Seed.kc.getD (2 * m + 1) 0 := by
    rw [gpr_write_of_ne b _ (by decide), sb.gpr _ List.not_mem_nil, a8, kc_succ _ (by omega_using [hm])]
  -- the second
  obtain ⟨d, ed, sd, md, d10, d8⟩ := keyInputs_run c6 c7 c8
  obtain ⟨e, ee, se, me, e0, e1⟩ := mtvsrd_run d .v1 .r10
  rw [d10, (cat_words _ _).1] at e0
  rw [d10, (cat_words _ _).2] at e1
  let f := e.write .r7 ((e.gpr .r7).rotateRight 56)
  have sf : Same [.r6, .r7, .r8, .r10, .r11] [.v .v0, .v .v1] t f := (sac.imp (by decide) (by decide)).trans ((sd.imp (by decide) nil_sub).trans
    ((se.imp nil_sub (by decide)).trans ((Same.write e _ _).imp (by decide) nil_sub)))
  have xf : ∀ x, f.readX x = e.readX x := fun x => readX_write e _ _ x
  have f6 : f.gpr .r6 = kx (keyWords key (2 * m + 1 + 1)) := by
    rw [gpr_write_of_ne e _ (by decide), se.gpr _ List.not_mem_nil, sd.gpr _ (by decide), c6, (key_odd (j := 2 * m + 1) (by omega_using []) key).1]
  have f7 : f.gpr .r7 = ky (keyWords key (2 * m + 1 + 1)) := by
    rw [gpr_write_self, se.gpr _ List.not_mem_nil, sd.gpr _ (by decide), c7, (key_odd (j := 2 * m + 1) (by omega_using []) key).2]
  have f8 : m + 1 < 8 → (f.gpr .r8).setWidth 32 = Spec.Seed.kc.getD (2 * (m + 1)) 0 := fun h8 => by
    rw [gpr_write_of_ne e _ (by decide), se.gpr _ List.not_mem_nil, d8, kc_succ _ (by omega_using [h8])]; rfl
  have v0 : f.readX (.v .v0) = b.readX (.v .v0) := by
    rw [xf, se.vec _ (by decide), sd.vec _ List.not_mem_nil, xc]
  -- `G`
  let g := f.writeX (.v .v0) (permV (f.readX (.v .v0)) (f.readX (.v .v1)) (f.readX (.v .v5)))
  have sg : Same [.r6, .r7, .r8, .r10, .r11] [.v .v0, .v .v1] t g := sf.trans ((Same.writeX f _ _).imp nil_sub (by decide))
  have gc : ∀ x, x ∈ VSR.v .v5 :: consts → g.readX x = t.readX x := fun x hx => sg.vec x fun hm =>
    (show ∀ x ∈ VSR.v .v5 :: consts, x ∉ [VSR.v .v0, .v .v1] by decide) x hx hm
  have rg : Regs g.readX := h.regs.congr fun x hx => gc x (List.mem_cons_of_mem _ hx)
  have g0 : ∀ i < 4, vword (g.readX (.v .v0)) (i ^^^ 1) = gInput key (4 * m + i) := by
    have p := fun i hi => permHi (c := f.readX (.v .v5)) (by rw [sf.vec _ (by decide)]; exact h.hi) (f.readX (.v .v0)) (f.readX (.v .v1)) (i := i) hi
    intro i hi
    rw [readX_writeX_self, v0, xf]
    rw [v0, xf] at p
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact (p 1 (by decide)).trans (b1.trans (congrArg _ (by omega_using [])))
    · exact (p 0 (by decide)).trans (b0.trans (congrArg _ (by omega_using [])))
    · exact (p 3 (by decide)).trans (e1.trans (congrArg _ (by omega_using [])))
    · exact (p 2 (by decide)).trans (e0.trans (congrArg _ (by omega_using [])))
  obtain ⟨k, ek, sk, mk, vk⟩ := (gV_run rg).same
  have hk : Same keyGs keyXs t k := (sg.imp (by decide) (by decide)).trans (sk.imp nil_sub (by decide))
  -- the store
  let l := k.write .r11 (BitVec.ofNat 64 0)
  have l4 : l.gpr .r4 + l.gpr .r11 = S + BitVec.ofNat 64 (16 * m) := by
    rw [gpr_write_self, gpr_write_of_ne k _ (by decide), sk.gpr _ List.not_mem_nil, sg.gpr _ (by decide), h.r4]; exact BitVec.add_zero _
  have en := exec_stxvd2x .v0 .r4 .r11 l (by decide) (by
    rw [l4]; show InRegions k.wr _ _; rw [hk.wr, h.same.wr]
    exact ⟨_, hw, VG.Offset.contains_base _ (by omega_using [hm]) (by omega_using [hm])⟩)
  rw [l4] at en
  have ml : l.mem = t.mem := mk.trans ((OnlyX.writeX f _ _).mem.trans (me.trans (md.trans (mb.trans ma))))
  have xl : l.vpr .v0 = k.readX (.v .v0) := rfl
  rw [ml, xl] at en
  let M := t.mem.write (S + BitVec.ofNat 64 (16 * m)) 16 (swapDwords (k.readX (.v .v0)))
  let n : State := { l with mem := M }
  let o := n.write .r4 (n.gpr .r4 + BitVec.ofNat 64 16)
  let q := o.write .r9 (o.gpr .r9 - BitVec.ofNat 64 1)
  have sq : Same keyGs keyXs t q := ((hk.trans ((Same.write k _ _).imp (by decide) nil_sub)).mem M).trans
    (((Same.write n _ _).imp (by decide) nil_sub).trans ((Same.write o _ _).imp (by decide) nil_sub))
  have xq : ∀ x, q.readX x = k.readX x := fun x =>
    (readX_write o _ _ x).trans ((readX_write n _ _ x).trans ((by cases x <;> rfl : n.readX x = l.readX x).trans (readX_write k _ _ x)))
  have cq : ∀ x, x ∈ VSR.v .v5 :: consts → q.readX x = t.readX x := fun x hx =>
    (xq x).trans ((sk.vec x ((show ∀ x ∈ VSR.v .v5 :: consts, x ∉ tmps by decide) x hx)).trans (gc x hx))
  have gq : ∀ r, r ≠ .r4 → r ≠ .r9 → r ≠ .r11 → q.gpr r = f.gpr r := fun r h4 h9 h11 => by
    rw [gpr_write_of_ne o _ h9, gpr_write_of_ne n _ h4]
    exact (gpr_write_of_ne k _ h11).trans ((sk.gpr _ List.not_mem_nil).trans (congrFun (OnlyX.writeX f _ _).gpr r))
  have fq : Frame [⟨S + BitVec.ofNat 64 (16 * m), 16⟩] t.mem q.mem :=
    (Frame.refl _ _).write List.mem_cons_self _ (Region.contains_self _ _)
  refine ⟨q, ?_, h.same.trans sq, h.frame.trans (fq.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩), h.regs.congr fun x hx => ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun i hi => ?_⟩
  · refine run_append (run_append (run_append (run_append (run_append (run_append ea (b := [_, _]) (u := c) ?_) ed) (b := [_, _]) (u := f) ?_)
      (b := [_]) (u := g) ?_) ek) ?_
    · rw [runBlock_cons, eb, runStep_some, runBlock_cons, rorI, exec_rotr_d (by decide), runStep_some, runBlock_nil]
    · rw [runBlock_cons, ee, runStep_some, runBlock_cons, rorI, exec_rotr_d (by decide), runStep_some, runBlock_nil]
    · rw [runBlock_cons, exec_perm, runStep_some, runBlock_nil]
    · rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, en, runStep_some, runBlock_cons,
        exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  · rw [List.mem_singleton.mp hr]; exact VG.Offset.sub_base _ (by omega_using [hm])
  · exact cq x (List.mem_cons_of_mem _ hx)
  · rw [cq _ List.mem_cons_self]; exact h.hi
  · rw [gpr_write_of_ne o _ (by decide), gpr_write_self, show n.gpr .r4 = t.gpr .r4 from
      (gpr_write_of_ne k (r := .r11) (r' := .r4) (BitVec.ofNat 64 0) (by decide)).trans ((sk.gpr _ List.not_mem_nil).trans (sg.gpr _ (by decide))), h.r4, VG.Offset.add_add,
      show 16 * m + 16 = 16 * (m + 1) by omega_using []]
  · rw [gpr_write_self, gpr_write_of_ne n _ (by decide), show n.gpr .r9 = t.gpr .r9 from
      (gpr_write_of_ne k (r := .r11) (r' := .r9) (BitVec.ofNat 64 0) (by decide)).trans ((sk.gpr _ List.not_mem_nil).trans (sg.gpr _ (by decide))), h.r9,
      VG.Offset.ofNat_sub_ofNat (by omega_using [hm]), show 8 - m - 1 = 8 - (m + 1) by omega_using []]
  · rw [gq _ (by decide) (by decide) (by decide), f6]; rfl
  · rw [gq _ (by decide) (by decide) (by decide), f7]; rfl
  · rw [gq _ (by decide) (by decide) (by decide)]; exact f8
  · by_cases h4 : i < 4 * m
    · rw [← h.sched i h4]
      refine fq.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      rw [List.mem_singleton.mp hr]
      exact VG.Offset.disjoint _ (by omega_using [h4]) (by omega_using [h4, hm]) (by omega_using [hm])
    · obtain ⟨w, hw4, rfl⟩ : ∃ w < 4, i = 4 * m + w := ⟨i - 4 * m, by omega_using [hi, h4], by omega_using [h4]⟩
      rw [← g0 w hw4, ← vk _ (xor1_lt hw4), show 4 * (4 * m + w) = 16 * m + 4 * w by omega_using [], ← VG.Offset.add_add]
      exact readW_store _ _ _ hw4

/-! ## The function -/

theorem cat8 (a b c d e f g h : BitVec 8) : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h : BitVec 64) = (a ++ b ++ c ++ d) ++ (e ++ f ++ g ++ h) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  repeat' split
  all_goals first | rfl | omega | exact congrArg _ (by omega)

/-- The two halves of the key, big-endian. -/
theorem key_dword (m : Mem) (p : Addr) {k : Nat} (hk : k ≤ 8) : rev64 (m.readW (p + BitVec.ofNat 64 k) 64) =
    Spec.Seed.wordAt (Spec.Seed.blockAt m p) k ++ Spec.Seed.wordAt (Spec.Seed.blockAt m p) (k + 4) := by
  rw [wordAt_blockAt _ _ (by omega_using [hk]), wordAt_blockAt _ _ (by omega_using [hk]), byteRev32_readW, byteRev32_readW,
    rev64_readW, ← VG.Offset.add_add, cat8]
  simp only [BitVec.add_assoc]
  rfl

/-- What key expansion needs. -/
structure KeyPre (s : State) : Prop where
  schedIn : (⟨s.gpr .r4, 128⟩ : Region) ∈ s.wr
  keyIn : (⟨s.gpr .r3, 16⟩ : Region) ∈ s.rd

theorem expandKey_wp {s : State} (h : KeyPre s) : WP isa expandKey s fun t => abiPreserved s t ∧
    Spec.Seed.scheduleAt t.mem (s.gpr .r4) = Spec.Seed.expandKey (Spec.Seed.blockAt s.mem (s.gpr .r3)) := by
  obtain ⟨a, ea, sa, ma, a10⟩ := symAddr_run s (save := .r6) (d := .r10) (by decide) (by decide) tableSym
  obtain ⟨b, eb, sb, mb, vb⟩ := loadTbls_run (ws := tableWords) [.v5] 2 a a10 (by decide) (by decide) (by decide)
  have b10 : b.gpr .r10 = b.syms tableSym := (sb.gpr _ (by decide)).trans (a10.trans (congrFun sb.syms.symm _))
  obtain ⟨c, ec, sc, mc, rc⟩ := loadConsts_run b b10
  have sac : Same keyGs keyXs s c := (sa.imp (by decide) nil_sub).trans ((sb.imp (by decide) (by decide)).trans (sc.imp (by decide) (by decide)))
  have hr : ∀ k ≤ 8, InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 k) 8 := fun k hk =>
    ⟨_, List.mem_append_left _ h.keyIn, VG.Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])⟩
  have mac : c.mem = s.mem := mc.trans (mb.trans ma)
  -- the key
  let d := c.write .r9 (BitVec.ofNat 64 0)
  have d39 : d.gpr .r3 + d.gpr .r9 = s.gpr .r3 + BitVec.ofNat 64 0 := by
    rw [gpr_write_self, gpr_write_of_ne c _ (by decide), sac.gpr _ (by decide)]
  have e1 := exec_loadRev_d (s := d) (t := .r6) (a := .r3) (b := .r9) (by decide) (by
    rw [d39]; show InRegions (c.rd ++ c.wr) _ _; rw [sac.rd, sac.wr]; exact hr 0 (by decide))
  rw [d39, show d.mem = s.mem from mac, key_dword _ _ (by decide)] at e1
  let e := d.write .r6 (Spec.Seed.wordAt (Spec.Seed.blockAt s.mem (s.gpr .r3)) 0 ++ Spec.Seed.wordAt (Spec.Seed.blockAt s.mem (s.gpr .r3)) (0 + 4))
  let f := e.write .r9 (BitVec.ofNat 64 8)
  have f39 : f.gpr .r3 + f.gpr .r9 = s.gpr .r3 + BitVec.ofNat 64 8 := by
    rw [gpr_write_self, gpr_write_of_ne e _ (by decide), gpr_write_of_ne d _ (by decide), gpr_write_of_ne c _ (by decide),
      sac.gpr _ (by decide)]
  have e2 := exec_loadRev_d (s := f) (t := .r7) (a := .r3) (b := .r9) (by decide) (by
    rw [f39]; show InRegions (c.rd ++ c.wr) _ _; rw [sac.rd, sac.wr]; exact hr 8 (by decide))
  rw [f39, show f.mem = s.mem from mac, key_dword _ _ (by decide)] at e2
  let g := f.write .r7 (Spec.Seed.wordAt (Spec.Seed.blockAt s.mem (s.gpr .r3)) 8 ++ Spec.Seed.wordAt (Spec.Seed.blockAt s.mem (s.gpr .r3)) (8 + 4))
  let i := g.write .r8 (((0x9E37 : BitVec 16) ++ (0 : BitVec 16)).signExtend 64)
  let j := i.write .r8 (i.gpr .r8 ||| (0x79B9 : BitVec 16).setWidth 64)
  let k := j.write .r9 (BitVec.ofNat 64 8)
  have xk : ∀ x, k.readX x = c.readX x := fun x => by cases x <;> rfl
  have sk : Same keyGs keyXs s k := sac.trans ⟨fun r hr => by
    simp only [keyGs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [k, j, i, g, f, e, d, gpr_write, hr, ite_false], fun x _ => xk x, rfl, rfl, rfl, rfl, rfl⟩
  have k6 : k.gpr .r6 = kx (keyWords (Spec.Seed.blockAt s.mem (s.gpr .r3)) 0) := by
    rw [gpr_write_of_ne j _ (by decide), gpr_write_of_ne i _ (by decide), gpr_write_of_ne g _ (by decide), gpr_write_of_ne f _ (by decide),
      gpr_write_of_ne e _ (by decide), gpr_write_self]; rfl
  have k7 : k.gpr .r7 = ky (keyWords (Spec.Seed.blockAt s.mem (s.gpr .r3)) 0) := by
    rw [gpr_write_of_ne j _ (by decide), gpr_write_of_ne i _ (by decide), gpr_write_of_ne g _ (by decide), gpr_write_self]; rfl
  have k8 : (k.gpr .r8).setWidth 32 = Spec.Seed.kc.getD 0 0 := by
    rw [gpr_write_of_ne j _ (by decide), gpr_write_self, gpr_write_self]; decide
  have k4' : k.gpr .r4 = s.gpr .r4 := by
    rw [show k.gpr .r4 = c.gpr .r4 from rfl, sc.gpr _ (by decide), sb.gpr _ (by decide), sa.gpr _ (by decide)]
  have k4 : k.gpr .r4 = s.gpr .r4 + BitVec.ofNat 64 (16 * 0) := k4'.trans (BitVec.add_zero _).symm
  refine WP.seq (WP.of_runBlock ⟨a, ea, WP.seq (WP.of_runBlock ⟨k, run_append (run_append eb ec) (by
    rw [keyLoad, runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, e1, runStep_some, runBlock_cons, exec_li (by decide),
      runStep_some, runBlock_cons, e2, runStep_some, runBlock_cons, exec_lis, runStep_some, runBlock_cons, exec_ori, runStep_some,
      runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil]), ?_⟩)⟩)
  refine WP.mono (Q := KInv s (s.gpr .r4) (Spec.Seed.blockAt s.mem (s.gpr .r3)) 8) ?_ fun t h => 
    ⟨⟨fun r hr => h.same.gpr r ((show ∀ r ∈ preserved, r ∉ keyGs by decide) r hr), h.same.sp, h.same.lr⟩, ?_⟩
  · refine WP.loop (M := isa) (fun n t => ∃ m, n = 8 - m ∧ m < 8 ∧ KInv s (s.gpr .r4) (Spec.Seed.blockAt s.mem (s.gpr .r3)) m t)
      (fun n t hs => ?_) 8 k ⟨0, rfl, by decide, sk, by rw [show k.mem = s.mem from mac]; exact .refl _ _, rc.congr fun x _ => xk x,
        by rw [xk, sc.vec _ (by decide), vb 0 _ rfl]; exact tval_ok.1.2.2.1, k4, gpr_write_self j _ _, k6, k7, fun _ => k8, fun i hi => absurd hi (by omega_using [])⟩
    obtain ⟨m, rfl, hm, hi⟩ := hs
    obtain ⟨u, eu, hu⟩ := keyPair_run h.schedIn hm hi
    refine WP.of_runBlock ⟨u, eu, ?_⟩
    have ev : isa.eval (.nonzero .d .r9) u = some !(BitVec.ofNat 64 (8 - (m + 1)) == 0) := by rw [eval_nonzero_beq, hu.r9]
    by_cases h8 : m + 1 = 8
    · rw [h8] at ev hu; exact .inl ⟨ev, hu⟩
    · refine .inr ⟨ev.trans ?_, 8 - (m + 1), by omega_using [hm], m + 1, rfl, by omega_using [hm, h8], hu⟩
      have : BitVec.ofNat 64 (8 - (m + 1)) ≠ 0 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [])] at this
        simp at this; omega_using [this, hm, h8]
      rw [beq_eq_false_iff_ne.mpr this]; rfl
  · rw [Proof.Seed.expandKey_eq]
    refine Vector.ext fun i hi => ?_
    rw [scheduleAt_readW _ _ i hi, h.sched i (by omega_using [hi]), Vector.getElem_ofFn]

/-! ## The contract -/

def keyContract : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, 16⟩
    let sched : Region := ⟨s.gpr .r4, 128⟩
    s.rd = [key] ∧ s.wr = [sched] ∧ key.Disjoint sched
  post s s' :=
    Spec.Seed.scheduleAt s'.mem (s.gpr .r4) = Spec.Seed.expandKey (Spec.Seed.blockAt s.mem (s.gpr .r3))
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4

def keySatState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | _ => 0
  sp := 0x4000
  lr := 0
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 128⟩]

theorem expandKey_correct (s : State) (hs : keyContract.pre s) :
    ∃ t s', Exec isa Impl.Seed.PPC64LE.expandKey s t s' ∧ abiPreserved s s' ∧ keyContract.post s s' :=
  expandKey_wp ⟨by rw [hs.2.1]; exact List.mem_cons_self, by rw [hs.1]; exact List.mem_cons_self⟩

theorem expandKey_constantTime :
    ConstantTime isa keyContract.pre keyContract.pub Impl.Seed.PPC64LE.expandKey := by
  have hag : ∀ s₁ s₂, keyContract.pre s₁ → keyContract.pre s₂ → keyContract.pub s₁ s₂ →
      taint.Agree (Taint.ofRegs [.r3, .r4]) s₁ s₂ := by
    intro s₁ s₂ _ _ hp
    obtain ⟨hsp, h3, h4⟩ := hp
    refine ⟨hsp, fun r hr => ?_⟩
    simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> with_reducible assumption
  exact VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4]) hag (by taint_decide)

/-- `vg_seed_expand_key`, which uses no stack. -/
theorem expandKey_verified : Verified target Impl.Seed.PPC64LE.expandKey (Spec.Seed.expandKeyContract abi) := by
  refine Verified.of_correct expandKey_correct expandKey_constantTime ?_
  sig_implies [Spec.Seed.expandKeyContract, Spec.Seed.expandKeySig, abi, argRegs, keyContract] [keySatState] using keySatState

end VG.Proof.Seed.PPC64LE

section

/-!
# SEED ECB on PPC64LE: calls of the blocks functions

`vg_seed_ecb_encrypt` and `vg_seed_ecb_decrypt` allocate their working
space on the stack (256 bytes, as `vg_seed_blocks` needs) and call the
blocks function in their direction with it (`ecbCall`), the link
register saved in a 48-byte frame. `ecbCall_verified` proves that code from
the blocks functions' code (`ecb_correct`), with the working space as an
argument and 48 bytes of stack; `ecbCall_framed` adds the frame of the
working space.
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE VG.Impl.Seed.PPC64LE

/-- The ECB contracts with `scratch: *mut [u64; 32]` and `stack = 48`, as
`sig_pre` evaluates them. -/
def ecbCallPPC64LE (d : Spec.Seed.Direction) : Contract isa where
  pre s :=
    let sched : Region := ⟨s.gpr .r3, 128⟩
    let data : Region := ⟨s.gpr .r4, (s.gpr .r5).toNat * 16⟩
    let scr : Region := ⟨s.gpr .r6, 256⟩
    let stk : Region := ⟨s.sp - BitVec.ofNat 64 48, 48⟩
    48 ≤ s.sp.toNat ∧ s.rd = [sched] ∧ s.wr = [data, scr] ∧ sched.Disjoint data ∧ sched.Disjoint scr ∧
      data.Disjoint scr ∧ stk.Disjoint sched ∧ stk.Disjoint data ∧ stk.Disjoint scr ∧
      (s.gpr .r3).toNat + 128 ≤ 2 ^ 64 ∧ (s.gpr .r4).toNat + (s.gpr .r5).toNat * 16 ≤ 2 ^ 64 ∧
      (s.gpr .r6).toNat + 256 ≤ 2 ^ 64
  post s s' :=
    Spec.Seed.blocksAt s'.mem (s.gpr .r4) (s.gpr .r5).toNat =
      Spec.Seed.ecb (Spec.Seed.scheduleAt s.mem (s.gpr .r3)) d
        (Spec.Seed.blocksAt s.mem (s.gpr .r4) (s.gpr .r5).toNat)
  pub s₁ s₂ :=
    s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6

theorem fdepth_of_noFrames {c : Prog isa} (h : c.noFrames = true) : c.fdepth = 0 := by
  induction c <;> simp_all [Code.noFrames, Code.fdepth]

theorem pushFrames_of_noFrames {c : Prog isa} (h : c.noFrames = true) : pushFrames c = true := by
  induction c <;> simp_all [Code.noFrames, pushFrames]

/-- The frame's two stores are within its 48 bytes. -/
theorem frame_push (s : State) (v : BitVec 64) :
    Frame [⟨s.sp - BitVec.ofNat 64 48, 48⟩] s.mem
      ((s.mem.write (s.sp - 48) 8 s.sp).write (s.sp - 48 + 32) 8 v) := by
  have e : (48 : BitVec 64) = BitVec.ofNat 64 48 := rfl
  have e32 : (32 : BitVec 64) = BitVec.ofNat 64 32 := rfl
  refine ((Frame.refl _ _).write (List.mem_singleton_self _) _ ?_).write (List.mem_singleton_self _) _ ?_
  · rw [e]; exact contains_prefix (by decide)
  · rw [e, e32]; exact Offset.contains_base _ (by decide) (by decide)

/-- A call, in a frame saving the link register, of ECB's code in the
direction `d`. -/
theorem call_correct (d : Spec.Seed.Direction) (s₀ : State) (hs : (ecbCallPPC64LE d).pre s₀) :
    ∃ t s', Exec isa (ecbCall d) s₀ t s' ∧ abiPreserved s₀ s' ∧ (ecbCallPPC64LE d).post s₀ s' := by
  obtain ⟨hsp, hrd, hwr, dKD, dKS, dDS, sK, sD, sS, fitK, fitD, fitS⟩ := hs
  let s₁ := s₀.write .r0 s₀.lr
  have hw : WP isa (ecbCall d) s₀ fun s' => abiPreserved s₀ s' ∧ (ecbCallPPC64LE d).post s₀ s' := by
    refine WP.seq (WP.cons exec_mflr (WP.block_nil (WP.seq ?_)))
    have hn : (blockCall d).noFrames = true := by cases d <;> lit_decide
    refine WP.frameReg (r := .r0) (s₀ := s₁) hsp (fun R hR => ?_) ?_
      (by rw [fdepth_of_noFrames hn]; decide) (pushFrames_of_noFrames hn)
    · rw [show s₁.wr = s₀.wr from rfl, hwr] at hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      have hsub : Region.Sub ⟨s₀.sp - 48 + 32, 16⟩ ⟨s₀.sp - BitVec.ofNat 64 48, 48⟩ := by
        rw [show (48 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
          show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl]
        exact Offset.sub_base _ (by decide)
      rcases hR with rfl | rfl
      · exact sD.sub_left hsub
      · exact sS.sub_left hsub
    -- The call.
    let F := framed .r0 s₁
    let F7 := F.write .r7 (BitVec.ofNat 64 (keyStart d))
    have g : ∀ r, r ≠ .r0 → r ≠ .r7 → r ∉ linkRegs → F7.callEntry.gpr r = s₀.gpr r := fun r h0 h7 hl => by
      rw [State.callEntry_gpr _ hl, RegUpd.gpr_write_of_ne _ _ h7]
      show (s₀.write .r0 s₀.lr).gpr r = s₀.gpr r
      exact RegUpd.gpr_write_of_ne _ _ h0
    have hc : ∀ (c : Prog isa) (name : String),
        (∀ s, (contract d 256).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (contract d 256).post s s') →
        c.noFrames = true →
        WP isa (.call name c) F7 fun s₂ => ∀ m u, Frame [⟨s₁.sp - 48, 48⟩] s₂.mem m →
          WP isa (.block [.mtlr .r0]) { s₂.write .r0 (s₁.gpr .r0) with sp := s₁.sp, mem := m, unknowns := u }
          fun s' => abiPreserved s₀ s' ∧ (ecbCallPPC64LE d).post s₀ s' := by
      intro c name hv hn'
      refine WP.call (k := contract d 256) (s := F7) hv (rd := s₀.rd) (wr := s₀.wr) ?_
        (fun _ _ h => h) (fun _ _ h => h) (fun s' rd' wr' sp' hf hp _ hpost m u f => ?_) hn'
      · have r3 := g .r3 (by decide) (by decide) (by decide)
        have r4 := g .r4 (by decide) (by decide) (by decide)
        have r5 := g .r5 (by decide) (by decide) (by decide)
        have r6 := g .r6 (by decide) (by decide) (by decide)
        have r7 : F7.callEntry.gpr .r7 = BitVec.ofNat 64 (keyStart d) := by
          rw [State.callEntry_gpr _ (by decide), RegUpd.gpr_write_self]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, r3, r4, r5, r6, r7]
        · exact hrd
        · rw [hwr, Nat.mul_comm]
        · rw [Nat.mul_comm]; exact dKD
        · exact dKS
        · rw [Nat.mul_comm]; exact dDS
        · rw [Nat.mul_comm]; exact fitD
      · refine WP.cons exec_mtlr (WP.block_nil ⟨⟨fun r hr => ?_, rfl, ?_⟩, ?_⟩)
        · have h0 : r ≠ .r0 := by revert r hr; decide
          have h7 : r ≠ .r7 := by revert r hr; decide
          show (s'.write .r0 (s₁.gpr .r0)).gpr r = s₀.gpr r
          rw [RegUpd.gpr_write_of_ne _ _ h0, hp r hr, RegUpd.gpr_write_of_ne _ _ h7]
          exact RegUpd.gpr_write_of_ne _ _ h0
        · show (s'.write .r0 (s₁.gpr .r0)).gpr .r0 = s₀.lr
          rw [RegUpd.gpr_write_self]; rfl
        · have hm : (s'.withRegions s₀.rd s₀.wr).mem = s'.mem := rfl
          have hm₀ : (F7.callEntry.withRegions s₀.rd s₀.wr).mem = F.mem := rfl
          have r3 := g .r3 (by decide) (by decide) (by decide)
          have r4 := g .r4 (by decide) (by decide) (by decide)
          have r5 := g .r5 (by decide) (by decide) (by decide)
          simp only [contract, State.withRegions_gpr, hm, hm₀, r3, r4, r5] at hpost
          show Spec.Seed.blocksAt m (s₀.gpr .r4) (s₀.gpr .r5).toNat = _
          -- The pop loses the frame's bytes, which lie apart from the data.
          rw [Proof.Seed.blocksAt_frame f (p := s₀.gpr .r4) (n := (s₀.gpr .r5).toNat) (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr; exact sD.symm) (by omega_using [fitD])]
          have hfr := frame_push s₁ (s₁.gpr .r0)
          have hsch := Proof.Seed.scheduleAt_frame hfr (p := s₀.gpr .r3) fun r hr => by
            rw [List.mem_singleton] at hr; subst hr; exact sK.symm
          have hblk := Proof.Seed.blocksAt_frame hfr (p := s₀.gpr .r4) (n := (s₀.gpr .r5).toNat) (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr; exact sD.symm) (by omega_using [fitD])
          rw [hpost, show F.mem = (s₁.mem.write (s₁.sp - 48) 8 s₁.sp).write (s₁.sp - 48 + 32) 8 (s₁.gpr .r0) from rfl,
            hsch, hblk]
          rfl
    rw [blockCall]
    refine WP.seq (WP.of_runBlock ⟨F7, by
      rw [runBlock_cons, exec_li (by cases d <;> decide), runStep_some, runBlock_nil], ?_⟩)
    exact hc _ _ (ecb_correct d (by decide)) (by lit_decide)
  obtain ⟨t, s', he, h⟩ := hw
  exact ⟨t, s', he, h⟩

theorem ecbCallTaint_agree (d : Spec.Seed.Direction) (s₁ s₂ : State) (_ : (ecbCallPPC64LE d).pre s₁)
    (_ : (ecbCallPPC64LE d).pre s₂) (hp : (ecbCallPPC64LE d).pub s₁ s₂) :
    taint.Agree (Taint.ofRegs [.r3, .r4, .r5, .r6]) s₁ s₂ := by
  obtain ⟨hsp, h3, h4, h5, h6⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem ecbCall_ct (d : Spec.Seed.Direction) :
    ConstantTime isa (ecbCallPPC64LE d).pre (ecbCallPPC64LE d).pub (ecbCall d) := by
  cases d
  · exact VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6]) (ecbCallTaint_agree .encrypt)
      (by taint_decide)
  · exact VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6]) (ecbCallTaint_agree .decrypt)
      (by taint_decide)

/-- A state satisfying the precondition with the working space as an
argument: the schedule at `0x1000`, one block at `0x3000`, the working space
at `0x4000`. -/
def ecbCallSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x3000 | .r5 => 1 | .r6 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 256⟩]

theorem ecbCall_verified (d : Spec.Seed.Direction) :
    Verified target (ecbCall d) (Proof.Seed.ecbScratchContract abi d 32 48) :=
  Verified.of_correct (call_correct d) (ecbCall_ct d) (by
    sig_implies [Proof.Seed.ecbScratchContract, Proof.Seed.ecbScratchSig, Spec.Seed.ecbPost, ecbCallPPC64LE,
      abi, argRegs] [ecbCallSat] using ecbCallSat)

end VG.Proof.Seed.PPC64LE

end

/-!
# SEED ECB on PPC64LE, with its working space on the stack

ECB runs its call of the blocks function, proved with the working space as an
argument, in a frame that allocates it and zeroes it after the code
(`Verified.stackScratchWiped`), since it holds the data: the 256 bytes of the
blocks function's 32 words, and 32 bytes of the frame.
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE

def ecbFrameSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x3000 | .r5 => 1 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x3000, 16⟩]

theorem ecbFrameSat_pre (d : Spec.Seed.Direction) : ∃ s, (Spec.Seed.ecbContract abi d 336).pre s := by
  implies_sat [Spec.Seed.ecbContract, Spec.Seed.ecbSig, Spec.Seed.ecbPost, abi, argRegs]
    [ecbFrameSat] using ecbFrameSat

/-- ECB in the direction `d`, a call of the blocks function with its working
space on the stack: 336 bytes of stack in all. -/
theorem ecbCall_framed (d : Spec.Seed.Direction) :
    Verified target (Impl.StackScratch.PPC64LE.withStackScratchWiped 288 .r6 32 (Impl.Seed.PPC64LE.ecbCall d))
      (Spec.Seed.ecbContract abi d 336) :=
  Verified.stackScratchWiped (sig := Spec.Seed.ecbSig) (nm := "scratch") (e := .u64)
    (n := 32) (post := Spec.Seed.ecbPost d abi.ptrBits) (wa := true) (stack := 48)
    (bytes := 288) (words := 32) (ecbCall_verified d) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Seed.ecbPost_local _ _)
    (Proof.Seed.ecbPostOut_local _ _) (ecbFrameSat_pre _)

end VG.Proof.Seed.PPC64LE
