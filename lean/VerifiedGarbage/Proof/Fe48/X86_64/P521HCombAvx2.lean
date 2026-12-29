module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521CombAvx2
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
public import VerifiedGarbage.Proof.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HCombAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical

-- separate module: the signed comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX2: `[k]G` by Hamburg's signed comb

`comb_ok`: the (22,6,4) signed comb of `VG_P521_HCOMB64` in AVX2 vectors
(`Impl/Fe48/X86_64/P521HCombAvx2.lean`) leaves `[k]G` in `R` for every
`0 < k < n`. Its two accumulators take a comb's entry each in one step of the
loop (`step_ok`), of rounds 2 and 3 in the first phase, and of rounds 0 and 1
in the second, after both are doubled twice (`next_ok`); the sum is the first
plus twice the second (`tail_ok`). No addition fails (`Proof.P521.hcomb64Up1`,
`hcomb64Up2`, `hcomb6Diff`). It is for nine limbs, whose products carry no
factor: `ρ` and `σ` are one.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.Avx2.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Comb (t1 cX words_eq sub_in)
open VG.Proof.Fe48.X86_64.P521.Avx2.Comb (yp mo outX_mo CK CR cW index_ok wv_zero wv_off eK s0_chk s0_le lpR)
open VG.Proof.Fe48.X86_64.P521.HComb (HTab HEnt hpt table_ok digit_ok dC dR dC_lt dC_eq dR_eq)
open VG.Impl.Fe48.X86_64.P521.Avx2.HComb (sg1 l0a l0b l1 l2 l3a l3b l4 c1 c2 c3 c4 c5 l0f one1 d0 d1 d2 d3 d4 d5 saveA restA)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Impl.Fe48.X86_64.P521.Avx2 (sqrSplit sqrTiles mulSplit mulTiles)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p dC dR hIdx hTop

/-! ## The doublings

Of both accumulators, with slot `ST` kept (`aK`). -/

def d0O : List Out := [⟨0, 0, [⟨2, 2, false⟩]⟩, ⟨0, 1, [⟨6, 2, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩, ⟨4, 1, true⟩]⟩, ⟨190, 0, [⟨2, 2, false⟩]⟩, ⟨190, 1, [⟨6, 2, false⟩]⟩, ⟨190, 2, [⟨3, 1, false⟩, ⟨0, 1, false⟩]⟩, ⟨190, 3, [⟨7, 1, false⟩, ⟨4, 1, false⟩]⟩, ⟨145, 0, [⟨0, 1, false⟩]⟩, ⟨145, 1, [⟨1, 1, false⟩]⟩, ⟨145, 2, [⟨2, 1, false⟩]⟩, ⟨145, 3, [⟨3, 1, false⟩]⟩, ⟨154, 0, [⟨4, 1, false⟩]⟩, ⟨154, 1, [⟨5, 1, false⟩]⟩, ⟨154, 2, [⟨6, 1, false⟩]⟩, ⟨154, 3, [⟨7, 1, false⟩]⟩]
def d1O : List Out := [⟨0, 0, [⟨7, 1, false⟩]⟩, ⟨0, 1, [⟨11, 1, false⟩]⟩, ⟨0, 2, [⟨6, 2, false⟩]⟩, ⟨0, 3, [⟨10, 2, false⟩]⟩, ⟨190, 0, [⟨0, 1, false⟩]⟩, ⟨190, 1, [⟨1, 1, false⟩]⟩, ⟨190, 2, [⟨0, 1, false⟩]⟩, ⟨190, 3, [⟨1, 1, false⟩]⟩, ⟨145, 0, [⟨4, 1, false⟩]⟩, ⟨145, 1, [⟨5, 1, false⟩]⟩, ⟨145, 2, [⟨6, 1, false⟩]⟩, ⟨145, 3, [⟨7, 1, false⟩]⟩, ⟨154, 0, [⟨8, 1, false⟩]⟩, ⟨154, 1, [⟨9, 1, false⟩]⟩, ⟨154, 2, [⟨10, 1, false⟩]⟩, ⟨154, 3, [⟨11, 1, false⟩]⟩, ⟨216, 0, [⟨0, 1, false⟩]⟩, ⟨216, 1, [⟨1, 1, false⟩]⟩, ⟨216, 2, [⟨2, 1, false⟩]⟩, ⟨216, 3, [⟨3, 1, false⟩]⟩]
def d2O : List Out := [⟨0, 0, [⟨14, 3, false⟩]⟩, ⟨0, 1, [⟨15, 3, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨8, 1, false⟩]⟩, ⟨190, 0, [⟨14, 3, false⟩]⟩, ⟨190, 1, [⟨15, 3, false⟩]⟩, ⟨190, 2, [⟨12, 1, false⟩]⟩, ⟨190, 3, [⟨13, 1, false⟩]⟩, ⟨145, 1, [⟨5, 1, false⟩]⟩, ⟨145, 2, [⟨6, 1, false⟩]⟩, ⟨154, 1, [⟨9, 1, false⟩]⟩, ⟨154, 2, [⟨10, 1, false⟩]⟩, ⟨225, 0, [⟨0, 1, false⟩]⟩, ⟨225, 1, [⟨1, 1, false⟩]⟩, ⟨225, 2, [⟨2, 1, false⟩]⟩, ⟨225, 3, [⟨3, 1, false⟩]⟩, ⟨136, 0, [⟨14, 3, false⟩]⟩, ⟨136, 1, [⟨15, 3, false⟩]⟩]
def d3O : List Out := [⟨0, 0, [⟨12, 1, false⟩]⟩, ⟨0, 1, [⟨13, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩]⟩, ⟨0, 3, [⟨6, 1, false⟩]⟩, ⟨190, 0, [⟨8, 3, false⟩, ⟨0, 1, true⟩]⟩, ⟨190, 1, [⟨9, 3, false⟩, ⟨1, 1, true⟩]⟩, ⟨190, 2, [⟨10, 1, false⟩]⟩, ⟨190, 3, [⟨11, 1, false⟩]⟩, ⟨145, 0, [⟨2, 1, false⟩]⟩, ⟨145, 2, [⟨5, 1, false⟩]⟩, ⟨145, 3, [⟨0, 1, false⟩, ⟨8, 2, true⟩]⟩, ⟨154, 0, [⟨3, 1, false⟩]⟩, ⟨154, 2, [⟨7, 1, false⟩]⟩, ⟨154, 3, [⟨1, 1, false⟩, ⟨9, 2, true⟩]⟩, ⟨225, 2, [⟨10, 1, false⟩]⟩, ⟨225, 3, [⟨11, 1, false⟩]⟩]
def d4O : List Out := [⟨0, 0, [⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨8, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨8, 1, false⟩]⟩, ⟨190, 0, [⟨10, 1, false⟩]⟩, ⟨190, 1, [⟨11, 1, false⟩]⟩, ⟨190, 2, [⟨10, 1, false⟩]⟩, ⟨190, 3, [⟨11, 1, false⟩]⟩, ⟨145, 0, [⟨4, 1, false⟩]⟩, ⟨145, 3, [⟨6, 1, false⟩]⟩, ⟨154, 0, [⟨7, 1, false⟩]⟩, ⟨154, 3, [⟨9, 1, false⟩]⟩, ⟨216, 0, [⟨0, 1, false⟩]⟩, ⟨216, 1, [⟨1, 1, false⟩]⟩, ⟨216, 2, [⟨2, 1, false⟩]⟩, ⟨216, 3, [⟨3, 1, false⟩]⟩]
def d5O : List Out := [⟨145, 0, [⟨4, 1, false⟩]⟩, ⟨145, 1, [⟨10, 1, false⟩]⟩, ⟨145, 2, [⟨8, 1, false⟩, ⟨0, 1, true⟩]⟩, ⟨145, 3, [⟨5, 1, false⟩]⟩, ⟨154, 0, [⟨6, 1, false⟩]⟩, ⟨154, 1, [⟨11, 1, false⟩]⟩, ⟨154, 2, [⟨9, 1, false⟩, ⟨1, 1, true⟩]⟩, ⟨154, 3, [⟨7, 1, false⟩]⟩]
def dBA0 : List Blk := [.lin d0O d0, .mul, .lin d1O d1, .mul, .lin d2O d2, .mul, .lin d3O d3, .mul, .lin d4O d4, .mul, .lin d5O d5]

/-- Slot `ST`'s elements, from element `b`, kept. -/
def kS (b : Nat) : List Out := [⟨163, 0, t1 b⟩, ⟨163, 1, t1 (b + 1)⟩, ⟨163, 2, t1 (b + 2)⟩, ⟨163, 3, t1 (b + 3)⟩]
def dBA : List Blk := [.lin (d0O ++ kS 8) d0, .mul, .lin (d1O ++ kS 12) d1, .mul, .lin (d2O ++ kS 16) d2, .mul, .lin (d3O ++ kS 14) d3, .mul,
  .lin (d4O ++ kS 12) d4, .mul, .lin (d5O ++ kS 12) d5]
/-- An accumulator in slot `ST`. -/
def tK : List Ent := [⟨163, 0, 1⟩, ⟨163, 1, 1⟩, ⟨163, 2, 2⟩, ⟨163, 3, 4⟩]

/-- Its copy there, and back. -/
def saveO : List Out := (List.range 8).map (fun i => ⟨145 + 9 * (i / 4), i % 4, t1 i⟩) ++ (List.range 4).map fun i => ⟨163, i, t1 i⟩
def restO : List Out := [⟨145, 0, t1 8⟩, ⟨145, 1, t1 9⟩, ⟨145, 2, t1 10⟩, ⟨145, 3, t1 11⟩, ⟨154, 0, t1 4⟩, ⟨154, 1, t1 5⟩, ⟨154, 2, t1 6⟩, ⟨154, 3, t1 7⟩]

/-- What the doublings compute: both, and what slot `ST` holds. -/
def dX (A0 A1 C : J3 p) (i : Nat) : Fin p := if i < 8 then Wide.uX 1 A0 A1 i else cX 1 C 0 0 0 0 (i - 8)

theorem dblX (A0 A1 C : J3 p) : ∀ i < 12, seqX (dX A0 A1 C) dBA i = dX A0.dbl A1.dbl C i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A0
  obtain ⟨X1, Y1, Z1⟩ := A1
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dBA, kS, t1, List.cons_append, List.nil_append, seqX, Blk.val, outX, d0O, d1O, d2O, d3O, d4O, d5O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, dX, Wide.uX, cX,
      J3.dbl, dblJF, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add,
      Fin.one_mul]
  all_goals grind -lia

theorem dbl0X (A0 A1 : J3 p) : ∀ i < 8, seqX (Wide.uX 1 A0 A1) dBA0 i = Wide.uX 1 A0.dbl A1.dbl i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A0
  obtain ⟨X1, Y1, Z1⟩ := A1
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dBA0, seqX, Blk.val, outX, d0O, d1O, d2O, d3O, d4O, d5O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, Wide.uX, cX,
      J3.dbl, dblJF, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add,
      Fin.one_mul]
  all_goals grind -lia

theorem dbl_eq : Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll = seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) dBA0 := rfl
theorem dbl_eqS : Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll = seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) dBA := rfl

section
variable {base : Addr}

/-- Stores of `rax` to the words from `o`. -/
theorem st_ok {s : State} (hs : Scr s base 8192) {v : BitVec 64} (hax : s.gpr .rax = v) (o : Nat) : ∀ n, o + 8 * n ≤ 8192 →
    WP isa (.block ((List.range n).map fun j => .store (at_ .rdi (o + 8 * j)) .rax)) s fun t =>
      (∀ j < n, word t.mem base (o + 8 * j) = v) ∧ Unch base [(o, 8 * n)] s.mem t.mem ∧ KeepRegs [] s t ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi
  | 0, _ => WP.block_nil ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, rfl, rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (st_ok hs hax o n (by omega)) fun t ⟨z, U, k, tx, ty⟩ => ?_
    have hw := hs.nowrap
    have st := hs.of_keepRegs k (by simp)
    have e : t.ea (at_ .rdi (o + 8 * n)) = base + BitVec.ofNat 64 (o + 8 * n) := by
      rw [ea_at, st.rdi]
    have w := in_wr st (d := o + 8 * n) (n := 8) (by omega) (by decide)
    refine WP.block_cons_iff.2 ⟨{ t with mem := t.mem.writeW (base + BitVec.ofNat 64 (o + 8 * n)) (t.gpr .rax) }, by
      simp only [exec, e, State.store64, w, ite_true], WP.block_nil ?_⟩
    have U' : Unch base [(o + 8 * n, 8)] t.mem (t.mem.writeW (base + BitVec.ofNat 64 (o + 8 * n)) (t.gpr .rax)) :=
      (writeW_outside t.mem base _ (by omega)).unch
    refine ⟨fun j hj => ?_, (U.trans U').cover fun w hw => ⟨(o, 8 * (n + 1)), List.mem_singleton_self _, ?_⟩, k.trans ⟨fun _ _ => rfl, rfl, rfl⟩, tx, ty⟩
    · by_cases h : j = n
      · subst h
        rw [word_writeW_self, k.gpr _ (by simp), hax]
      · rw [U'.word (by simp; omega) (by omega), z j (by omega)]
    · simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega

theorem yp_eq : 32 * (yp - 32) = 5056 := by decide

/-- One, `σ`, as the second factors. -/
theorem sg1M_ok {s : State} (hc : CR base s) :
    WP isa (.block sg1) s fun t => KeepRegs [.rax] s t ∧ Unch base [(5056, 288)] s.mem t.mem ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi ∧
      ∀ k < 4, Hd 0 9 t ⟨yp, k, 1⟩ (1 : Fin p) := by
  have hs := hc.scr
  have hn := hs.nowrap
  unfold sg1
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi) ∧
      KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun [RegUpd.xmm_setReg, RegUpd.ymmHi_setReg, RegUpd.xmm_setFlags, RegUpd.ymmHi_setFlags]
  refine WP.mono hx fun a ⟨⟨ax, am, ax', ay'⟩, ka⟩ => ?_
  have sa := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  have e32 : ∀ j, YS 9 + 32 + 8 * j = 5088 + 8 * j := fun j => by unfold YS; simp
  have e0 : ∀ k, YS 9 + 8 * k = 5056 + 8 * k := fun k => by unfold YS; simp
  simp only [e32, e0]
  refine WP.mono (st_ok sa ax 5088 32 (by decide)) fun b ⟨zb, Ub, kb, bx, by'⟩ => ?_
  have sb := sa.of_keepRegs kb (by simp)
  rw [WP.block_append_iff]
  have h1 : WP isa (.block [.mov32 .rax (.imm 1)]) b fun t => (t.gpr .rax = 1 ∧ t.mem = b.mem ∧ t.xmm = b.xmm ∧ t.ymmHi = b.ymmHi) ∧
      KeepRegs [.rax] b t := by
    refine wpk _ ?_ rfl
    xrun [RegUpd.xmm_setReg, RegUpd.ymmHi_setReg]
  refine WP.mono h1 fun c ⟨⟨cx, cm, cx', cy'⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  refine WP.mono (st_ok sc' cx 5056 4 (by decide)) fun t ⟨ot, Ut, kt, tx, ty⟩ => ?_
  have K : KeepRegs [.rax] s t := ((ka.trans (kb.mono (by simp))).trans kc).trans (kt.mono (by simp))
  have st := hs.of_keepRegs K (by decide)
  have U : Unch base [(5056, 288)] s.mem t.mem := by
    rw [← am]; refine (Ub.trans (cm ▸ Ut)).cover fun w hw => ⟨(5056, 288), List.mem_singleton_self _, ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega
  refine ⟨K, U, tx.trans (cx'.trans (bx.trans ax')), ty.trans (cy'.trans (by'.trans ay')), fun k hk => ?_⟩
  rw [ment_hd st.rdi (by decide), yp_eq]
  refine ment_one (ot k hk) fun i hi => ?_
  rw [Ut.word (by simp; omega) (by omega), cm, show 5056 + 8 * k + 32 * (i + 1) = 5088 + 8 * (4 * i + k) by omega]
  exact zb _ (by omega)

theorem qv_eq {s t : State} (hx : t.xmm = s.xmm) (hy : t.ymmHi = s.ymmHi) {k : Nat} (hk : k < 9) (j : Nat) : qv t (vreg k) j = qv s (vreg k) j := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [qv, vreg, State.vy, State.ymm, hx, hy]

/-- Elements in registers or slots that `sg1` does not write, after one as the second factors. -/
theorem sg1K_ok {s : State} (hc : CR base s) {K : List Ent}
    (hK : ∀ a ∈ K, (a.b + 9 ≤ 9 ∨ 32 ≤ a.b ∧ a.b + 9 ≤ 2 ^ 20 ∧ (a.b + 9 ≤ 190 ∨ 199 ≤ a.b)) ∧ a.k < 4) {f : Nat → Fin p} (h : Holds 0 9 s K f) :
    WP isa (.block sg1) s fun t => CK base [.rax] s t ∧ Holds 0 9 t K f ∧ ∀ k < 4, Hd 0 9 t ⟨yp, k, 1⟩ (1 : Fin p) := by
  have hs := hc.scr
  refine WP.mono (sg1M_ok hc) fun t ⟨kt, Ut, tx, ty, ht⟩ => ⟨⟨kt, Ut.cover (by decide)⟩, fun i hi => ?_, ht⟩
  have h' := h i hi
  have hdi : t.gpr .rdi = base := by rw [kt.gpr _ (by decide)]; exact hs.rdi
  have e : ∀ q k, k < 4 → (q < 9 ∨ 32 ≤ q ∧ q < 2 ^ 20 ∧ (q < 190 ∨ 199 ≤ q)) → pl 0 t q k = pl 0 s q k := fun q k hk hq => by
    rcases hq with hq | hq
    · rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (qv_eq tx ty hq k)
    · rw [pl_slot hdi (by omega), pl_slot hs.rdi (by omega), Ut.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
  have ha : K.getD i .zero ∈ K := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  have hb' := hK _ ha
  generalize K.getD i .zero = q at *
  have e' : ∀ j < 9, pl 0 t (q.b + j) q.k = pl 0 s (q.b + j) q.k := fun j hj => e _ _ hb'.2 (by omega)
  exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))⟩

end

/-! ## The working space of the loop -/

section
variable {base : Addr}

/-- The blocks' parameters, with the slots from `UB` too. -/
def par2 : Par := { par0 with win := 6752, zs := (5888, 864) :: par0.zs }

/-- The same products as `par0`'s: they stay in its window, a part of this one. -/
theorem prods2 : Prods par2 p 9 yp [(4480, 1408)] (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) :=
  have h := (⟨by decide, by decide, by decide, by decide, by decide, by decide, half0.sqr, half0.mul⟩ :
    HalfOk { par2 with win := par0.win } p 9 5056 [(4480, 1408)] VG.Proof.Fe48.X86_64.P521.Avx2.sp VG.Proof.Fe48.X86_64.P521.Avx2.xp VG.Proof.Fe48.X86_64.P521.Avx2.sp
      sqrSplit sqrTiles mulSplit mulTiles).prods
  have hw : par0.win ≤ par2.win := by decide
  have c {s : State} (hc : Ctx par2 s) : Ctx { par2 with win := par0.win } s :=
    ⟨fun d hd => hc.win d (Nat.le_trans hd hw), by decide, hc.rd, hc.sep, hc.crd, hc.csep, hc.cst, hc.cb⟩
  ⟨h.cst, fun hc _ _ hA hH => WP.mono (h.sqr_ok (c hc) hA hH) fun _ ⟨v, k⟩ => ⟨⟨v.eq, v.mem⟩, k⟩,
    fun hc _ _ hA hH => WP.mono (h.mul_ok (c hc) hA hH) fun _ ⟨v, k⟩ => ⟨⟨v.eq, v.mem⟩, k⟩⟩

theorem _root_.VG.Proof.Fe48.X86_64.P521.Avx2.Comb.CR.ctx2 {s : State} (hc : CR base s) : Ctx par2 s := by
  have c0 := hc.ctx
  have hs := hc.scr
  have hn := hs.nowrap
  refine ⟨fun d hd => ?_, (by decide : (6752 : Nat) < 2 ^ 62), c0.rd, fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), c0.crd,
    fun d hd z hz => ?_, c0.cst, c0.cb⟩
  · rw [hs.rdi]; exact in_wr hs (by have : d + 32 ≤ 6752 := hd; omega) (by decide)
  · rcases List.mem_cons.1 hz with rfl | h
    · have hd' : d + 32 ≤ 8 * 20 := hd
      show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + BitVec.ofNat 64 5888) 864
      rw [hc.r10, hs.rdi, Offset.add_add]
      exact Offset.sep base (Or.inl (by omega)) (by omega) (by omega)
    · exact c0.csep d hd z h

theorem dbl0_run : Run par2 9 yp [(4480, 1408)] (Wide.uK 9 136) dBA0 (Wide.uK 9 136) := by decide +kernel
theorem dbl_run : Run par2 9 yp [(4480, 1408)] (Wide.uK 9 136 ++ tK) dBA (Wide.uK 9 136 ++ tK) := by decide +kernel
theorem save_run : Run par2 9 yp [(4480, 1408)] (Wide.uK 9 136) [.lin saveO saveA] (Wide.uK 9 136 ++ tK) := by decide +kernel
theorem rest_run : Run par2 9 yp [(4480, 1408)] (Wide.uK 9 136 ++ tK) [.lin restO restA] (Wide.uK 9 136) := by decide +kernel

/-- What the loop's code writes: that of the comb's blocks, and the slots from `UB`. -/
def cW2 : List (Nat × Nat) := (5888, 864) :: cW

/-- What it keeps. -/
structure CK2 (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base cW2 s.mem t.mem

theorem CK2.trans {rs : List Reg} {s t u : State} (h : CK2 base rs s t) (h' : CK2 base rs t u) : CK2 base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem CK2.mono {rs rs' : List Reg} {s t : State} (h : CK2 base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : CK2 base rs' s t := ⟨h.keep.mono hr, h.unch⟩

theorem CK2.regs {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : CK2 base rs s t := ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem CK2.of {rs : List Reg} {s t : State} (h : CK base rs s t) : CK2 base rs s t := ⟨h.keep, h.unch.cover (by decide)⟩

theorem CK2.vs {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par2 s t) : CK2 base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

theorem _root_.VG.Proof.Fe48.X86_64.P521.Avx2.Comb.CR.ck2 {rs : List Reg} {s t : State} (h : CR base s) (k : CK2 base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩
end

/-! ## The entries -/

section
variable {base T : Addr}

def ptR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12]

theorem rev_ok (s : State) {i : Nat} (hi : i < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.rev) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (87 - i) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rbx] s t := by
  refine wpk _ ?_ rfl
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.rev
  have e : ∀ i < 88, BitVec.setWidth 64 (87 : BitVec 32) - BitVec.ofNat 64 i = BitVec.ofNat 64 (87 - i) := by decide +kernel
  xrun [hb, e i hi]

/-- The words of the entry that `selPassY` selects, of `32`. -/
theorem sel_wordsH {s t : State} {X : Addr} {m : Nat} (h1 : 1 ≤ m) (hm : m ≤ 32)
    (hv : ∀ c < 9, t.mem.readW (off base (2880 + 16 * c)) 128 = VG.Proof.Weierstrass.X86_64.accVal s.mem X 144 (16 * ·) m 32 c) :
    ∀ i < 18, Mont.word t.mem base (2880 + 8 * i) = s.mem.readW (X + BitVec.ofNat 64 (144 * (m - 1) + 8 * i)) 64 := by
  intro i hi
  have h := congrArg (BitVec.extractLsb' (8 * (8 * (i % 2))) (8 * 8)) (hv (i / 2) (by omega))
  rw [readW_extract _ _ (by omega)] at h
  unfold off at h
  rw [Offset.add_add, show 2880 + 16 * (i / 2) + 8 * (i % 2) = 2880 + 8 * i by omega] at h
  show t.mem.readW (off base (2880 + 8 * i)) 64 = _
  unfold off
  rw [h, VG.Proof.Weierstrass.X86_64.accVal, ite_eq_left ⟨h1, hm⟩, readW_extract _ _ (by omega), Offset.add_add]
  congr 3
  omega

/-- What the code of `point` has done when it stores the entry, for digit `j`. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (B j : Nat) (s g : State) : Prop where
  ck : CK base (.rbx :: ptR) s g
  rbx : g.gpr .rbx = BitVec.ofNat 64 j
  r9 : g.gpr .r9 = sg (!hTop B 6 4 (dC j) (dR j))
  r12 : g.gpr .r12 = sg false
  ent : VG.Proof.Fe48.X86_64.P521.Avx2.EntR (xy (dC j) (hIdx B 6 4 (dC j) (dR j))).1 (xy (dC j) (hIdx B 6 4 (dC j) (dR j))).2 g
  ue : Unch base [(2880, 144)] s.mem g.mem

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {i : Nat} (hi : i < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {Q : State → Prop}
    (hQ : ∀ g, PG base xy B (87 - i) s g → WP isa (.block (VG.Impl.Fe48.X86_64.P521.Avx2.saveE ++ Impl.Fe48.X86_64.P521.Avx2.HComb.rev)) g Q) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have hT := hI.tab
  have hj : 87 - i < 88 := by omega
  have he : hIdx B 6 4 (dC (87 - i)) (dR (87 - i)) < 32 := hIdx_lt B 6 4 _ _
  have hc44 : dC (87 - i) < 22 := dC_lt _
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (rev_ok s hi hb) fun a0 ⟨⟨a0b, a0m⟩, ka0⟩ sa0 => ?_
  have ha0 := hs.of_keepRegs ka0 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P521.HComb.digit_ok ha0 hj a0b (B := B) (by rw [a0m]; exact hI.dg)) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P521.Avx2.Comb.index_ok (m := hIdx B 6 4 (dC (87 - i)) (dR (87 - i)) + 1) (by omega) a1) fun d ⟨⟨d8, d12, dm⟩, kd⟩ sd => ?_
  rw [decide_eq_false (by omega)] at d12
  rw [WP.block_append_iff]
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P521.HComb.table_ok hj (by rw [kd.gpr _ (by decide), ka.gpr _ (by decide), a0b])) fun f ⟨⟨fd, fm⟩, kf⟩ sf => ?_
  have k0 : KeepRegs (.rbx :: ptR) s f := (((ka0.mono (by decide)).trans (ka.mono (by decide))).trans (kd.mono (by decide))).trans (kf.mono (by decide))
  have m0 : f.mem = s.mem := fm.trans (dm.trans (am.trans a0m))
  have hc' := hs.of_keepRegs k0 (by decide)
  rw [sd, sa, sa0, hT.sym] at fd
  have o44 : 4608 * (dC (87 - i)) + 4608 ≤ 101376 := by omega
  rw [WP.block_append_iff]
  refine WP.mono (selPassYSt_ok hc' (X := T + BitVec.ofNat 64 (4608 * (dC (87 - i)))) (a := hIdx B 6 4 (dC (87 - i)) (dR (87 - i)) + 1) (o := 2880) (n := 9) (st := 144) (H := 32)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by rw [kf.gpr _ (by decide)]; exact d8) fd
    (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) o44) (by decide)) fun g ⟨hv, O, kg⟩ => ?_
  rw [m0] at hv
  have hw := sel_wordsH (by omega) (by omega) hv
  have hg := hc'.of_keepRegs kg (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.EN))]) g fun u =>
      (u.gpr .rdx = g.gpr .rdi + BitVec.ofNat 64 2880 ∧ u.mem = g.mem) ∧ KeepRegs [.rdx] g u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.EN).signExtend 64 = BitVec.ofNat 64 2880 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f' ⟨⟨fd', fm'⟩, kf'⟩ => ?_
  have k1 : CK base (.rbx :: ptR) s f' :=
    ⟨(k0.trans (kg.mono (by decide))).trans (kf'.mono (by decide)), by rw [fm', ← m0]; exact O.unch.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd'' : f'.gpr .rdx = base + BitVec.ofNat 64 2880 := by rw [fd', hg.rdi]
  have tv := hT.val (dC (87 - i)) hc44 _ he
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal f'.mem (f'.gpr .rdx) (8 * o) 9 =
      wordsVal s.mem T (4608 * (dC (87 - i)) + 144 * hIdx B 6 4 (dC (87 - i)) (dR (87 - i)) + 8 * o) 9 := by
    rw [fd'', wv_off, fm']
    refine words_eq 9 _ _ fun k hk => ?_
    rw [Nat.add_assoc, ← Nat.mul_add, hw _ (by omega), Nat.add_sub_cancel]
    show _ = s.mem.readW (off T _) 64
    unfold off
    rw [Offset.add_add, show 4608 * (dC (87 - i)) + (144 * hIdx B 6 4 (dC (87 - i)) (dR (87 - i)) + 8 * (o + k)) =
      4608 * (dC (87 - i)) + 144 * hIdx B 6 4 (dC (87 - i)) (dR (87 - i)) + 8 * o + 8 * k by omega]
  have w0 := (wv 0 (Or.inl rfl)).trans (by rw [Nat.mul_zero, Nat.add_zero])
  have w1 := (wv 9 (Or.inr rfl)).trans (by rw [show 8 * 9 = 72 from rfl])
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Fe48.X86_64.P521.Avx2.gEnt_ok (by rw [w0]; exact Nat.lt_trans tv.1.1 p_lt) (by rw [w1]; exact Nat.lt_trans tv.1.2 p_lt)
    fun o ho => by rw [fd'', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g' ⟨⟨gg, gm, gr, gw⟩, He⟩ => ?_
  have lg : CK base [] f' g' := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  have k2 := k1.trans (lg.mono (by simp))
  refine hQ g' ⟨k2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), ka.gpr _ (by decide), a0b]
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide)]; exact a9
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide)]; exact d12
  · rw [w0, w1] at He; rw [tv.2]; exact He
  · rw [gm, fm', ← m0]; exact O.unch.mono (by decide)

/-- The point of digit `87 - i` into slot `SE`. -/
theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {i : Nat} (hi : i < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧
      Holds 0 9 t eK (VG.Proof.Fe48.X86_64.P521.eX (hpt xy B (87 - i)).1 (hpt xy B (87 - i)).2) :=
  pointG_ok hc hI hi hb fun g h => by
    have hg := hc.ck h.ck (by decide)
    rw [WP.block_append_iff]
    unfold VG.Impl.Fe48.X86_64.P521.Avx2.saveE
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.Fe48.X86_64.P521.Avx2.sign_ok h.r9 h.ent) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
    have la : CK base [] g a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
    have ra := hg.ck la (by decide)
    refine WP.mono (lin_ok (P := par0) (by decide) ra.ctx Ea s0_chk) fun u ⟨⟨_, r⟩, hu⟩ => ?_
    have lu : CK base [] a u := .vs ra.scr.rdi (r.vs ra.ctx.small)
    have k3 := (h.ck.trans (la.mono (by simp))).trans (lu.mono (by simp))
    have Hu : Holds 0 9 u eK (VG.Proof.Fe48.X86_64.P521.eX (hpt xy B (87 - i)).1 (hpt xy B (87 - i)).2) := holds_le hu s0_le fun i hi => by
      have hi : i < 2 := hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact one_term _ _
    refine WP.mono (rev_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans ((la.keep.gpr _ (by decide)).trans h.rbx))) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb]; congr 1; omega, fun j hj => ?_⟩
    have e := Hu j hj
    have hj2 : j < 2 := hj
    have hb2 : (eK.getD j .zero).b = 136 ∧ (eK.getD j .zero).k < 4 := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    exact hd_unch (hc.ck k3 (by decide)).scr.rdi ((kt.gpr _ (by decide)).trans ((hc.ck k3 (by decide)).scr.rdi)) (W := []) (by rw [tm]; exact Unch.refl _ _ _)
      ⟨by omega, by omega, hb2.2⟩ (by simp) e

/-- An entry in slot `SE`, before the others. -/
def selX (x y : Fin p) (f : Nat → Fin p) (i : Nat) : Fin p := if i < 2 then eX x y i else f i

/-- The outputs of `saveE`'s stores that put an entry in slot `SE` and keep elements `K` elsewhere. -/
def selO (K : List Ent) : List Out :=
  [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩] ++ (List.range K.length).map fun j => ⟨(K.getD j .zero).b, (K.getD j .zero).k, t1 (4 + j)⟩

theorem selO_x (K : List Ent) (x : Nat → Fin p) {j : Nat} (hj : j < K.length + 2) : outX x (selO K) j = if j < 2 then x j else x (j + 2) := by
  unfold outX selO
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < 2
  · rw [ite_eq_left h]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact one_term _ _
  · rw [ite_eq_right h, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega), List.getElem?_map,
      List.getElem?_range (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Option.map_some, Option.getD_some]
    show evF x [⟨4 + (j - 2), 1, false⟩] = _
    rw [one_term]; congr 1; omega

/-- The stores of `saveE`. -/
abbrev svS : List Instr := (List.range 9).map fun i => Vec.avx2.sts 9 SLOTS SE i i

/-- The entry of digit `87 - i` into slot `SE`, before elements `K` in slots that it keeps. -/
theorem sel_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {i : Nat} (hi : i < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {K : List Ent}
    (hK : ∀ a ∈ K, 136 ≤ a.b ∧ a.b + 9 ≤ 2 ^ 20 ∧ a.k < 4)
    (hl : linChk par2 9 (ntK 9 0 ++ K) (selO K) svS = some ()) (hle : LeK (outK (ntK 9 0 ++ K) (selO K) 1) (eK ++ K))
    {f : Nat → Fin p} (hH : Holds 0 9 s K f) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) s fun t => CK2 base lpR s t ∧ t.gpr .rbx = s.gpr .rbx ∧
      ∃ x y, Holds 0 9 t (eK ++ K) (selX x y fun j => f (j - 2)) ∧ x = (hpt xy B (87 - i)).1 ∧ y = (hpt xy B (87 - i)).2 :=
  pointG_ok hc hI hi hb fun g h => by
    have hg := hc.ck h.ck (by decide)
    have mem {j : Nat} (hj : j < K.length) : K.getD j .zero ∈ K := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem _
    have Hg : Holds 0 9 g K f := fun j hj => by
      obtain ⟨h1, h2, h3⟩ := hK _ (mem hj)
      exact hd_unch hc.scr.rdi hg.scr.rdi h.ue ⟨by omega, h2, h3⟩ (fun w hw l hl => by
        simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (hH j hj)
    rw [WP.block_append_iff]
    unfold VG.Impl.Fe48.X86_64.P521.Avx2.saveE
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.Fe48.X86_64.P521.Avx2.sign_ok h.r9 h.ent) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
    have la : CK base [] g a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
    have ra := hg.ck la (by decide)
    have Ha : Holds 0 9 a K f := fun j hj => by
      obtain ⟨h1, h2, h3⟩ := hK _ (mem hj)
      exact hd_unch hg.scr.rdi ra.scr.rdi (W := []) (by rw [am]; exact Unch.refl _ _ _) ⟨by omega, h2, h3⟩ (by simp) (Hg j hj)
    have Ea' : Holds 0 9 a (ntK 9 0) _ := Ea
    refine WP.mono (lin_ok (P := par2) (by decide) ra.ctx2 (Holds.mk Ea' Ha) hl) fun u ⟨⟨_, r⟩, hu⟩ => ?_
    have lu : CK2 base [] a u := .vs ra.scr.rdi (r.vs ra.ctx2.small)
    have k3 : CK2 base lpR s u := ((CK2.of h.ck).mono (by decide)).trans (((CK2.of la).mono (by simp)).trans (lu.mono (by simp)))
    have Hu : Holds 0 9 u (eK ++ K) (selX (hpt xy B (87 - i)).1 (hpt xy B (87 - i)).2 fun j => f (j - 2)) := holds_le hu hle fun j hj => by
      have hj' : j < K.length + 2 := by simp only [List.length_append] at hj; exact (Nat.add_comm _ _) ▸ hj
      rw [selO_x _ _ hj']
      unfold selX
      by_cases h2 : j < 2
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact ite_eq_left (show j < (ntK 9 0).length by simp only [ntK, List.length_cons, List.length_nil]; omega)
      · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (show ¬ j + 2 < (ntK 9 0).length by simp only [ntK, List.length_cons, List.length_nil]; omega)]
        congr 1
    have hu := (hc.ck2 k3 (by decide)).scr.rdi
    refine WP.mono (rev_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans ((la.keep.gpr _ (by decide)).trans h.rbx))) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb, hb]; congr 1; omega, _, _, fun j hj => ?_, rfl, rfl⟩
    have ha : 32 ≤ ((eK ++ K).getD j .zero).b ∧ ((eK ++ K).getD j .zero).b + 9 ≤ 2 ^ 20 ∧ ((eK ++ K).getD j .zero).k < 4 := by
      by_cases h2 : j < 2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [eK, List.length_cons, List.length_nil]; omega)]
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [eK, List.length_cons, List.length_nil]; omega),
          ← List.getD_eq_getElem?_getD]
        have := hK _ (mem (j := j - eK.length) (by simp only [List.length_append, eK, List.length_cons, List.length_nil] at hj ⊢; omega))
        exact ⟨by omega, this.2.1, this.2.2⟩
    exact hd_unch hu ((kt.gpr _ (by decide)).trans hu) (W := []) (by rw [tm]; exact Unch.refl _ _ _) ha (by simp) (Hu j hj)

/-- An entry before elements `K`, without it. -/
theorem holds_tl {s : State} {K : List Ent} {f : Nat → Fin p} (h : Holds 0 9 s (eK ++ K) f) : Holds 0 9 s K fun j => f (j + 2) := fun j hj => by
  have := h (j + 2) (by simp only [List.length_append, eK, List.length_cons, List.length_nil]; omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [eK, List.length_cons, List.length_nil]; omega),
    ← List.getD_eq_getElem?_getD, show j + 2 - eK.length = j by simp only [eK, List.length_cons, List.length_nil]; omega] at this

/-- Elements in registers or slots, where neither has changed. -/
theorem holds_same {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hm : t.mem = s.mem) (hx : t.xmm = s.xmm) (hy : t.ymmHi = s.ymmHi)
    {K : List Ent} (hK : ∀ a ∈ K, (a.b + 9 ≤ 9 ∨ 32 ≤ a.b ∧ a.b + 9 ≤ 2 ^ 20) ∧ a.k < 4) {f : Nat → Fin p} (h : Holds 0 9 s K f) : Holds 0 9 t K f := fun i hi => by
  have h' := h i hi
  have e : ∀ q k, k < 4 → (q < 9 ∨ 32 ≤ q ∧ q < 2 ^ 20) → pl 0 t q k = pl 0 s q k := fun q k hk hq => by
    rcases hq with hq | hq
    · rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (qv_eq hx hy hq k)
    · rw [pl_slot ht (by omega), pl_slot hs (by omega), hm]
  have ha : K.getD i .zero ∈ K := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  have hb' := hK _ ha
  generalize K.getD i .zero = q at *
  have e' : ∀ j < 9, pl 0 t (q.b + j) q.k = pl 0 s (q.b + j) q.k := fun j hj => e _ _ hb'.2 (by omega)
  exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))⟩
end

/-! ## `rbx` -/

theorem se_ofNat {k : Nat} (hk : k < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [BitVec.toNat_ofNat]; omega)),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem addRbx_ok (s : State) {i k : Nat} (hk : k < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 k))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i + k) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 i + BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 (i + k) := by rw [se_ofNat hk, BitVec.ofNat_add]
  xrun [hb, e]

theorem subRbx_ok (s : State) {i k : Nat} (hk : k < 2 ^ 31) (hi : k ≤ i) (hi' : i < 2 ^ 64) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 k))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i - k) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 i - BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 (i - k) := by
    rw [se_ofNat hk]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  xrun [hb, e]

/-- Whether the phase has a digit left. -/
theorem last_ok (s : State) {i : Nat} (hi : i < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.last) s fun t =>
      (t.zf = some (decide (i / 2 = 21)) ∧ t.mem = s.mem ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi) ∧ KeepRegs [.rax] s t := by
  refine wpk _ ?_ rfl
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.last
  have e : ∀ i < 88, ((BitVec.ofNat 64 i ||| 1) - BitVec.signExtend 64 (43 : BitVec 32) == 0) =
      decide (i / 2 = 21) := by decide +kernel
  xrun [hb, e i hi, RegUpd.xmm_setFlags, RegUpd.ymmHi_setFlags, RegUpd.xmm_setReg, RegUpd.ymmHi_setReg]

theorem subLast_ok (s : State) {i : Nat} (h1 : 2 ≤ i) (hi : i < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block (([.alu .sub .rbx (.imm 2)] : List Instr) ++ Impl.Fe48.X86_64.P521.Avx2.HComb.last)) s fun t =>
      (t.zf = some (decide ((i - 2) / 2 = 21)) ∧ t.gpr .rbx = BitVec.ofNat 64 (i - 2) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rbx] s t := by
  rw [show ([.alu .sub .rbx (.imm 2)] : List Instr) = [.alu .sub .rbx (.imm (BitVec.ofNat 32 2))] from rfl, WP.block_append_iff]
  refine WP.mono (subRbx_ok s (by decide) h1 (by omega) hb) fun a ⟨⟨ab, am⟩, ka⟩ => ?_
  exact WP.mono (last_ok a (by omega) ab) fun t ⟨⟨tz, tm, _⟩, kt⟩ =>
    ⟨⟨tz, by rw [kt.gpr _ (by decide)]; exact ab, tm.trans am⟩, (ka.mono (by decide)).trans (kt.mono (by decide))⟩

/-! ## The blocks of a step

Its elements at its start (`hK`): the products `[ZZ₀ x, ZZZ₀ y, w, w + Y₀]` of chain 0's entry `(x, y)`, `[ZZ₀, ZZZ₀, X₀]` in slot `SA`,
and chain 1's `[ZZ₁, ZZZ₁, Y₁, X₁]` in slot `SB`. -/

def hK : List Ent := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩, ⟨145, 0, 1⟩, ⟨145, 1, 1⟩, ⟨145, 3, 4⟩, ⟨154, 0, 1⟩, ⟨154, 1, 1⟩, ⟨154, 2, 2⟩, ⟨154, 3, 4⟩]

/-- Their values. -/
def hV (ρ : Fin p) (A0 A1 : J3 p) (w x y : Fin p) (i : Nat) : Fin p :=
  match i with
  | 0 => A0.Z * A0.Z * ρ * x
  | 1 => A0.Z * A0.Z * A0.Z * ρ * y
  | 2 => w
  | 3 => w + A0.Y
  | 4 => A0.Z * A0.Z * ρ
  | 5 => A0.Z * A0.Z * A0.Z * ρ
  | 6 => A0.X
  | 7 => A1.Z * A1.Z * ρ
  | 8 => A1.Z * A1.Z * A1.Z * ρ
  | 9 => A1.Y
  | _ => A1.X

def l0aO : List Out := [⟨145, 0, [⟨4, 1, false⟩]⟩, ⟨145, 1, [⟨5, 1, false⟩]⟩, ⟨145, 2, [⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨145, 3, [⟨6, 1, false⟩]⟩, ⟨154, 0, [⟨7, 1, false⟩]⟩, ⟨154, 1, [⟨8, 1, false⟩]⟩, ⟨154, 2, [⟨9, 1, false⟩]⟩, ⟨154, 3, [⟨10, 1, false⟩]⟩, ⟨163, 2, [⟨0, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨163, 3, [⟨1, 1, false⟩, ⟨2, 1, false⟩, ⟨3, 1, true⟩]⟩]
def aK : List Ent := [⟨145, 0, 1⟩, ⟨145, 1, 1⟩, ⟨145, 2, 2⟩, ⟨145, 3, 4⟩, ⟨154, 0, 1⟩, ⟨154, 1, 1⟩, ⟨154, 2, 2⟩, ⟨154, 3, 4⟩, ⟨163, 2, 5⟩, ⟨163, 3, 3⟩]
def l0bO : List Out := [⟨0, 0, [⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨11, 1, false⟩]⟩, ⟨190, 0, [⟨0, 1, false⟩]⟩, ⟨190, 1, [⟨1, 1, false⟩]⟩, ⟨190, 2, [⟨10, 1, false⟩]⟩, ⟨190, 3, [⟨11, 1, false⟩]⟩, ⟨136, 0, [⟨0, 1, false⟩]⟩, ⟨136, 1, [⟨1, 1, false⟩]⟩, ⟨145, 0, [⟨2, 1, false⟩]⟩, ⟨145, 1, [⟨3, 1, false⟩]⟩, ⟨145, 2, [⟨4, 1, false⟩]⟩, ⟨145, 3, [⟨5, 1, false⟩]⟩, ⟨154, 0, [⟨6, 1, false⟩]⟩, ⟨154, 1, [⟨7, 1, false⟩]⟩, ⟨154, 2, [⟨8, 1, false⟩]⟩, ⟨154, 3, [⟨9, 1, false⟩]⟩, ⟨163, 2, [⟨10, 1, false⟩]⟩, ⟨163, 3, [⟨11, 1, false⟩]⟩]
def l1O : List Out := [⟨0, 0, [⟨0, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨12, 1, true⟩]⟩, ⟨0, 2, [⟨14, 1, false⟩]⟩, ⟨0, 3, [⟨9, 1, false⟩]⟩, ⟨190, 0, [⟨0, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨190, 1, [⟨1, 1, false⟩, ⟨12, 1, true⟩]⟩, ⟨190, 2, [⟨2, 1, false⟩]⟩, ⟨190, 3, [⟨2, 1, false⟩]⟩, ⟨136, 0, [⟨4, 1, false⟩]⟩, ⟨136, 1, [⟨5, 1, false⟩]⟩, ⟨145, 0, [⟨6, 1, false⟩]⟩, ⟨145, 1, [⟨7, 1, false⟩]⟩, ⟨145, 2, [⟨8, 1, false⟩]⟩, ⟨154, 0, [⟨10, 1, false⟩]⟩, ⟨154, 1, [⟨11, 1, false⟩]⟩, ⟨154, 2, [⟨12, 1, false⟩]⟩, ⟨154, 3, [⟨13, 1, false⟩]⟩, ⟨163, 3, [⟨15, 1, false⟩]⟩, ⟨216, 0, [⟨0, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨216, 1, [⟨1, 1, false⟩, ⟨12, 1, true⟩]⟩, ⟨225, 2, [⟨2, 1, false⟩]⟩, ⟨225, 3, [⟨3, 1, false⟩]⟩]
def l2O : List Out := [⟨0, 0, [⟨9, 1, false⟩]⟩, ⟨0, 1, [⟨12, 1, false⟩]⟩, ⟨0, 2, [⟨14, 1, false⟩]⟩, ⟨0, 3, [⟨6, 1, false⟩]⟩, ⟨190, 0, [⟨0, 1, false⟩]⟩, ⟨190, 1, [⟨0, 1, false⟩]⟩, ⟨190, 2, [⟨0, 1, false⟩]⟩, ⟨190, 3, [⟨16, 1, false⟩]⟩, ⟨136, 0, [⟨4, 1, false⟩]⟩, ⟨136, 1, [⟨5, 1, false⟩]⟩, ⟨145, 1, [⟨7, 1, false⟩]⟩, ⟨145, 2, [⟨8, 1, false⟩]⟩, ⟨154, 1, [⟨10, 1, false⟩]⟩, ⟨154, 2, [⟨11, 1, false⟩]⟩, ⟨163, 3, [⟨13, 1, false⟩]⟩, ⟨216, 1, [⟨15, 1, false⟩]⟩, ⟨225, 3, [⟨17, 1, false⟩]⟩, ⟨234, 1, [⟨1, 1, false⟩]⟩, ⟨234, 2, [⟨2, 1, false⟩]⟩, ⟨234, 3, [⟨3, 1, false⟩]⟩]
def l3aO : List Out := [⟨136, 0, [⟨4, 1, false⟩]⟩, ⟨136, 1, [⟨5, 1, false⟩]⟩, ⟨190, 0, [⟨1, 3, false⟩, ⟨2, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨190, 1, [⟨2, 1, false⟩]⟩, ⟨190, 2, [⟨2, 1, false⟩]⟩, ⟨190, 3, [⟨14, 1, false⟩]⟩, ⟨145, 0, [⟨3, 1, false⟩]⟩, ⟨145, 1, [⟨6, 1, false⟩]⟩, ⟨145, 2, [⟨7, 1, false⟩]⟩, ⟨154, 0, [⟨0, 1, false⟩]⟩, ⟨154, 1, [⟨8, 1, false⟩]⟩, ⟨154, 2, [⟨9, 1, false⟩]⟩, ⟨154, 3, [⟨1, 2, true⟩, ⟨2, 1, true⟩, ⟨13, 1, false⟩]⟩, ⟨163, 3, [⟨10, 1, false⟩]⟩, ⟨216, 1, [⟨11, 1, false⟩]⟩, ⟨225, 3, [⟨12, 1, false⟩]⟩, ⟨234, 2, [⟨14, 1, false⟩]⟩, ⟨234, 3, [⟨15, 1, false⟩]⟩]
def bKt : List Ent := [⟨190, 0, 5⟩, ⟨190, 1, 1⟩, ⟨190, 2, 1⟩, ⟨190, 3, 1⟩, ⟨145, 0, 1⟩, ⟨145, 1, 1⟩, ⟨145, 2, 2⟩, ⟨154, 0, 1⟩, ⟨154, 1, 1⟩, ⟨154, 2, 2⟩, ⟨154, 3, 4⟩, ⟨163, 3, 3⟩, ⟨216, 1, 3⟩, ⟨225, 3, 1⟩, ⟨234, 2, 1⟩, ⟨234, 3, 1⟩]
def bK : List Ent := eK ++ bKt
def l3bO : List Out := [⟨0, 0, [⟨14, 1, false⟩]⟩, ⟨0, 1, [⟨10, 1, false⟩]⟩, ⟨0, 2, [⟨11, 1, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨190, 0, [⟨2, 1, false⟩]⟩, ⟨190, 1, [⟨3, 1, false⟩]⟩, ⟨190, 2, [⟨4, 1, false⟩]⟩, ⟨190, 3, [⟨5, 1, false⟩]⟩, ⟨136, 0, [⟨0, 1, false⟩]⟩, ⟨136, 1, [⟨1, 1, false⟩]⟩, ⟨145, 0, [⟨6, 1, false⟩]⟩, ⟨145, 2, [⟨8, 1, false⟩]⟩, ⟨154, 0, [⟨9, 1, false⟩]⟩, ⟨154, 3, [⟨12, 1, false⟩]⟩, ⟨163, 3, [⟨13, 1, false⟩]⟩, ⟨225, 3, [⟨15, 1, false⟩]⟩, ⟨234, 2, [⟨16, 1, false⟩]⟩, ⟨234, 3, [⟨17, 1, false⟩]⟩]
def l4O : List Out := [⟨0, 0, [⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨7, 1, false⟩]⟩, ⟨0, 3, [⟨10, 1, false⟩]⟩, ⟨190, 0, [⟨4, 1, false⟩]⟩, ⟨190, 1, [⟨5, 1, false⟩]⟩, ⟨190, 2, [⟨12, 1, false⟩]⟩, ⟨190, 3, [⟨11, 1, true⟩, ⟨12, 1, false⟩, ⟨13, 3, false⟩]⟩, ⟨145, 0, [⟨6, 1, false⟩]⟩, ⟨145, 1, [⟨3, 1, false⟩]⟩, ⟨145, 3, [⟨11, 1, false⟩, ⟨12, 1, true⟩, ⟨13, 2, true⟩]⟩, ⟨154, 0, [⟨8, 1, false⟩]⟩, ⟨154, 1, [⟨1, 1, false⟩]⟩, ⟨154, 2, [⟨0, 1, false⟩, ⟨2, 1, true⟩]⟩, ⟨154, 3, [⟨9, 1, false⟩]⟩]

def s1B : List Blk := [.lin l0aO l0a]
def s2B : List Blk := [.lin l0bO l0b, .mul, .lin l1O l1, .mul, .lin l2O l2, .mul, .lin l3aO l3a]
def s3B : List Blk := [.lin l3bO l3b, .mul, .lin l4O l4, .mul]

theorem s1_run : Run par2 9 yp [(4480, 1408)] hK s1B aK := by decide +kernel
theorem s2_run : Run par2 9 yp [(4480, 1408)] (eK ++ aK) s2B bK := by decide +kernel
theorem s3_run : Run par2 9 yp [(4480, 1408)] bK s3B hK := by decide +kernel

/-- A step's values: both chains' additions, the first of chain 1's entry `(x₁, y₁)`, and the next entry `(x', y')` of chain 0's. -/
theorem stepX (ρ : Fin p) (A0 A1 : J3 p) (w x y x₁ y₁ x' y' : Fin p) : ∀ i < 11,
    seqX (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV ρ A0 A1 w x y) l0aO (i - 2)) s2B)) s3B i =
      hV ρ (A0.next (A0.Z * A0.Z * A0.Z * (y * ρ) - A0.Y) (A0.Z * A0.Z * (x * ρ) - A0.X))
        (A1.next (A1.Z * A1.Z * A1.Z * (y₁ * ρ) - A1.Y) (A1.Z * A1.Z * (x₁ * ρ) - A1.X))
        (seqX (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV ρ A0 A1 w x y) l0aO (i - 2)) s2B)) s3B 2) x' y' i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A0
  obtain ⟨X1, Y1, Z1⟩ := A1
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [selX, s2B, s3B, seqX, Blk.val, outX, l0aO, l0bO, l1O, l2O, l3aO, l3bO, l4O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, hV, eX,
      J3.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-! ## The additions of a step -/

section
variable {xy : Nat → Nat → Fin p × Fin p} {Q : Point Cv}
open VG.Proof.Fe48.X86_64.P521.HComb (dig_rep maddU dblU f_ok)

/-- The point of chain `h`'s accumulator before comb `c` of the phase of rounds `h + 2 e`. -/
def chSum (B e h c : Nat) : Int := if e = 1 then hLoS B 6 4 (h + 2) c else 4 * hRound B 6 4 22 (h + 2) + hLoS B 6 4 h c

/-- The additions of a phase, of the combs from its first: the second's is `0`, and the first's `1`. -/
def Nx (Q : Point Cv) (B : Nat) (xy : Nat → Nat → Fin p × Fin p) : Prop :=
  ∀ e < 2, ∀ h, ∀ c, e ≤ c → c < 22 → ∀ A : J3 p, InvJ Cv A.X A.Y A.Z (zmul (chSum B e h c) Q) → ∀ x y : Fin p,
    x = (hpt xy B (44 * h + 2 * c + e)).1 → y = (hpt xy B (44 * h + 2 * c + e)).2 →
    InvJ Cv (A.next (A.Z * A.Z * A.Z * (y * 1) - A.Y) (A.Z * A.Z * (x * 1) - A.X)).X (A.next (A.Z * A.Z * A.Z * (y * 1) - A.Y) (A.Z * A.Z * (x * 1) - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * (y * 1) - A.Y) (A.Z * A.Z * (x * 1) - A.X)).Z (zmul (chSum B e h (c + 1)) Q)

/-- They hold for every `B`. -/
theorem nx_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity)
    (hent : ∀ c < 22, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) Q)) (B : Nat) : Nx Q B xy := by
  intro e he h c hc1 hc A hA x y ex ey
  have r := dig_rep hent B (j := 44 * h + 2 * c + e)
  rw [dC_eq hc he, dR_eq hc he, ← ex, ← ey] at r
  simp only [Fin.mul_one]
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · obtain ⟨u0, u1⟩ := Proof.P521.hcomb64Up2 B (h + 2) h (j := c) (Nat.le_of_lt hc)
    have hs : chSum B 0 h (c + 1) = chSum B 0 h c + hDig B 6 4 c (h + 2 * 0) := by
      show 4 * _ + hLoS B 6 4 h (c + 1) = 4 * _ + hLoS B 6 4 h c + hDig B 6 4 c h
      rw [hLoS_succ, Int.add_assoc]
    rw [hs]
    exact maddU hC ha hO hP hP0 u0 (u1 hc) hA r
  · obtain ⟨u0, u1⟩ := Proof.P521.hcomb64Up1 B (h + 2) (j := c) hc1 (Nat.le_of_lt hc)
    exact maddU hC ha hO hP hP0 u0 (u1 hc) hA r

/-- The first phase's sums, doubled twice, are the second's first. -/
theorem quad_ok (hC : Law Cv) (ha : AM3 Cv) (hP : onCurve Cv Q = true) {B h : Nat} {A : J3 p}
    (hA : InvJ Cv A.X A.Y A.Z (zmul (chSum B 1 h 22) Q)) : InvJ Cv A.dbl.dbl.X A.dbl.dbl.Y A.dbl.dbl.Z (zmul (chSum B 0 h 0) Q) := by
  have := dblU hC ha hP (dblU hC ha hP hA)
  have e : 2 * (2 * chSum B 1 h 22) = chSum B 0 h 0 := by
    show 2 * (2 * hRound B 6 4 22 (h + 2)) = 4 * hRound B 6 4 22 (h + 2) + 0
    omega
  rwa [e] at this
end

/-! ## The loop -/

section
variable {base T : Addr}

theorem hent_next {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s t : State} (h : HEnt base T xy B s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192 ∧ (3104 ≤ w.1 ∨ w.1 + w.2 ≤ 3024)) (hs : t.syms = s.syms) : HEnt base T xy B t :=
  ⟨h.tab.next k hU (fun w hw => (hW w hw).1) hs, (hU.wordsVal (fun w hw => (hW w hw).2) (by omega)).trans h.dg⟩

/-- The loop's invariant before the step of comb `c` in the phase of the digits `2 c + e`: both chains' sums, and chain 0's
entry of that comb. -/
structure LI (Q : Point Cv) (B : Nat) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (e : Nat) (s : State) (c : Nat) (t : State) : Prop where
  rdy : CR base t
  ent : HEnt base T xy B t
  rbx : t.gpr .rbx = BitVec.ofNat 64 (87 - (2 * c + e))
  keep : KeepRegs lpR s t
  unch : Unch base cW2 s.mem t.mem
  acc : ∃ (A0 A1 : J3 p) (w x y : Fin p), Holds 0 9 t hK (hV 1 A0 A1 w x y) ∧ InvJ Cv A0.X A0.Y A0.Z (zmul (chSum B e 0 c) Q) ∧
    InvJ Cv A1.X A1.Y A1.Z (zmul (chSum B e 1 c) Q) ∧ (c < 22 → x = (hpt xy B (2 * c + e)).1 ∧ y = (hpt xy B (2 * c + e)).2)

theorem cW2_hent : ∀ w ∈ cW2, w.1 + w.2 ≤ 8192 ∧ (3104 ≤ w.1 ∨ w.1 + w.2 ≤ 3024) := by decide

theorem ck2_lpR {s t : State} (h : CK base (.rbx :: ptR) s t) : CK2 base lpR s t := (CK2.of h).mono (by decide)

theorem step_ok {Q : Point Cv} {B : Nat} {xy : Nat → Nat → Fin p × Fin p} (hN : Nx Q B xy) {s t : State} {e₀ c₀ : Nat} (he : e₀ < 2) (hc1 : e₀ ≤ c₀) (hc : c₀ < 22)
    (I : LI Q B base T xy e₀ s c₀ t) :
    WP isa Impl.Fe48.X86_64.P521.Avx2.HComb.step.inlineAll t fun u => LI Q B base T xy e₀ s (c₀ + 1) u ∧ u.zf = some (decide (c₀ + 1 = 22)) := by
  have e0 : Impl.Fe48.X86_64.P521.Avx2.HComb.step.inlineAll = .seq (.block l0a) (.seq (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 44))])
      (.seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) (.seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 44))])
      (.seq (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) s2B) (.seq (.block (([.alu .sub .rbx (.imm 2)] : List Instr) ++ Impl.Fe48.X86_64.P521.Avx2.HComb.last))
      (.seq (.ite .e (.block []) (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode)) (.seq (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) s3B)
      (.block Impl.Fe48.X86_64.P521.Avx2.HComb.last)))))))) := rfl
  obtain ⟨A0, A1, w, x, y, H, hA0, hA1, hxy⟩ := I.acc
  have Irbx := I.rbx
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * c₀ + e₀ := ⟨_, rfl⟩
  rw [← hj] at Irbx hxy
  have hs := I.rdy.scr
  refine WP.of_syms ?_
  rw [e0]
  -- chain 0's `Y`, and chain 1's entry
  refine WP.seq (WP.mono_syms (run_ok prods2 (by decide) s1_run I.rdy.ctx2 H (y := outX (hV 1 A0 A1 w x y) l0aO) fun _ _ => rfl) fun a ⟨va, _, Ha⟩ sa => ?_)
  have la0 : CK2 base [] t a := .vs hs.rdi va
  have la : CK2 base lpR t a := la0.mono (by simp)
  have ra := I.rdy.ck2 la (by decide)
  refine WP.seq (WP.mono_syms (subRbx_ok a (k := 44) (by decide) (by omega : 44 ≤ 87 - j) (by omega)
    (by rw [la0.keep.gpr _ (by decide)]; exact Irbx)) fun b ⟨⟨bb, bm⟩, kb⟩ sb => ?_)
  have lb : CK2 base lpR a b := .regs (kb.mono (by decide)) bm
  have rb := ra.ck2 lb (by decide)
  have Eb := hent_next I.ent (la.trans lb).keep (la.trans lb).unch cW2_hent (sb.trans sa)
  have Hb : Holds 0 9 b aK (outX (hV 1 A0 A1 w x y) l0aO) := holds_un 0 8192 ra.scr.rdi rb.scr.rdi (W := []) (by rw [bm]; exact Unch.refl _ _ _) (by simp) (by decide) Ha
  refine WP.seq (WP.mono_syms (sel_ok rb Eb (i := 87 - j - 44) (by omega) bb (K := aK) (by decide) (by decide +kernel) (by decide +kernel) Hb)
    fun c ⟨kc, cb, x₁, y₁, Hc, ex₁, ey₁⟩ sc => ?_)
  have lc := kc
  have rc := rb.ck2 lc (by decide)
  refine WP.seq (WP.mono_syms (addRbx_ok c (i := 87 - j - 44) (k := 44) (by decide) (by rw [cb]; exact bb)) fun d ⟨⟨db, dm⟩, kd⟩ sd => ?_)
  have ld : CK2 base lpR c d := .regs (kd.mono (by decide)) dm
  have rd := rc.ck2 ld (by decide)
  have Hd' : Holds 0 9 d (eK ++ aK) (selX x₁ y₁ fun i => outX (hV 1 A0 A1 w x y) l0aO (i - 2)) :=
    holds_un 0 8192 rc.scr.rdi rd.scr.rdi (W := []) (by rw [dm]; exact Unch.refl _ _ _) (by simp) (by decide) Hc
  -- chain 1's addition, and chain 0's from its second product
  refine WP.seq (WP.mono_syms (run_ok prods2 (by decide) s2_run rd.ctx2 Hd' fun _ _ => rfl) fun e ⟨ve, _, He⟩ se => ?_)
  have le0 : CK2 base [] d e := .vs rd.scr.rdi ve
  have le : CK2 base lpR d e := le0.mono (by simp)
  have re := rd.ck2 le (by decide)
  have eb : e.gpr .rbx = BitVec.ofNat 64 (87 - j) := by rw [le0.keep.gpr _ (by decide), db]; congr 1; omega
  refine WP.seq (WP.mono_syms (subLast_ok e (i := 87 - j) (by omega) (by omega) eb) fun f ⟨⟨fz, fb, fm⟩, kf⟩ sf => ?_)
  have lf : CK2 base lpR e f := .regs (kf.mono (by decide)) fm
  have rf := re.ck2 lf (by decide)
  have Hf : Holds 0 9 f bK (seqX (selX x₁ y₁ fun i => outX (hV 1 A0 A1 w x y) l0aO (i - 2)) s2B) :=
    holds_un 0 8192 re.scr.rdi rf.scr.rdi (W := []) (by rw [fm]; exact Unch.refl _ _ _) (by simp) (by decide) He
  have Ef := hent_next Eb ((lc.trans ld).trans (le.trans lf)).keep ((lc.trans ld).trans (le.trans lf)).unch cW2_hent (sf.trans (se.trans (sd.trans sc)))
  -- chain 0's next entry, but after the last step
  have hG : WP isa (.ite .e (.block []) (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode)) f fun g => CK2 base lpR f g ∧ g.gpr .rbx = f.gpr .rbx ∧
      ∃ x' y', Holds 0 9 g bK (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV 1 A0 A1 w x y) l0aO (i - 2)) s2B)) ∧
        (c₀ + 1 < 22 → x' = (hpt xy B (j + 2)).1 ∧ y' = (hpt xy B (j + 2)).2) := by
    refine WP.ite (decide ((87 - j - 2) / 2 = 21)) fz (fun h => WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, rfl,
      seqX (selX x₁ y₁ fun i => outX (hV 1 A0 A1 w x y) l0aO (i - 2)) s2B 0, seqX (selX x₁ y₁ fun i => outX (hV 1 A0 A1 w x y) l0aO (i - 2)) s2B 1,
      holds_le Hf (by decide) fun i hi => ?_,
      fun h' => absurd (of_decide_eq_true h) (by omega)⟩) fun h => ?_
    · have hi : i < 18 := hi
      unfold selX
      split
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      · rfl
    · have h := of_decide_eq_false h
      refine WP.mono (sel_ok rf Ef (i := 87 - j - 2) (by omega) fb (K := bKt) (by decide) (by decide +kernel) (by decide +kernel) (holds_tl Hf))
        fun g ⟨kg, gb, x', y', Hg, ex', ey'⟩ => ⟨kg, gb, x', y', holds_le Hg (by decide) fun i hi => ?_, fun _ => ?_⟩
      · unfold selX
        split
        · rfl
        · exact congrArg _ (by omega)
      · rw [show 87 - (87 - j - 2) = j + 2 by omega] at ex' ey'; exact ⟨ex', ey'⟩
  refine WP.seq (WP.mono_syms hG fun g ⟨lg, gb, x', y', Hg, hxy'⟩ sg => ?_)
  have rg := rf.ck2 lg (by decide)
  -- the rest of chain 0's addition, and the next entry's products
  refine WP.seq (WP.mono_syms (run_ok prods2 (by decide) s3_run rg.ctx2 Hg fun _ _ => rfl) fun u ⟨vu, _, Hu⟩ su => ?_)
  have lu0 : CK2 base [] g u := .vs rg.scr.rdi vu
  have lu : CK2 base lpR g u := lu0.mono (by simp)
  have ru := rg.ck2 lu (by decide)
  have ub : u.gpr .rbx = BitVec.ofNat 64 (87 - j - 2) := by rw [lu0.keep.gpr _ (by decide), gb, fb]
  refine WP.mono_syms (last_ok u (by omega) ub) fun v ⟨⟨vz, vm, vx, vy⟩, kv⟩ sv sy => ?_
  have lv : CK2 base lpR u v := .regs (kv.mono (by decide)) vm
  have rv := ru.ck2 lv (by decide)
  have L : CK2 base lpR t v := (((la.trans lb).trans (lc.trans ld)).trans ((le.trans lf).trans lg)).trans (lu.trans lv)
  have Hv : Holds 0 9 v hK (seqX (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV 1 A0 A1 w x y) l0aO (i - 2)) s2B)) s3B) :=
    holds_same ru.scr.rdi rv.scr.rdi vm vx vy (by decide) Hu
  obtain ⟨ex, ey⟩ := hxy hc
  refine ⟨⟨rv, hent_next Ef (lg.trans (lu.trans lv)).keep (lg.trans (lu.trans lv)).unch cW2_hent (sv.trans (su.trans sg)),
    by rw [kv.gpr _ (by decide), ub]; congr 1; omega, I.keep.trans L.keep, (I.unch.trans L.unch).mono (by simp), _, _, _, x', y',
    holds_le Hv (by decide) (stepX 1 A0 A1 w x y x₁ y₁ x' y'),
    hN e₀ he 0 c₀ hc1 hc A0 hA0 x y (by rw [ex, hj, Nat.mul_zero, Nat.zero_add]) (by rw [ey, hj, Nat.mul_zero, Nat.zero_add]),
    hN e₀ he 1 c₀ hc1 hc A1 hA1 x₁ y₁ (by rw [ex₁, show 87 - (87 - j - 44) = 44 * 1 + 2 * c₀ + e₀ by omega])
      (by rw [ey₁, show 87 - (87 - j - 44) = 44 * 1 + 2 * c₀ + e₀ by omega]), fun h => by
      rw [show 2 * (c₀ + 1) + e₀ = j + 2 by omega]; exact hxy' h⟩,
    by rw [vz]; exact congrArg some (decide_eq_decide.2 (by omega))⟩

theorem loop_ok {Q : Point Cv} {B : Nat} {xy : Nat → Nat → Fin p × Fin p} (hN : Nx Q B xy) {s t : State} {e : Nat} (he : e < 2)
    (I : LI Q B base T xy e s e t) :
    WP isa (.loop Impl.Fe48.X86_64.P521.Avx2.HComb.step.inlineAll .ne) t fun u => LI Q B base T xy e s 22 u :=
  countLoop_ok (Q := fun u => LI Q B base T xy e s 22 u) (Inv := fun r u => LI Q B base T xy e s (22 - r) u) (n := 22 - e)
    (fun r u h1 h2 hi => WP.mono (step_ok hN (c₀ := 22 - r) he (by omega) (by omega) hi) fun v ⟨hv, zv⟩ =>
      ⟨by rw [show 22 - (r - 1) = 22 - r + 1 by omega]; exact hv, by rw [zv]; exact congrArg some (decide_eq_decide.2 (by omega))⟩)
    (fun _ h => by rw [Nat.sub_zero] at h; exact h) (by omega) (by rw [show 22 - (22 - e) = e by omega]; exact I)

/-- After a phase: both chains' sums. -/
structure PE (Q : Point Cv) (B : Nat) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (e : Nat) (s t : State) : Prop where
  rdy : CR base t
  ent : HEnt base T xy B t
  rbx : t.gpr .rbx = BitVec.ofNat 64 (43 - e)
  keep : CK2 base lpR s t
  acc : ∃ A0 A1 : J3 p, Holds 0 9 t (Wide.uK 9 136) (Wide.uX 1 A0 A1) ∧ InvJ Cv A0.X A0.Y A0.Z (zmul (chSum B e 0 22) Q) ∧
    InvJ Cv A1.X A1.Y A1.Z (zmul (chSum B e 1 22) Q)

def l0fO : List Out := [⟨145, 0, t1 4⟩, ⟨145, 1, t1 5⟩, ⟨145, 2, [⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨145, 3, t1 6⟩, ⟨154, 0, t1 7⟩, ⟨154, 1, t1 8⟩,
  ⟨154, 2, t1 9⟩, ⟨154, 3, t1 10⟩]
theorem l0f_run : Run par2 9 yp [(4480, 1408)] hK [.lin l0fO l0f] (Wide.uK 9 136) := by decide +kernel

theorem l0fX (A0 A1 : J3 p) (w x y : Fin p) : ∀ i < 8, seqX (hV 1 A0 A1 w x y) [.lin l0fO l0f] i = Wide.uX 1 A0 A1 i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [seqX, Blk.val, outX, l0fO, t1, evF, List.getD_cons_zero, List.getD_cons_succ, hV, Wide.uX, cX, Bool.cond_true, Bool.cond_false,
    Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

theorem phase_ok {Q : Point Cv} {B : Nat} {xy : Nat → Nat → Fin p × Fin p} (hN : Nx Q B xy) {s t : State} {e : Nat} (he : e < 2)
    (I : LI Q B base T xy e s e t) : WP isa Impl.Fe48.X86_64.P521.Avx2.HComb.phase.inlineAll t (PE Q B base T xy e s) := by
  have e0 : Impl.Fe48.X86_64.P521.Avx2.HComb.phase.inlineAll = .seq (.loop Impl.Fe48.X86_64.P521.Avx2.HComb.step.inlineAll .ne)
      (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) [.lin l0fO l0f]) := rfl
  rw [e0]
  refine WP.seq (WP.mono (loop_ok hN he I) fun a Ia => ?_)
  obtain ⟨A0, A1, w, x, y, H, hA0, hA1, _⟩ := Ia.acc
  refine WP.of_syms (WP.mono_syms (run_ok prods2 (by decide) l0f_run Ia.rdy.ctx2 H (y := Wide.uX 1 A0 A1) (l0fX A0 A1 w x y)) fun b ⟨vb, _, Hb⟩ sb _ => ?_)
  have lb : CK2 base [] a b := .vs Ia.rdy.scr.rdi vb
  exact ⟨Ia.rdy.ck2 lb (by decide), hent_next Ia.ent lb.keep lb.unch cW2_hent sb, by rw [lb.keep.gpr _ (by decide), Ia.rbx]; congr 1; omega,
    (CK2.mk Ia.keep Ia.unch).trans (lb.mono (by simp)), A0, A1, Hb, hA0, hA1⟩

/-- Both accumulators doubled, with an accumulator in slot `ST` kept. -/
theorem dbl_ok {s : State} (hc : CR base s) {A0 A1 C : J3 p} (H : Holds 0 9 s (Wide.uK 9 136 ++ tK) (dX A0 A1 C)) :
    WP isa Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll s fun t => CR base t ∧ CK2 base [] s t ∧
      Holds 0 9 t (Wide.uK 9 136 ++ tK) (dX A0.dbl A1.dbl C) := by
  rw [dbl_eqS]
  refine WP.mono (run_ok prods2 (by decide) dbl_run hc.ctx2 H (y := dX A0.dbl A1.dbl C) (dblX A0 A1 C)) fun t ⟨vt, _, Ht⟩ => ?_
  have lt : CK2 base [] s t := .vs hc.scr.rdi vt
  exact ⟨hc.ck2 lt (by decide), lt, Ht⟩
end

/-! ## The first entries -/

def c1O : List Out := [⟨216, 0, t1 0⟩, ⟨216, 1, t1 1⟩]
def c1K : List Ent := [⟨216, 0, 1⟩, ⟨216, 1, 2⟩]
def c2K : List Ent := eK ++ c1K ++ [⟨136, 3, 1⟩]
def c2O : List Out := [⟨0, 0, t1 4⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 3⟩, ⟨0, 3, t1 0⟩, ⟨225, 1, t1 1⟩]
def yK : List Ent := [⟨yp, 0, 1⟩, ⟨yp, 1, 1⟩, ⟨yp, 2, 1⟩, ⟨yp, 3, 1⟩]
def c3O : List Out := [⟨145, 0, t1 0⟩, ⟨145, 1, t1 0⟩, ⟨145, 3, t1 3⟩, ⟨154, 0, t1 0⟩, ⟨154, 1, t1 0⟩, ⟨154, 2, t1 2⟩, ⟨154, 3, t1 1⟩, ⟨225, 1, t1 4⟩]
def c3K : List Ent := [⟨145, 0, 1⟩, ⟨145, 1, 1⟩, ⟨145, 3, 1⟩, ⟨154, 0, 1⟩, ⟨154, 1, 1⟩, ⟨154, 2, 1⟩, ⟨154, 3, 1⟩, ⟨225, 1, 2⟩]
def c4O : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, []⟩, ⟨0, 3, t1 9⟩, ⟨145, 0, t1 2⟩, ⟨145, 1, t1 3⟩, ⟨145, 3, t1 4⟩, ⟨154, 0, t1 5⟩,
  ⟨154, 1, t1 6⟩, ⟨154, 2, t1 7⟩, ⟨154, 3, t1 8⟩]
def c4R : List Ent := [⟨145, 0, 1⟩, ⟨145, 1, 1⟩, ⟨145, 3, 1⟩, ⟨154, 0, 1⟩, ⟨154, 1, 1⟩, ⟨154, 2, 1⟩, ⟨154, 3, 1⟩]

/-- The registers' elements of an entry's products. -/
def k2 : List Ent := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩]
def k4 : List Ent := [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨0, 3, 2⟩]

theorem c1_run : Run par2 9 yp [(4480, 1408)] eK [.lin c1O c1] c1K := by decide +kernel
theorem c2_run : Run par2 9 yp [(4480, 1408)] c2K [.lin c2O c2] (k2 ++ [⟨225, 1, 2⟩]) := by decide +kernel
theorem c3_run : Run par2 9 yp [(4480, 1408)] (k2 ++ (yK ++ [⟨225, 1, 2⟩])) [.mul, .lin c3O c3] c3K := by decide +kernel
theorem c4_run : Run par2 9 yp [(4480, 1408)] (eK ++ c3K) [.lin c4O c4] (k4 ++ c4R) := by decide +kernel
theorem m4_run : Run par2 9 yp [(4480, 1408)] (k4 ++ (yK ++ c4R)) [.mul] hK := by decide +kernel

/-- `ρ` as the second factors of a product. -/
def ysX (ρ : Fin p) (f : Nat → Fin p) (i : Nat) : Fin p := if i < 4 then f i else if i < 8 then ρ else f (i - 4)

theorem getD_hi {K K' : List Ent} {i : Nat} (h : K.length ≤ i) : (K ++ K').getD i .zero = K'.getD (i - K.length) .zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

theorem getD_lo {K K' : List Ent} {i : Nat} (h : i < K.length) : (K ++ K').getD i .zero = K.getD i .zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem holds_ys {s : State} {L K : List Ent} (hL : L.length = 4) {f : Nat → Fin p} (h : Holds 0 9 s (L ++ K) f)
    (hy : ∀ k < 4, Hd 0 9 s ⟨yp, k, 1⟩ (1 : Fin p)) : Holds 0 9 s (L ++ (yK ++ K)) (ysX 1 f) := fun i hi => by
  have hY : yK.length = 4 := rfl
  simp only [List.length_append, hL, hY] at hi
  unfold ysX
  by_cases h1 : i < 4
  · rw [ite_eq_left h1]
    have := h i (by simp only [List.length_append, hL]; omega)
    rw [getD_lo (K := L) (by omega)] at this ⊢
    exact this
  · rw [ite_eq_right h1]
    by_cases h2 : i < 8
    · rw [ite_eq_left h2, getD_hi (K := L) (by omega), getD_lo (K := yK) (by omega), hL]
      rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl <;> exact hy _ (by decide)
    · rw [ite_eq_right h2]
      have := h (i - 4) (by simp only [List.length_append, hL]; omega)
      rw [getD_hi (K := L) (by omega), hL] at this
      rw [getD_hi (K := L) (by omega), getD_hi (K := yK) (by omega), hL, hY]
      rwa [show i - 4 - 4 = i - 4 - 4 from rfl] at this

/-- The prologue's values. -/
theorem startX (ρ x₀ y₀ x₁ y₁ x y : Fin p) : ∀ i < 11,
    seqX (ysX ρ (seqX (selX x y fun j => seqX (ysX ρ (seqX (fun i => if i < (eK ++ c1K).length then
      selX x₀ y₀ (fun j => seqX (eX x₁ y₁) [.lin c1O c1] (j - 2)) i else (fun _ => (1 : Fin p)) (i - (eK ++ c1K).length)) [.lin c2O c2]))
      [.mul, .lin c3O c3] (j - 2)) [.lin c4O c4])) [.mul] i = hV ρ ⟨x₀ * ρ, y₀ * ρ, 1⟩ ⟨x₁ * ρ, y₁ * ρ, 1⟩ 0 x y i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [selX, ysX, seqX, Blk.val, outX, c1O, c2O, c3O, c4O, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, hV, eX,
      eK, c1K, List.length_append, List.length_cons, List.length_nil,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

section
variable {base T : Addr}

/-- `1` in lane `3` of slot `SE`, which elements `K` are not in. -/
theorem one1_ok {s : State} (hc : CR base s) {K : List Ent}
    (hK : ∀ a ∈ K, 32 ≤ a.b ∧ a.b + 9 ≤ 2 ^ 20 ∧ a.k < 4 ∧ (a.b = 136 ∧ a.k < 3 ∨ 145 ≤ a.b)) {f : Nat → Fin p} (h : Holds 0 9 s K f) :
    WP isa (.block one1) s fun t => CK base [.rax] s t ∧ Holds 0 9 t (K ++ [⟨136, 3, 1⟩]) fun i => if i < K.length then f i else (fun _ => 1) (i - K.length) := by
  have hn := hc.scr.nowrap
  unfold one1
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hc.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Fe48.X86_64.P521.Avx2.zl_ok sa ax 8 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  refine WP.mono (VG.Proof.Fe48.X86_64.P521.one_ok sb) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((3352, 8) :: (List.range 8).map fun i => (3352 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have hW : ∀ w ∈ ((3352, 8) :: (List.range 8).map fun i => (3352 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 3328 ≤ w.1 ∧ w.1 + w.2 ≤ 3616 := by decide
  have lc : CK base [.rax] s c := ⟨(ka.trans (kb.mono (by simp))).trans kc, U.cover fun w hw => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
    have := hW w hw; dsimp only; omega⟩⟩
  refine ⟨lc, Holds.mk (K' := [⟨136, 3, 1⟩]) (y := fun _ => (1 : Fin p)) (fun i hi => ?_) (fun i hi => ?_)⟩
  · have ha : K.getD i .zero ∈ K := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    obtain ⟨h1, h2, h3, h4⟩ := hK _ ha
    exact hd_unch hc.scr.rdi sc'.rdi U ⟨h1, h2, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)
  · have hi : i = 0 := by simpa using hi
    subst hi
    exact (ment_hd sc'.rdi (by decide)).2 (ment_one c3 fun i hi => by rw [Uc.word (by simp; omega) (by omega)]; exact zb i hi)

/-- The first entries: chain 0's of digit `1`, chain 1's of digit `45`, and chain 0's next of digit `3`. -/
theorem start_ok {Q : Point Cv} {B : Nat} {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hE : HEnt base T xy B s) (hb : s.gpr .rbx = 0)
    (hf0 : InvJ Cv (hpt xy B 1).1 (hpt xy B 1).2 1 (zmul (hLoS B 6 4 2 1) Q)) (hf1 : InvJ Cv (hpt xy B 45).1 (hpt xy B 45).2 1 (zmul (hLoS B 6 4 3 1) Q)) :
    WP isa Impl.Fe48.X86_64.P521.Avx2.HComb.start.inlineAll s (LI Q B base T xy 1 s 1) := by
  have e0 : Impl.Fe48.X86_64.P521.Avx2.HComb.start.inlineAll = .seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 42))])
      (.seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) (.seq (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) [.lin c1O c1])
      (.seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 44))]) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode)
      (.seq (.block one1) (.seq (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) [.lin c2O c2]) (.seq (.block sg1)
      (.seq (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) [.mul, .lin c3O c3]) (.seq (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 2))])
      (.seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) (.seq (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) [.lin c4O c4])
      (.seq (.block sg1) (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) [.mul]))))))))))))) := rfl
  have hs := hc.scr
  refine WP.of_syms ?_
  rw [e0]
  -- chain 1's first entry
  refine WP.seq (WP.mono_syms (addRbx_ok s (i := 0) (k := 42) (by decide) (by rw [hb]; rfl)) fun a ⟨⟨ab, am⟩, ka⟩ sa => ?_)
  have la : CK2 base lpR s a := .regs (ka.mono (by decide)) am
  have ra := hc.ck2 la (by decide)
  have Ea := hent_next hE la.keep la.unch cW2_hent sa
  refine WP.seq (WP.mono_syms (point0_ok ra Ea (i := 42) (by decide) ab) fun b ⟨kb, bb, Hb⟩ sb => ?_)
  have lb := ck2_lpR kb
  have rb := ra.ck2 lb (by decide)
  refine WP.seq (WP.mono_syms (run_ok prods2 (by decide) c1_run rb.ctx2 Hb fun _ _ => rfl) fun c ⟨vc, _, Hc⟩ sc => ?_)
  have lc0 : CK2 base [] b c := .vs rb.scr.rdi vc
  have lc : CK2 base lpR b c := lc0.mono (by simp)
  have rc := rb.ck2 lc (by decide)
  refine WP.seq (WP.mono_syms (addRbx_ok c (i := 42) (k := 44) (by decide) (by rw [lc0.keep.gpr _ (by decide), bb])) fun d ⟨⟨db, dm⟩, kd⟩ sd => ?_)
  have ld : CK2 base lpR c d := .regs (kd.mono (by decide)) dm
  have rd := rc.ck2 ld (by decide)
  have Hd' := holds_un 0 8192 rc.scr.rdi rd.scr.rdi (W := []) (by rw [dm]; exact Unch.refl _ _ _) (by simp) (by decide) Hc
  have Ed := hent_next Ea ((lb.trans lc).trans ld).keep ((lb.trans lc).trans ld).unch cW2_hent (sd.trans (sc.trans sb))
  -- chain 0's first entry
  refine WP.seq (WP.mono_syms (sel_ok rd Ed (i := 86) (by decide) db (K := c1K) (by decide) (by decide +kernel) (by decide +kernel) Hd')
    fun e ⟨ke, eb, x₀, y₀, He, ex₀, ey₀⟩ se => ?_)
  have le := ke
  have re := rd.ck2 le (by decide)
  refine WP.seq (WP.mono_syms (one1_ok re (K := eK ++ c1K) (by decide) He) fun f ⟨kf, Hf⟩ sf => ?_)
  have lf : CK2 base lpR e f := (CK2.of kf).mono (by decide)
  have rf := re.ck2 lf (by decide)
  refine WP.seq (WP.mono_syms (run_ok prods2 (by decide) c2_run rf.ctx2 Hf fun _ _ => rfl) fun g ⟨vg, _, Hg⟩ sg => ?_)
  have lg0 : CK2 base [] f g := .vs rf.scr.rdi vg
  have lg : CK2 base lpR f g := lg0.mono (by simp)
  have rg := rf.ck2 lg (by decide)
  refine WP.seq (WP.mono_syms (sg1K_ok rg (by decide) Hg) fun h ⟨lh0, Hh, hy⟩ sh => ?_)
  have lh : CK2 base lpR g h := (CK2.of lh0).mono (by decide)
  have rh := rg.ck2 lh (by decide)
  refine WP.seq (WP.mono_syms (run_ok prods2 (by decide) c3_run rh.ctx2 (holds_ys rfl Hh hy) fun _ _ => rfl) fun i ⟨vi, _, Hi⟩ si => ?_)
  have li0 : CK2 base [] h i := .vs rh.scr.rdi vi
  have li : CK2 base lpR h i := li0.mono (by simp)
  have ri := rh.ck2 li (by decide)
  have ib : i.gpr .rbx = BitVec.ofNat 64 86 := by
    rw [li0.keep.gpr _ (by decide), lh0.keep.gpr _ (by decide), lg0.keep.gpr _ (by decide), kf.keep.gpr _ (by decide), eb, db]
  -- chain 0's second entry
  refine WP.seq (WP.mono_syms (subRbx_ok i (i := 86) (k := 2) (by decide) (by decide) (by decide) ib) fun j ⟨⟨jb, jm⟩, kj⟩ sj => ?_)
  have lj : CK2 base lpR i j := .regs (kj.mono (by decide)) jm
  have rj := ri.ck2 lj (by decide)
  have Hj := holds_un 0 8192 ri.scr.rdi rj.scr.rdi (W := []) (by rw [jm]; exact Unch.refl _ _ _) (by simp) (by decide) Hi
  have Ej := hent_next Ed ((((le.trans lf).trans lg).trans (lh.trans li)).trans lj).keep ((((le.trans lf).trans lg).trans (lh.trans li)).trans lj).unch cW2_hent
    (sj.trans (si.trans (sh.trans (sg.trans (sf.trans se)))))
  refine WP.seq (WP.mono_syms (sel_ok rj Ej (i := 84) (by decide) jb (K := c3K) (by decide) (by decide +kernel) (by decide +kernel) Hj)
    fun k ⟨kk, kb', x, y, Hk, ex, ey⟩ sk => ?_)
  have lk := kk
  have rk := rj.ck2 lk (by decide)
  refine WP.seq (WP.mono_syms (run_ok prods2 (by decide) c4_run rk.ctx2 Hk fun _ _ => rfl) fun l ⟨vl, _, Hl⟩ sl => ?_)
  have ll0 : CK2 base [] k l := .vs rk.scr.rdi vl
  have ll : CK2 base lpR k l := ll0.mono (by simp)
  have rl := rk.ck2 ll (by decide)
  refine WP.seq (WP.mono_syms (sg1K_ok rl (by decide) Hl) fun m ⟨lm0, Hm, hym⟩ sm => ?_)
  have lm : CK2 base lpR l m := (CK2.of lm0).mono (by decide)
  have rm := rl.ck2 lm (by decide)
  refine WP.mono_syms (run_ok prods2 (by decide) m4_run rm.ctx2 (holds_ys rfl Hm hym) fun _ _ => rfl) fun t ⟨vt, _, Ht⟩ st _ => ?_
  have lt0 : CK2 base [] m t := .vs rm.scr.rdi vt
  have lt : CK2 base lpR m t := lt0.mono (by simp)
  have L : CK2 base lpR s t := ((((la.trans (lb.trans lc)).trans (ld.trans le)).trans (lf.trans lg)).trans ((lh.trans li).trans (lj.trans lk))).trans
    (ll.trans (lm.trans lt))
  refine ⟨rm.ck2 lt (by decide), hent_next Ej (lk.trans (ll.trans (lm.trans lt))).keep
      (lk.trans (ll.trans (lm.trans lt))).unch cW2_hent (st.trans (sm.trans (sl.trans sk))),
    ?_, L.keep, L.unch, ⟨x₀ * 1, y₀ * 1, 1⟩, ⟨(hpt xy B (87 - 42)).1 * 1, (hpt xy B (87 - 42)).2 * 1, 1⟩, 0, x, y,
    holds_le Ht (by decide) (startX 1 x₀ y₀ (hpt xy B (87 - 42)).1 (hpt xy B (87 - 42)).2 x y), ?_, ?_, fun _ => ⟨ex, ey⟩⟩
  · rw [lt0.keep.gpr _ (by decide), lm0.keep.gpr _ (by decide), ll0.keep.gpr _ (by decide), kb', jb]
  · show InvJ Cv (x₀ * (1 : Fin p)) (y₀ * (1 : Fin p)) 1 _
    rw [Fin.mul_one, Fin.mul_one, ex₀, ey₀]; exact hf0
  · show InvJ Cv ((hpt xy B (87 - 42)).1 * (1 : Fin p)) ((hpt xy B (87 - 42)).2 * (1 : Fin p)) 1 _
    rw [Fin.mul_one, Fin.mul_one]; exact hf1
end

/-! ## Between the phases -/

def c5K : List Ent := (eK ++ Wide.uK 9 136) ++ yK
def c5O : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, []⟩, ⟨0, 3, t1 4⟩, ⟨yp, 0, t1 2⟩, ⟨yp, 1, t1 3⟩, ⟨yp, 2, t1 12⟩, ⟨yp, 3, t1 13⟩,
  ⟨145, 0, t1 2⟩, ⟨145, 1, t1 3⟩, ⟨145, 3, t1 5⟩, ⟨154, 0, t1 6⟩, ⟨154, 1, t1 7⟩, ⟨154, 2, t1 8⟩, ⟨154, 3, t1 9⟩]
theorem c5_run : Run par2 9 yp [(4480, 1408)] c5K [.lin c5O c5, .mul] hK := by decide +kernel

theorem c5X (A0 A1 : J3 p) (x y : Fin p) : ∀ i < 11,
    seqX (fun i => if i < 10 then selX x y (fun j => Wide.uX 1 A0 A1 (j - 2)) i else 1) [.lin c5O c5, .mul] i = hV 1 A0 A1 0 x y i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [selX, seqX, Blk.val, outX, c5O, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, hV, eX, Wide.uX, cX,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

theorem holds_ones {s : State} {K : List Ent} {f : Nat → Fin p} (h : Holds 0 9 s K f) (hy : ∀ k < 4, Hd 0 9 s ⟨yp, k, 1⟩ (1 : Fin p)) :
    Holds 0 9 s (K ++ yK) fun i => if i < K.length then f i else 1 :=
  Holds.mk h (K' := yK) (y := fun _ => 1) fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact hy _ (by decide)

section
variable {base T : Addr}

/-- A doubling that needs nothing of slot `ST`. -/
theorem dblS_ok {s : State} (hc : CR base s) {A0 A1 : J3 p} (H : Holds 0 9 s (Wide.uK 9 136) (Wide.uX 1 A0 A1)) :
    WP isa Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll s fun t => CR base t ∧ CK2 base [] s t ∧
      Holds 0 9 t (Wide.uK 9 136) (Wide.uX 1 A0.dbl A1.dbl) := by
  rw [dbl_eq]
  refine WP.mono (run_ok prods2 (by decide) dbl0_run hc.ctx2 H (y := Wide.uX 1 A0.dbl A1.dbl) fun i hi => ?_) fun t ⟨vt, _, Ht⟩ => ?_
  · exact dbl0X A0 A1 i hi
  have lt : CK2 base [] s t := .vs hc.scr.rdi vt
  exact ⟨hc.ck2 lt (by decide), lt, Ht⟩

/-- The second phase's start: both sums doubled twice, and chain 0's entry of digit `0`. -/
theorem next_ok {Q : Point Cv} (hC : Law Cv) (ha : AM3 Cv) (hP : onCurve Cv Q = true) {B : Nat} {xy : Nat → Nat → Fin p × Fin p} {s t : State}
    (I : PE Q B base T xy 1 s t) : WP isa Impl.Fe48.X86_64.P521.Avx2.HComb.next.inlineAll t (LI Q B base T xy 0 s 0) := by
  have e0 : Impl.Fe48.X86_64.P521.Avx2.HComb.next.inlineAll = .seq Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll
      (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll (.seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 45))])
      (.seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) (.seq (.block sg1)
      (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) [.lin c5O c5, .mul]))))) := rfl
  obtain ⟨A0, A1, H, hA0, hA1⟩ := I.acc
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq (WP.mono_syms (dblS_ok I.rdy H) fun a ⟨ra, la, Ha⟩ sa => ?_)
  refine WP.seq (WP.mono_syms (dblS_ok ra Ha) fun b ⟨rb, lb, Hb⟩ sb => ?_)
  refine WP.seq (WP.mono_syms (addRbx_ok b (i := 42) (k := 45) (by decide) (by
    rw [lb.keep.gpr _ (by decide), la.keep.gpr _ (by decide)]; exact I.rbx)) fun c ⟨⟨cb, cm⟩, kc⟩ sc => ?_)
  have lc : CK2 base lpR b c := .regs (kc.mono (by decide)) cm
  have rc := rb.ck2 lc (by decide)
  have Hc := holds_un 0 8192 rb.scr.rdi rc.scr.rdi (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by simp) (by decide) Hb
  have Lc : CK2 base lpR t c := ((la.trans lb).mono (by simp)).trans lc
  have Ec := hent_next I.ent Lc.keep Lc.unch cW2_hent (sc.trans (sb.trans sa))
  refine WP.seq (WP.mono_syms (sel_ok rc Ec (i := 87) (by decide) cb (K := Wide.uK 9 136) (by decide) (by decide +kernel) (by decide +kernel) Hc)
    fun d ⟨ld, db, x, y, Hd, ex, ey⟩ sd => ?_)
  have rd := rc.ck2 ld (by decide)
  refine WP.seq (WP.mono_syms (sg1K_ok rd (by decide) Hd) fun f ⟨lf0, Hf, hy⟩ sf => ?_)
  have lf : CK2 base lpR d f := (CK2.of lf0).mono (by decide)
  have rf := rd.ck2 lf (by decide)
  refine WP.mono_syms (run_ok prods2 (by decide) c5_run rf.ctx2 (holds_ones Hf hy) (y := hV 1 A0.dbl.dbl A1.dbl.dbl 0 x y)
    (c5X A0.dbl.dbl A1.dbl.dbl x y)) fun g ⟨vg, _, Hg⟩ sg _ => ?_
  have lg0 : CK2 base [] f g := .vs rf.scr.rdi vg
  have lg : CK2 base lpR f g := lg0.mono (by simp)
  have L := (ld.trans lf).trans lg
  have K := (I.keep.trans Lc).trans L
  exact ⟨rf.ck2 lg (by decide), hent_next Ec L.keep L.unch cW2_hent (sg.trans (sf.trans sd)),
    by rw [lg0.keep.gpr _ (by decide), lf0.keep.gpr _ (by decide), db, cb], K.keep, K.unch, _, _, 0, x, y, Hg, quad_ok hC ha hP hA0,
    quad_ok hC ha hP hA1, fun _ => ⟨ex, ey⟩⟩
end

/-! ## The sum -/

def uA' : List Blk := [.lin (mo (Wide.u0O 9 136)) (Impl.Fe48.X86_64.P521.Avx2.HComb.sum0 9 SLOTS), .mul,
  .lin (mo (Wide.u1O 9 136)) (Impl.Fe48.X86_64.P521.Avx2.HComb.sum1 9 SLOTS), .mul]
def uB' : List Blk := [.lin (mo (Wide.u2O 9 136)) (Impl.Fe48.X86_64.P521.Avx2.HComb.sum2 9 SLOTS), .mul,
  .lin (mo (Wide.u3O 9 136)) (Impl.Fe48.X86_64.P521.Avx2.HComb.sum3 9 SLOTS), .mul, .lin (mo (Wide.u4O 9)) (Impl.Fe48.X86_64.P521.Avx2.HComb.sum4 9 SLOTS), .mul]
theorem uA_run : Run par0 9 yp [(4480, 1408)] (Wide.uK 9 136) uA' (Wide.uM 9 136) := by decide +kernel
theorem uB_run : Run par0 9 yp [(4480, 1408)] (Wide.uM 9 136 ++ [⟨yp, 1, 1⟩]) uB' one4 := by decide +kernel

theorem seqX_uA {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uA' = seqX x (Wide.uA 9 136 SLOTS) := by
  simp only [uA', Wide.uA, seqX, Blk.val, outX_mo]
theorem seqX_uB {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uB' = seqX x (Wide.uB 9 136 SLOTS) := by
  simp only [uB', Wide.uB, seqX, Blk.val, outX_mo]

theorem sum_eq' : (Impl.Fe48.X86_64.P521.Avx2.HComb.sum Impl.Fe48.X86_64.P521.Avx2.mul4).inlineAll =
    .seq (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) uA') (.seq (.block sg1) (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) uB')) := rfl

theorem sX_eq (A : J3 p) : Wide.sX 1 A 0 = A.X * (A.Z * A.Z * A.Z) ∧ Wide.sX 1 A 1 = A.Y * (A.Z * A.Z) ∧ Wide.sX 1 A 2 = A.Z * A.Z * (A.Z * A.Z * A.Z) := by
  simp only [Wide.sX, Fin.one_mul, Fin.mul_one, and_self]

section
variable {base : Addr}

/-- What the code after the loop writes, the conversion's too. -/
def tW : List (Nat × Nat) := [(1072, 288), (1992, 144), (2224, 72), (2880, 144), (3328, 3424)]

/-- From both chains' sums: the first and twice the second, to `R`. -/
theorem tail_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A0 A1 : J3 p}
    (H : Holds 0 9 s (Wide.uK 9 136) (Wide.uX 1 A0 A1)) :
    WP isa (.seq (.block saveA) (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll (.seq (.block restA)
      (.seq (Impl.Fe48.X86_64.P521.Avx2.HComb.sum Impl.Fe48.X86_64.P521.Avx2.mul4).inlineAll (Impl.Fe48.X86_64.P521.Avx2.toW M).inline)))) s fun t =>
      KeepRegs (powClob 9) s t ∧ Unch base tW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      tm base t.mem 1072 = 2 * ((A0.add A1.dbl).X * ((A0.add A1.dbl).Z * (A0.add A1.dbl).Z * (A0.add A1.dbl).Z)) ∧
      tm base t.mem 1144 = 2 * ((A0.add A1.dbl).Y * ((A0.add A1.dbl).Z * (A0.add A1.dbl).Z)) ∧
      tm base t.mem 1216 = 2 * ((A0.add A1.dbl).Z * (A0.add A1.dbl).Z * ((A0.add A1.dbl).Z * (A0.add A1.dbl).Z * (A0.add A1.dbl).Z)) := by
  have hs := hc.scr
  have nw := hs.nowrap
  refine WP.seq (WP.mono (run_ok prods2 (by decide) save_run hc.ctx2 H (y := dX A0 A1 A0) fun i hi => ?_) fun a ⟨va, _, Ha⟩ => ?_)
  · have hi : i < 12 := hi
    show outX _ saveO i = _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact one_term _ _
  have la : CK2 base [] s a := .vs hs.rdi va
  have ra := hc.ck2 la (by decide)
  refine WP.seq (WP.mono (dbl_ok ra Ha) fun b ⟨rb, lb, Hb⟩ => ?_)
  refine WP.seq (WP.mono (run_ok prods2 (by decide) rest_run rb.ctx2 Hb (y := Wide.uX 1 A0 A1.dbl) fun i hi => ?_) fun d ⟨vd, _, Hd'⟩ => ?_)
  · have hi : i < 8 := hi
    show outX _ restO i = _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _
  have ld : CK2 base [] b d := .vs rb.scr.rdi vd
  have rd := rb.ck2 ld (by decide)
  -- the sum
  rw [sum_eq']
  refine WP.seq (WP.seq (WP.mono (run_ok pts.fld0 (by decide) uA_run rd.ctx Hd' fun _ _ => rfl) fun f ⟨vf, _, Hf⟩ => ?_))
  have lf : CK base [] d f := .vs rd.scr.rdi vf
  have rf := rd.ck lf (by decide)
  refine WP.seq (WP.mono (sg1K_ok rf (by decide) Hf) fun g ⟨lg, Hg, Yg⟩ => ?_)
  have rg := rf.ck lg (by decide)
  have Hg' := Holds.mk Hg (K' := [⟨yp, 1, 1⟩]) (y := fun _ => (1 : Fin p)) fun i hi => by
    have hi : i = 0 := by simpa using hi
    subst hi; exact Yg 1 (by decide)
  refine WP.mono (run_ok pts.fld0 (by decide) uB_run rg.ctx Hg' (y := Wide.sX 1 (A0.add A1.dbl)) fun i hi => by
    rw [seqX_uB]
    refine Wide.sumX 9 136 SLOTS 1 A0 A1.dbl (fun j hj => ?_) rfl i hi
    rw [ite_eq_left (show j < (Wide.uM 9 136).length by simp only [Wide.uM, one4, List.length_append, List.length_cons, List.length_nil]; omega), ← seqX_uA])
    fun u ⟨vu, _, Hu⟩ => ?_
  have lu : CK base [] g u := .vs rg.scr.rdi vu
  have ru := rg.ck lu (by decide)
  have lfu : CK base [.rax] d u := (lf.mono (by simp)).trans (lg.trans (lu.mono (by simp)))
  have Ksu : KeepRegs (powClob 9) s u := ((la.keep.mono (by simp)).trans (lb.keep.mono (by decide))).trans ((ld.keep.mono (by simp)).trans
    (lfu.keep.mono (by decide)))
  have tr {m₁ m₂ m₃ : Mem} (a : Unch base tW m₁ m₂) (b : Unch base tW m₂ m₃) : Unch base tW m₁ m₃ := (a.trans b).cover (by decide)
  have Usu : Unch base tW s.mem u.mem := tr (tr (la.unch.cover (by decide)) (lb.unch.cover (by decide)))
    (tr (ld.unch.cover (by decide)) (lfu.unch.cover (by decide)))
  obtain ⟨o0, o1, o2⟩ := sX_eq (A0.add A1.dbl)
  refine WP.mono (toW_ok h ru.scr (hM.unch Usu (by rw [h.n, h.mo]; decide) nw) (ru.ctx.zs (by decide) (by decide)) (by decide) Hu)
    fun t ⟨Ft, Mt, lt, x0, x1, x2⟩ => ⟨Ksu.trans (Ft.keep.mono (by decide)), (Usu.trans Ft.unch).cover (by decide), Mt, lt,
      by rw [x0, o0], by rw [x1, o1], by rw [x2, o2]⟩
end

/-! ## The set-up -/

section
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P521.HComb (c0_lt k_c0)
open VG.Impl.Fe48.X86_64.P521.HComb (c0)

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.KC)),
    .alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2560 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.KC).signExtend 64 = BitVec.ofNat 64 2560 := by decide
  xrun [i1]

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(2560, 192), (3024, 80)]

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.init) s fun t => CR base t ∧
    t.gpr .rbx = 0 ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    wordsVal t.mem base 3024 10 = wordsVal s.mem base 2296 9 + c0 := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (addConst_ok hs (n := 9) (src := 2296) (dst := 3024) (c := c0) (by decide) (by decide) (by decide) (Or.inl (by decide))
    c0_lt (k_c0 (wordsVal_lt s.mem base 2296 9))) fun a ⟨av, ka, Oa⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok ha (n := 24) (o := 2560) (x := Impl.Fe48.X86_64.P521.Avx2.knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := ha.of_keepRegs kd (by decide)
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := ((ka.mono (by decide)).trans (kd.mono (by decide))).trans (ke.mono (by decide))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kat_of dv, by rw [e10, hd.rdi]⟩, eb, K, ?_, ?_⟩
  · rw [em]; exact (Oa.unch.trans Od'.unch).cover (by decide)
  · rw [em, Od'.unch.wordsVal (by decide) (by omega)]; exact av
end

/-! ## The comb -/

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {Q : Point Cv}
open VG.Impl.Fe48.X86_64.P521.HComb (c0)

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (2560, 192), (2880, 144), (3024, 80), (3328, 3424)]

/-- Chain `h`'s sum after both phases. -/
theorem ch_eq (B : Nat) {h : Nat} (hh : h < 2) : chSum B 0 h 22 = hLo B 6 h 44 := by
  rw [← VG.Proof.P521.hHalf_two B hh]
  unfold chSum hHalf
  rw [ite_eq_right (by decide), Nat.add_comm h 2]; rfl

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) (hI : (VG.Impl.Weierstrass.X86_64.fprogB M VG.Proof.Fe48.X86_64.P521.wOps).InlineOk = true) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity) (h2 : Spec.Weierstrass.add Q Q = G Cv)
    (hn : mul Cv.n Q = .infinity) (hent : ∀ c < 22, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) Q)) {k : Nat}
    (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (Impl.Fe48.X86_64.P521.Avx2.HComb.comb M).inlineAll s fun t => KeepRegs (powClob 9) s t ∧ Unch base fW s.mem t.mem ∧
      ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have eW : (Impl.Fe48.X86_64.P521.Avx2.toW M).inlineAll = (Impl.Fe48.X86_64.P521.Avx2.toW M).inline := by
    exact congrArg (Code.seq _) (Code.inlineOkN_of_inlineOk hI).2
  have e0 : (Impl.Fe48.X86_64.P521.Avx2.HComb.comb M).inlineAll = .seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.init)
      (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.start.inlineAll (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.phase.inlineAll
      (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.next.inlineAll (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.phase.inlineAll
      (.seq (.block saveA) (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inlineAll (.seq (.block restA)
      (.seq (Impl.Fe48.X86_64.P521.Avx2.HComb.sum Impl.Fe48.X86_64.P521.Avx2.mul4).inlineAll (Impl.Fe48.X86_64.P521.Avx2.toW M).inline)))))))) := by
    rw [← eW]; rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, ab, ka, Ua, dk⟩ sa => ?_)
  rw [hk] at dk
  have Ea : HEnt base T xy (k + c0) a := ⟨hT.next ka Ua (by decide) sa, dk⟩
  have hN := nx_ok hC ha hO hP hP0 hent (k + c0)
  refine WP.seq (WP.mono (start_ok (Q := Q) ra Ea ab (VG.Proof.Fe48.X86_64.P521.HComb.f_ok hC hent _ 0) (VG.Proof.Fe48.X86_64.P521.HComb.f_ok hC hent _ 1)) fun b Ib => ?_)
  refine WP.seq (WP.mono (phase_ok hN (by decide) Ib) fun c Ic => ?_)
  refine WP.seq (WP.mono (next_ok hC ha hP Ic) fun c' Ic' => ?_)
  refine WP.seq (WP.mono (phase_ok hN (by decide) Ic') fun d Id => ?_)
  obtain ⟨A0, A1, Hd, hA0, hA1⟩ := Id.acc
  rw [ch_eq _ (by decide)] at hA0 hA1
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Id.keep.unch).cover (by decide)
  refine WP.mono (tail_ok h Id.rdy (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) Hd) fun t ⟨kt, Ut, Mt, lt, ex, ey, ez⟩ => ?_
  refine ⟨(ka.mono (by decide)).trans ((Id.keep.keep.mono (by decide)).trans kt), (Uad.trans Ut).cover (by decide), Mt, lt, fun h0 h1 => ?_⟩
  obtain ⟨hJ, hne⟩ := P521.HComb.sum_ok hC ha hO hP hP0 h2 hn h0 h1 hA0 hA1
  exact out_rep hC (c := 2) (by decide +kernel) hJ hne ex ey ez
end

end VG.Proof.Fe48.X86_64.P521.Avx2.HComb
