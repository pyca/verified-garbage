module

-- separate module: the proof of the block functions is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Proof.Camellia.Common
public import VerifiedGarbage.Proof.Camellia.PPC64LE.Round
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.VBlocks.PPC64LE.Copy

/-!
# Camellia's pairs, subkeys and blocks on PPC64LE's vector registers

The rounds and FL on every pair (`rounds1_run`, `flCode_run`), the subkeys
from the schedule (`loadKey_run`), and the blocks from memory and back
(`loadPairs_run`, `storeOne_run`, `Impl/Camellia/PPC64LE/Layers.lean`).
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.Camellia.PPC64LE
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE
open VG.Spec.Camellia (wordAt blockAt encodeBlock decodeBlock)

/-! ## The pairs -/

/-- The halves of block `e` of pair `j`. -/
def stOf (f : VSR → BitVec 128) (j e : Nat) : BitVec 64 × BitVec 64 := (half (f (xr (2 * j))) e, half (f (xr (2 * j + 1))) e)

/-- The registers of pair `j`, and of the first `n`. -/
def pregs (j : Nat) : List VSR := [xr (2 * j), xr (2 * j + 1)]
def ps (n : Nat) : List VSR := (List.range n).flatMap pregs

theorem ps_succ (n : Nat) : ps (n + 1) = ps n ++ pregs n := by
  simp only [ps, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem stOf_congr {f g : VSR → BitVec 128} {j : Nat} (h : ∀ x ∈ pregs j, f x = g x) (e : Nat) : stOf f j e = stOf g j e := by
  simp only [stOf, h (xr (2 * j)) (by simp [pregs]), h (xr (2 * j + 1)) (by simp [pregs])]

theorem pregs_word : ∀ j < 4, ∀ x ∈ pregs j, Word x ∧ x ≠ .v .v0 := by decide
theorem pregs_sep : ∀ i < 4, ∀ j < 4, i = j ∨ ∀ x ∈ pregs i, x ∉ pregs j := by decide
theorem pair_ne : ∀ j < 4, xr (2 * j) ≠ xr (2 * j + 1) := by decide

theorem ps_mem {n : Nat} {x : VSR} (h : x ∈ ps n) : ∃ j < n, x ∈ pregs j := by
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp h
  exact ⟨j, List.mem_range.mp hj, hx⟩

theorem mem_ps {n j : Nat} (h : j < n) {x : VSR} (hx : x ∈ pregs j) : x ∈ ps n :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h, hx⟩

theorem ps_word {n : Nat} (hn : n ≤ 4) {x : VSR} (h : x ∈ ps n) : Word x ∧ x ≠ .v .v0 := by
  obtain ⟨j, hj, hx⟩ := ps_mem h
  exact pregs_word j (by omega) x hx

/-- Code that does `g` to a pair, on each. -/
theorem pairs_run {c : Nat → List Instr} {T : List VSR} {K : (VSR → BitVec 128) → Prop}
    (hK : ∀ f g : VSR → BitVec 128, K f → (∀ x, x ∉ ps 4 ++ T → g x = f x) → K g)
    {g : BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64} (hT : ∀ j < 4, ∀ x ∈ pregs j, x ∉ T)
    (h : ∀ s j, j < 4 → K s.readX → VRun (c j) s (pregs j ++ T) fun t => ∀ e < 2, stOf t.readX j e = g (stOf s.readX j e))
    {s : State} (hs : K s.readX) : ∀ n ≤ 4,
    VRun ((List.range n).flatMap c) s (ps n ++ T) fun t => ∀ j < n, ∀ e < 2, stOf t.readX j e = g (stOf s.readX j e) := by
  intro n
  induction n with
  | zero => exact fun _ => .nil fun _ h => absurd h (by omega)
  | succ n ih =>
    intro hn
    have sub : ∀ x ∈ ps n ++ T, x ∈ ps (n + 1) ++ T := fun x hx => by
      rw [ps_succ]; simp only [List.mem_append] at hx ⊢; exact hx.elim (fun h => .inl (.inl h)) .inr
    have sub4 : ∀ x ∈ ps n ++ T, x ∈ ps 4 ++ T := fun x hx => by
      simp only [List.mem_append] at hx ⊢
      exact hx.elim (fun h => by obtain ⟨j, hj, hx⟩ := ps_mem h; exact .inl (mem_ps (by omega) hx)) .inr
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine .append ((ih (by omega)).imp sub fun t _ f p => And.intro f p) fun t _ _ ⟨f, p⟩ => ?_
    refine (h t n (by omega) (hK _ _ hs fun x hx => f x fun hm => hx (sub4 x hm))).imp (fun x hx => ?_) fun u _ f' q j hj e he => ?_
    · rw [ps_succ]; simp only [List.mem_append] at hx ⊢; exact hx.elim (fun h => .inl (.inr h)) .inr
    · by_cases hjn : j = n
      · subst hjn
        rw [q e he]
        refine congrArg g (stOf_congr (fun x hx => f x fun hm => ?_) e)
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨i, hi, hm⟩ := ps_mem hm
          exact (pregs_sep i (by omega) j (by omega)).resolve_left (by omega) x hm hx
        · exact hT j (by omega) x hx hm
      · rw [← p j (by omega) e he]
        refine stOf_congr (fun x hx => f' x fun hm => ?_) e
        rcases List.mem_append.mp hm with hm | hm
        · exact (pregs_sep j (by omega) n (by omega)).resolve_left hjn x hx hm
        · exact hT j (by omega) x hx hm

/-- A round, whose halves then change places. -/
def rnd (k : BitVec 64) (d : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 := (d.2 ^^^ Spec.Camellia.f d.1 k, d.1)

theorem ps4_consts : ∀ x ∈ consts, x ∉ ps 4 ++ rtmps := by decide
theorem ps4_kregs : ∀ x ∈ kregs, x ∉ ps 4 ++ rtmps := by decide

theorem rounds1_run {s : State} (h : Regs s.readX) {k : BitVec 64} (hk : Dup (s.readX (.f .vs8)) k) {n : Nat} (hn : n ≤ 4) :
    VRun (rounds1 n) s (ps n ++ rtmps) fun t => ∀ j < n, ∀ e < 2, stOf t.readX j e = rnd k (stOf s.readX j e) := by
  refine pairs_run (K := fun f => Regs f ∧ Dup (f (.f .vs8)) k) (fun f g ⟨a, b⟩ e => ⟨a.congr fun x hx => e x (ps4_consts x hx), by
    rw [e _ (ps4_kregs _ (by decide))]; exact b⟩) (fun j hj x hx => (pregs_word j hj x hx).1.1) (fun s j hj ⟨a, b⟩ => ?_) ⟨h, hk⟩ n hn
  refine (fV_run a (pregs_word j hj _ (by simp [pregs])).1 (pregs_word j hj _ (by simp [pregs])).1 (pair_ne j hj) b).imp
    (fun _ h => h) fun t _ _ p e he => ?_
  obtain ⟨p1, p2⟩ := p e he
  exact Prod.ext p1 p2

/-- FL and FLINV on the halves. -/
def flP (k k' : BitVec 64) (d : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (Spec.Camellia.fl d.1 k, Spec.Camellia.flinv d.2 k')

/-- `flCode`, once the subkeys are there. -/
theorem flPairs_run {s : State} (h : Regs s.readX) (h1 : Count 1 (s.readX (.v .v3))) {k k' : BitVec 64}
    (hk : Dup (s.readX (.f .vs8)) k) (hk' : Dup (s.readX (.f .vs9)) k') {n : Nat} (hn : n ≤ 4) :
    VRun ((List.range n).flatMap fun j => flLo (xr (2 * j)) (.f .vs8) ++ flHi (xr (2 * j)) (.f .vs8) ++
      (flHi (xr (2 * j + 1)) (.f .vs9) ++ flLo (xr (2 * j + 1)) (.f .vs9))) s (ps n ++ ([.v .v0] : List VSR))
      fun t => ∀ j < n, ∀ e < 2, stOf t.readX j e = flP k k' (stOf s.readX j e) := by
  have key : ∀ x ∈ [VSR.f .vs10, .v .v3, .f .vs8, .f .vs9], x ∉ ps 4 ++ [.v .v0] := by decide
  refine pairs_run (K := fun f => TabOk (f (.f .vs10)) lowW ∧ Count 1 (f (.v .v3)) ∧ Dup (f (.f .vs8)) k ∧ Dup (f (.f .vs9)) k')
    (fun f g ⟨a, b, c, d⟩ e => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e _ (key _ (by decide))] <;> with_reducible assumption)
    (fun j hj x hx => by simpa using (pregs_word j hj x hx).2) (fun s j hj ⟨m, c, a, b⟩ => ?_) ⟨h.low, h1, hk, hk'⟩ n hn
  have w0 := pregs_word j hj (xr (2 * j)) (by simp [pregs])
  have w1 := pregs_word j hj (xr (2 * j + 1)) (by simp [pregs])
  have hne := pair_ne j hj
  have nk : ∀ {x}, Word x → ∀ y ∈ [VSR.f .vs10, .v .v3, .f .vs8, .f .vs9], y ≠ x := fun {x} h y hy e => by
    subst e
    exact (show ∀ y ∈ [VSR.f .vs10, .v .v3, .f .vs8, .f .vs9], ¬ Word y by decide) y hy h
  have T0 : ∀ x ∈ [xr (2 * j), VSR.v .v0], x ∈ pregs j ++ [VSR.v .v0] := fun x hx => by simp [pregs] at hx ⊢; rcases hx with h | h <;> simp [h]
  have T1 : ∀ x ∈ [xr (2 * j + 1), VSR.v .v0], x ∈ pregs j ++ [VSR.v .v0] := fun x hx => by
    simp [pregs] at hx ⊢; rcases hx with h | h <;> simp [h]
  have out : ∀ {x} y, y ∈ [VSR.f .vs10, .v .v3, .f .vs8, .f .vs9] → Word x → y ∉ [x, VSR.v .v0] := fun {x} y hy hx hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.elim (nk hx y hy) ((show ∀ y ∈ [VSR.f .vs10, .v .v3, .f .vs8, .f .vs9], y ≠ .v .v0 by decide) y hy)
  rw [List.append_assoc]
  refine .append ((flLo_run w0.2 c m a).imp T0 fun t _ f p => And.intro f p) fun t _ _ ⟨ft, pt⟩ => ?_
  refine .append ((flHi_run (k := k) w0.2 (by rw [ft _ (out _ (by decide) w0.1)]; exact m) (by rw [ft _ (out _ (by decide) w0.1)]; exact a)).imp
    T0 fun t _ f p => And.intro f p) fun u _ _ ⟨fu, pu⟩ => ?_
  have ku : ∀ y ∈ [VSR.f .vs10, .v .v3, .f .vs8, .f .vs9], u.readX y = s.readX y := fun y hy => by
    rw [fu y (out y hy w0.1), ft y (out y hy w0.1)]
  refine .append ((flHi_run (k := k') w1.2 (by rw [ku _ (by decide)]; exact m) (by rw [ku _ (by decide)]; exact b)).imp
    T1 fun t _ f p => And.intro f p) fun v _ _ ⟨fv, pv⟩ => ?_
  have kv : ∀ y ∈ [VSR.f .vs10, .v .v3, .f .vs8, .f .vs9], v.readX y = s.readX y := fun y hy => by
    rw [fv y (out y hy w1.1), ku y hy]
  refine (flLo_run (k := k') w1.2 (by rw [kv _ (by decide)]; exact c) (by rw [kv _ (by decide)]; exact m)
    (by rw [kv _ (by decide)]; exact b)).imp T1 fun w _ fw pw e he => ?_
  have n0 : xr (2 * j) ∉ [xr (2 * j + 1), VSR.v .v0] := by simp [hne, w0.2]
  have n1 : xr (2 * j + 1) ∉ [xr (2 * j), VSR.v .v0] := by simp [Ne.symm hne, w1.2]
  refine Prod.ext ?_ ?_
  · show half (w.readX (xr (2 * j))) e = _
    rw [fw _ n0, fv _ n0, pu e he, pt e he, fl_parts]; rfl
  · show half (w.readX (xr (2 * j + 1))) e = _
    rw [pw e he, pv e he, flinv_parts, fu _ n1, ft _ n1]; rfl

/-! ## The subkeys -/

theorem rev64_bit (a : BitVec 64) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    (rev64 a).getLsbD (56 - 8 * i + j) = a.getLsbD (8 * i + j) := by
  unfold rev64
  change BitVec.getLsbD (w := 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) _ _ = _
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega_arith), Bool.true_and]; congr 1; omega_arith)

/-- `rev` of such a word is the half. -/
theorem rev_of_wordOf {w h : BitVec 64} (hw : WordOf w h) : rev64 w = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have h1 := rev64_bit w (i := (63 - t) / 8) (j := t % 8) (by omega_arith) (by omega_arith)
  rw [show 56 - 8 * ((63 - t) / 8) + t % 8 = t by omega_arith] at h1
  rw [h1, hw _ (by omega_arith) _ (by omega_arith), Camellia.getLsbD_byteOf _ (by omega_arith) (by omega_arith)]
  congr 1; omega_arith

theorem half_app (a b : BitVec 64) : half (a ++ b) 0 = a ∧ half (a ++ b) 1 = b := by
  have j : ∀ x : BitVec 64, (x.extractLsb' 32 32 ++ x.extractLsb' 0 32 : BitVec 64) = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    show (x.extractLsb' 32 32 ++ x.extractLsb' 0 32 : BitVec (32 + 32)).getLsbD i = _
    rw [BitVec.getLsbD_append]
    split
    · rename_i h; simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.zero_add]
    · rename_i h; simp only [BitVec.getLsbD_extractLsb', show i - 32 < 32 by omega, decide_true, Bool.true_and]
      exact congrArg _ (by omega)
  constructor <;> rw [half, vword_dwords _ _ (by decide), vword_dwords _ _ (by decide)] <;> exact j _

/-- `dup`, on the subkey in `r11`. -/
theorem dup_run (s : State) {x : VSR} : ∃ t, runBlock isa (dup x) s = some t ∧ Same [] [x, .v .v0, .v .v1] s t ∧ t.mem = s.mem ∧
    Dup (t.readX x) (s.gpr .r11) := by
  let v := s.gpr .r11 ++ s.undef (s.unknowns 0) (s.gpr .r11) (s.vpr .v0)
  let a : State := { s.writeV .v0 v with unknowns := fun i => s.unknowns (i + 1) }
  let b := a.writeX (.v .v1) (slV (a.readX (.v .v0)) (a.readX (.v .v0)) 2)
  let c := b.writeX (.v .v1) (slV (b.readX (.v .v1)) (b.readX (.v .v0)) 2)
  let d := c.writeX x (c.readX (.v .v1))
  have sa : Same [] [x, .v .v0, .v .v1] s a := by
    refine ⟨fun _ _ => rfl, fun y hy => ?_, rfl, rfl, rfl, rfl, rfl⟩
    have := (Same.writeX s (.v .v0) v).vec y fun h => hy (by simp at h; simp [h])
    exact (by cases y <;> rfl : _ = (s.writeX (.v .v0) v).readX y).trans this
  have a0 : a.readX (.v .v0) = v := readX_writeX_self s (.v .v0) v
  have b1 : b.readX (.v .v1) = slV v v 2 := (readX_writeX_self _ _ _).trans (by rw [a0])
  have b0 : b.readX (.v .v0) = v := (readX_writeX_of_ne _ _ (by decide)).trans a0
  have c1 : c.readX (.v .v1) = slV (slV v v 2) v 2 := (readX_writeX_self _ _ _).trans (by rw [b1, b0])
  refine ⟨d, ?_, sa.trans (((Same.writeX a _ _).imp nil_sub (by simp)).trans (((Same.writeX b _ _).imp nil_sub (by simp)).trans
    ((Same.writeX c _ _).imp nil_sub (by simp)))), ?_, ?_⟩
  · rw [dup, runBlock_cons, exec_mtvsrd, runStep_some, runBlock_cons, exec_sldoi (w := 2) (by decide), runStep_some, runBlock_cons,
      exec_sldoi (w := 2) (by decide), runStep_some, runBlock_cons, exec_mov, runStep_some, runBlock_nil]
  · exact (OnlyX.writeX c _ _).mem
  · rw [readX_writeX_self, c1]
    obtain ⟨h0, -⟩ := half_app (s.gpr .r11) (s.undef (s.unknowns 0) (s.gpr .r11) (s.vpr .v0))
    intro e he
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · refine Eq.trans ?_ h0
      simp only [half, vword_slV _ _ (show 2 < 4 by decide) (show 2 * 0 < 4 by decide), vword_slV _ _ (show 2 < 4 by decide) (show 2 * 0 + 1 < 4 by decide),
        vword_slV _ _ (show 2 < 4 by decide) (show 2 * 0 + 2 < 4 by decide), vword_slV _ _ (show 2 < 4 by decide) (show 2 * 0 + 1 + 2 < 4 by decide)]
      rfl
    · refine Eq.trans ?_ h0
      simp only [half, vword_slV _ _ (show 2 < 4 by decide) (show 2 * 1 < 4 by decide), vword_slV _ _ (show 2 < 4 by decide) (show 2 * 1 + 1 < 4 by decide)]
      rfl

/-- The subkey at `a + b` to `x`. -/
theorem loadKey_run {s : State} {a b : Reg} (ha : a ≠ .r0) (h : InRegions (s.rd ++ s.wr) (s.gpr a + s.gpr b) 8) (x : VSR)
    {is : List Instr} {g : BitVec 64} (r : Reg) (hr : r ≠ .r11)
    (hi : ∀ t : State, (∀ q, q ≠ .r11 → t.gpr q = s.gpr q) → t.syms = s.syms → runBlock isa is t = some (t.write r g)) :
    ∃ t, runBlock isa (.loadRev .d .r11 a b :: is ++ dup x) s = some t ∧ Same [.r11, r] [x, .v .v0, .v .v1] s t ∧ t.mem = s.mem ∧
      t.gpr r = g ∧ Dup (t.readX x) (wordAt s.mem (s.gpr a + s.gpr b)) := by
  let c := s.write .r11 (rev64 (s.mem.readW (s.gpr a + s.gpr b) 64))
  let d := c.write r g
  obtain ⟨t, et, st, mt, kt⟩ := dup_run d (x := x)
  have sd : Same [.r11, r] [x, .v .v0, .v .v1] s d := ((Same.write s _ _).imp (by simp) nil_sub).trans ((Same.write c _ _).imp (by simp) nil_sub)
  refine ⟨t, ?_, sd.trans (st.imp nil_sub fun _ h => h), mt, (st.gpr _ List.not_mem_nil).trans (gpr_write_self _ _ _), ?_⟩
  · refine run_append (t := d) ?_ et
    rw [runBlock_cons, exec_loadRev_d ha h, runStep_some]
    exact hi c (fun q hq => gpr_write_of_ne _ _ hq) rfl
  · rw [show d.gpr .r11 = wordAt s.mem (s.gpr a + s.gpr b) from (gpr_write_of_ne _ _ (Ne.symm hr)).trans ((gpr_write_self _ _ _).trans
      (rev_of_wordOf (wordOf_readW _ _)))] at kt
    exact kt

theorem nextKey_run {s : State} (h : InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r9) 8) (x : VSR) :
    ∃ t, runBlock isa (nextKey x) s = some t ∧ Same [.r11, .r4] [x, .v .v0, .v .v1] s t ∧ t.mem = s.mem ∧
      t.gpr .r4 = s.gpr .r4 + s.gpr .r9 ∧ Dup (t.readX x) (wordAt s.mem (s.gpr .r4 + s.gpr .r9)) :=
  loadKey_run (by decide) h x (is := [.add .r4 .r4 .r9]) .r4 (by decide) fun t ht _ => by
    rw [runBlock_cons, exec_add, runStep_some, runBlock_nil, ht _ (by decide), ht _ (by decide)]

/-- The two whitening subkeys at `p`. -/
theorem whiteKeys_run {s : State} {p : Reg} (hp : p ≠ .r0 ∧ p ≠ .r6 ∧ p ≠ .r11)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr p) 8) (h1 : InRegions (s.rd ++ s.wr) (s.gpr p + 8) 8) :
    ∃ t, runBlock isa (whiteKeys p) s = some t ∧ Same [.r6, .r11] [.f .vs8, .f .vs9, .v .v0, .v .v1] s t ∧ t.mem = s.mem ∧
      Dup (t.readX (.f .vs8)) (wordAt s.mem (s.gpr p)) ∧ Dup (t.readX (.f .vs9)) (wordAt s.mem (s.gpr p + 8)) := by
  let a := s.write .r6 (BitVec.ofNat 64 0)
  have pa : a.gpr p + a.gpr .r6 = s.gpr p := by rw [gpr_write_self, gpr_write_of_ne _ _ hp.2.1]; exact BitVec.add_zero _
  have sa := Same.write s .r6 (BitVec.ofNat 64 0)
  obtain ⟨b, eb, sb, mb, b6, kb⟩ := loadKey_run (s := a) (a := p) (b := .r6) hp.1 (by rw [pa]; exact h0) (.f .vs8) (is := []) (g := a.gpr .r6) .r6
    (by decide) fun t ht _ => by
      rw [runBlock_nil, ← ht .r6 (by decide)]
      refine congrArg some ?_
      cases t; simp only [State.write, State.mk.injEq, and_true]
      funext q; split
      · rename_i h; rw [h]
      · rfl
  let c := b.write .r6 (BitVec.ofNat 64 8)
  have pc : c.gpr p + c.gpr .r6 = s.gpr p + 8 := by
    rw [gpr_write_self, gpr_write_of_ne _ _ hp.2.1, sb.gpr _ (by simp [hp]), gpr_write_of_ne _ _ hp.2.1]; rfl
  have sc := (Same.write b .r6 (BitVec.ofNat 64 8))
  obtain ⟨d, ed, sd, md, d6, kd⟩ := loadKey_run (s := c) (a := p) (b := .r6) hp.1 (by
      rw [pc, sc.rd, sb.rd, sa.rd, sc.wr, sb.wr, sa.wr]; exact h1) (.f .vs9) (is := []) (g := c.gpr .r6) .r6
    (by decide) fun t ht _ => by
      rw [runBlock_nil, ← ht .r6 (by decide)]
      refine congrArg some ?_
      cases t; simp only [State.write, State.mk.injEq, and_true]
      funext q; split
      · rename_i h; rw [h]
      · rfl
  refine ⟨d, ?_, ((sa.imp (by decide) nil_sub).trans (sb.imp (by decide) (by decide))).trans ((sc.imp (by decide) nil_sub).trans
    (sd.imp (by decide) (by decide))), md.trans mb, ?_, ?_⟩
  · have e1 : runBlock isa ([.li .r6 0, .loadRev .d .r11 p .r6] ++ dup (.f .vs8)) s = some b := by
      rw [List.cons_append, runBlock_cons, exec_li (by decide), runStep_some]; exact eb
    rw [whiteKeys, List.append_assoc]
    refine run_append e1 ?_
    rw [List.cons_append, runBlock_cons, exec_li (by decide), runStep_some]; exact ed
  · rw [sd.vec _ (by decide), show c.readX (.f .vs8) = b.readX (.f .vs8) from readX_write _ _ _ _, ← pa]; exact kb
  · rw [← pc, show s.mem = c.mem from mb.symm]; exact kd

/-! ## The blocks -/

/-- The blocks' controls in their registers. -/
structure BCtl (f : VSR → BitVec 128) : Prop where
  a : TabOk (f (.v .v3)) ctlA
  b : TabOk (f (.v .v4)) ctlB

theorem ctl_vals : ∀ i < 4, ∀ t < 4,
    (ctlA.getD (4 * i + t) 0).toNat % 32 = 4 * (i / 2 * 4 + (1 - i % 2)) + (3 - t) ∧
    (ctlB.getD (4 * i + t) 0).toNat % 32 = 4 * (i / 2 * 4 + (3 - i % 2)) + (3 - t) := by decide

/-- A doubleword with its bytes reversed. -/
def revH (x : BitVec 128) (e : Nat) : BitVec 64 := rev32 (vword x (2 * e + 1)) ++ rev32 (vword x (2 * e))

theorem perm_ctlA {c : BitVec 128} (h : TabOk c ctlA) (a b : BitVec 128) :
    half (permV a b c) 0 = revH a 0 ∧ half (permV a b c) 1 = revH b 0 := by
  have w : ∀ i < 4, vword (permV a b c) i = rev32 (if i / 2 * 4 + (1 - i % 2) < 4 then vword a (i / 2 * 4 + (1 - i % 2))
      else vword b (i / 2 * 4 + (1 - i % 2) - 4)) := fun i hi =>
    vword_permR a b c hi (by omega) fun t ht => by rw [h _ (by omega)]; exact (ctl_vals i hi t ht).1
  constructor <;> simp only [half, revH, w _ (show 2 * 0 < 4 by decide), w _ (show 2 * 0 + 1 < 4 by decide),
    w _ (show 2 * 1 < 4 by decide), w _ (show 2 * 1 + 1 < 4 by decide)] <;> rfl

theorem perm_ctlB {c : BitVec 128} (h : TabOk c ctlB) (a b : BitVec 128) :
    half (permV a b c) 0 = revH a 1 ∧ half (permV a b c) 1 = revH b 1 := by
  have w : ∀ i < 4, vword (permV a b c) i = rev32 (if i / 2 * 4 + (3 - i % 2) < 4 then vword a (i / 2 * 4 + (3 - i % 2))
      else vword b (i / 2 * 4 + (3 - i % 2) - 4)) := fun i hi =>
    vword_permR a b c hi (by omega) fun t ht => by rw [h _ (by omega)]; exact (ctl_vals i hi t ht).2
  constructor <;> simp only [half, revH, w _ (show 2 * 0 < 4 by decide), w _ (show 2 * 0 + 1 < 4 by decide),
    w _ (show 2 * 1 < 4 by decide), w _ (show 2 * 1 + 1 < 4 by decide)] <;> rfl

theorem rev32_word (m : Mem) (p : Addr) (b : BitVec 64)
    (hb : b = rev32 (m.readW p 32) ++ rev32 (m.readW (p + 4) 32)) : b = wordAt m p := by
  refine hb.trans ?_
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have q : ∀ (x : BitVec 32) (r : Nat), r < 32 → (rev32 x).getLsbD r = x.getLsbD (8 * (3 - r / 8) + r % 8) := fun x r hr => by
    have e := congrArg (BitVec.getLsbD · (r % 8)) (rev32_byte x (k := r / 8) (by omega))
    simp only [BitVec.getLsbD_extractLsb', show r % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (r / 8) + r % 8 = r by omega] at e
    exact e
  rw [getLsbD_wordAt _ _ hi]
  show (_ ++ _ : BitVec (32 + 32)).getLsbD i = _
  rw [BitVec.getLsbD_append]
  split
  · rename_i h
    rw [q _ _ h, Mem.readW, BitVec.setWidth_eq, getLsbD_read _ _ (by omega), show p + 4 = p + BitVec.ofNat 64 4 from rfl, VG.Offset.add_add,
      show 4 + (8 * (3 - i / 8) + i % 8) / 8 = 7 - i / 8 by omega, show (8 * (3 - i / 8) + i % 8) % 8 = i % 8 by omega]
  · rename_i h
    rw [q _ _ (by omega), Mem.readW, BitVec.setWidth_eq, getLsbD_read _ _ (by omega),
      show (8 * (3 - (i - 32) / 8) + (i - 32) % 8) / 8 = 7 - i / 8 by omega,
      show (8 * (3 - (i - 32) / 8) + (i - 32) % 8) % 8 = i % 8 by omega]

theorem app_congr {m n : Nat} {a b : BitVec m} {c d : BitVec n} (h : a = b) (k : c = d) : a ++ c = b ++ d := by rw [h, k]

/-- The halves of the block a register was loaded with. -/
theorem revH_load (m : Mem) (p : Addr) : revH (swapDwords (m.read p 16)) 0 = wordAt m p ∧
    revH (swapDwords (m.read p 16)) 1 = wordAt m (p + BitVec.ofNat 64 8) := by
  constructor <;> refine rev32_word _ _ _ ?_ <;> rw [revH, vword_load _ _ (by decide), vword_load _ _ (by decide)]
  · exact congrArg (fun q => (rev32 (m.readW q 32) ++ rev32 (m.readW (p + 4) 32) : BitVec 64)) (BitVec.add_zero p)
  · exact congrArg (fun q => (rev32 (m.readW (p + BitVec.ofNat 64 8) 32) ++ rev32 (m.readW q 32) : BitVec 64))
      (VG.Offset.add_add p 8 4).symm

/-- The registers a pair's load writes. -/
def ltmps : List VSR := [.v .v0, .v .v1, .v .v2]

theorem loadPair_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {o o' j : Nat} (hj : j < 4) (ho : o < 2 ^ 15) (ho' : o' < 2 ^ 15)
    {s : State} (h : BCtl s.readX) {k k' : BitVec 64} (hk : Dup (s.readX (.f .vs8)) k) (hk' : Dup (s.readX (.f .vs9)) k')
    (hr : InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 o) 16)
    (hr' : InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 o') 16) :
    ∃ t, runBlock isa (loadPair base o o' j) s = some t ∧ Same [.r11] (pregs j ++ ltmps) s t ∧ t.mem = s.mem ∧
      ∀ e < 2, stOf t.readX j e =
        (wordAt s.mem (s.gpr base + BitVec.ofNat 64 (if e = 0 then o else o')) ^^^ k,
          wordAt s.mem (s.gpr base + BitVec.ofNat 64 (if e = 0 then o else o') + BitVec.ofNat 64 8) ^^^ k') := by
  let a := s.write .r11 (BitVec.ofNat 64 o)
  let X := swapDwords (s.mem.read (s.gpr base + BitVec.ofNat 64 o) 16)
  let Y := swapDwords (s.mem.read (s.gpr base + BitVec.ofNat 64 o') 16)
  let b := a.writeX (.v .v0) X
  let c := b.write .r11 (BitVec.ofNat 64 o')
  let d := c.writeX (.v .v1) Y
  have ab : a.gpr base + a.gpr .r11 = s.gpr base + BitVec.ofNat 64 o := by rw [gpr_write_self, gpr_write_of_ne _ _ hb.2]
  have cb : c.gpr base + c.gpr .r11 = s.gpr base + BitVec.ofNat 64 o' := by
    rw [gpr_write_self, gpr_write_of_ne _ _ hb.2]; exact congrArg (· + _) (gpr_write_of_ne _ _ hb.2)
  have ea := exec_lxvd2x .v0 base .r11 a hb.1 (by rw [ab]; exact hr)
  have ec := exec_lxvd2x .v1 base .r11 c hb.1 (by rw [cb]; exact hr')
  rw [ab, show a.mem = s.mem from rfl] at ea
  rw [cb, show c.mem = s.mem from rfl] at ec
  replace ea : exec (.lxvd2x .v0 base .r11) a = some b := ea
  replace ec : exec (.lxvd2x .v1 base .r11) c = some d := ec
  have sd : Same [.r11] (pregs j ++ ltmps) s d := ((Same.write s _ _).imp (fun _ h => h) nil_sub).trans
    (((Same.writeX a (.v .v0) X).imp nil_sub (by simp [ltmps])).trans (((Same.write b _ _).imp (fun _ h => h) nil_sub).trans
      ((Same.writeX c (.v .v1) Y).imp nil_sub (by simp [ltmps]))))
  have d0 : d.readX (.v .v0) = X := (readX_writeX_of_ne _ _ (by decide)).trans ((readX_write _ _ _ _).trans (readX_writeX_self _ _ _))
  have d1 : d.readX (.v .v1) = Y := readX_writeX_self _ _ _
  have w0 := pregs_word j hj (xr (2 * j)) (by simp [pregs])
  have w1 := pregs_word j hj (xr (2 * j + 1)) (by simp [pregs])
  have hne := pair_ne j hj
  have nl : ∀ y ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], y ∉ pregs j ++ ltmps := fun y hy hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact (show ∀ y ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], ¬ Word y by decide) y hy (pregs_word j hj y hm).1
    · exact (show ∀ y ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], y ∉ ltmps by decide) y hy hm
  have kd : ∀ y ∈ [VSR.v .v3, .v .v4, .f .vs8, .f .vs9], d.readX y = s.readX y := fun y hy => sd.vec y (nl y hy)
  have v4 : VSR.v .v4 ≠ xr (2 * j) := fun e => nl (.v .v4) (by decide) (e ▸ by simp [pregs])
  have f9 : VSR.f .vs9 ≠ xr (2 * j) := fun e => nl (.f .vs9) (by decide) (e ▸ by simp [pregs])
  have v0 : VSR.v .v0 ≠ xr (2 * j) := fun e => w0.2 e.symm
  have v1 : VSR.v .v1 ≠ xr (2 * j) := fun e => w0.1.1 (e ▸ by decide)
  have R : VRun [vperm .v2 .v0 .v1 .v3, vxor (xr (2 * j)) (.v .v2) (.f .vs8), vperm .v2 .v0 .v1 .v4,
      vxor (xr (2 * j + 1)) (.v .v2) (.f .vs9)] d (pregs j ++ ltmps) fun t =>
      t.readX (xr (2 * j)) = permV X Y (s.readX (.v .v3)) ^^^ s.readX (.f .vs8) ∧
      t.readX (xr (2 * j + 1)) = permV X Y (s.readX (.v .v4)) ^^^ s.readX (.f .vs9) := by
    refine .one exec_perm (by simp [ltmps]) (.one exec_xor (by simp [pregs]) (.one exec_perm (by simp [ltmps]) (.one exec_xor (by simp [pregs])
      (.nil ?_))))
    have n2 : xr (2 * j) ≠ .v .v2 := fun e => w0.1.1 (e ▸ by decide)
    simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, hne, n2, v4, f9, v0, v1, d0, d1,
      kd (.v .v3) (by decide), kd (.v .v4) (by decide), kd (.f .vs8) (by decide), kd (.f .vs9) (by decide), and_self]
  obtain ⟨t, et, st, mt, t0, t1⟩ := R.same
  refine ⟨t, ?_, sd.trans (st.imp nil_sub fun _ h => h), mt.trans rfl, fun e he => ?_⟩
  · rw [loadPair, runBlock_cons, exec_li ho, runStep_some, runBlock_cons, ea, runStep_some, runBlock_cons, exec_li ho', runStep_some,
      runBlock_cons, ec, runStep_some]
    exact et
  · obtain ⟨a0, a1⟩ := perm_ctlA h.a X Y
    obtain ⟨b0, b1⟩ := perm_ctlB h.b X Y
    obtain ⟨x0, x1⟩ := revH_load s.mem (s.gpr base + BitVec.ofNat 64 o)
    obtain ⟨y0, y1⟩ := revH_load s.mem (s.gpr base + BitVec.ofNat 64 o')
    rw [stOf, t0, t1, half_xor, half_xor, hk e he, hk' e he]
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · rw [a0, b0, x0, x1, ite_eq_left rfl]
    · rw [a1, b1, y0, y1, ite_eq_right (by decide)]

/-- A block from its halves. -/
theorem blockAt_words (m : Mem) (p : Addr) : blockAt m p = encodeBlock (wordAt m p ++ wordAt m (p + BitVec.ofNat 64 8)) := by
  apply Vector.ext; intro i hi
  rw [encodeBlock_getElem _ _ hi]
  simp only [blockAt, Vector.getElem_ofFn]
  split
  · rename_i h; exact (byteOf_wordAt m p h).symm
  · rename_i h; rw [byteOf_wordAt m _ (by omega), VG.Offset.add_add, show 8 + (i - 8) = i by omega]

theorem ext_byteOf {x y : BitVec 64} (h : ∀ i < 8, byteOf x i = byteOf y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (BitVec.getLsbD · (i % 8)) (h (7 - i / 8) (by omega))
  simp only [getLsbD_byteOf _ (show 7 - i / 8 < 8 by omega) (show i % 8 < 8 by omega), show 56 - 8 * (7 - i / 8) + i % 8 = i by omega] at e
  exact e

theorem decode_words (m : Mem) (p : Addr) : (decodeBlock (blockAt m p) >>> 64).setWidth 64 = wordAt m p ∧
    (decodeBlock (blockAt m p)).setWidth 64 = wordAt m (p + BitVec.ofNat 64 8) := by
  constructor <;> refine ext_byteOf fun i hi => ?_
  · rw [byteOf_hi _ hi, byteOf_wordAt _ _ hi]; simp only [blockAt, Vector.getElem_ofFn]
  · rw [byteOf_lo _ hi, byteOf_wordAt _ _ hi, VG.Offset.add_add]; simp only [blockAt, Vector.getElem_ofFn]

/-- The controls by the block of the pair. -/
def cOf (e : Nat) : VReg := if e = 0 then .v3 else .v4

theorem storeOne_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {o e : Nat} (he : e < 2) (ho : o < 2 ^ 15) {s : State}
    (h : BCtl s.readX) (hw : InRegions s.wr (s.gpr base + BitVec.ofNat 64 o) 16) :
    ∃ t, runBlock isa (storeOne base o (cOf e)) s = some t ∧ Same [.r11] ltmps s t ∧ t.readX (.v .v0) = s.readX (.v .v0) ∧
      t.readX (.v .v1) = s.readX (.v .v1) ∧ Frame [⟨s.gpr base + BitVec.ofNat 64 o, 16⟩] s.mem t.mem ∧
      blockAt t.mem (s.gpr base + BitVec.ofNat 64 o) = encodeBlock (half (s.readX (.v .v0)) e ++ half (s.readX (.v .v1)) e) := by
  let x := permV (s.readX (.v .v0)) (s.readX (.v .v1)) (s.readX (.v (cOf e)))
  have hx : revH x 0 = half (s.readX (.v .v0)) e ∧ revH x 1 = half (s.readX (.v .v1)) e := by
    have rr : ∀ w : BitVec 32, rev32 (rev32 w) = w := fun w => ext_bytes32 fun k hk => by
      rw [rev32_byte _ hk, rev32_byte _ (by omega), show 3 - (3 - k) = k by omega]
    have inv : ∀ (u v : BitVec 128) (i i' : Nat), half u i = revH v i' → revH u i = half v i' := fun u v i i' q => by
      have q1 := congrArg (fun z : BitVec 64 => (z >>> 32).setWidth 32) q
      have q0 := congrArg (fun z : BitVec 64 => z.setWidth 32) q
      simp only [half, revH, app_hi, app_lo] at q1 q0
      rw [revH, q0, q1, rr, rr]; rfl
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · obtain ⟨p, q⟩ := perm_ctlA h.a (s.readX (.v .v0)) (s.readX (.v .v1))
      exact ⟨inv _ _ _ _ p, inv _ _ _ _ q⟩
    · obtain ⟨p, q⟩ := perm_ctlB h.b (s.readX (.v .v0)) (s.readX (.v .v1))
      exact ⟨inv _ _ _ _ p, inv _ _ _ _ q⟩
  let a := s.writeX (.v .v2) x
  let b := a.write .r11 (BitVec.ofNat 64 o)
  have hbase : b.gpr base + b.gpr .r11 = s.gpr base + BitVec.ofNat 64 o := by
    rw [gpr_write_self, gpr_write_of_ne _ _ hb.2]; rfl
  have ec := exec_stxvd2x .v2 base .r11 b hb.1 (by rw [hbase]; exact hw)
  rw [hbase, show b.vpr .v2 = x from readX_writeX_self s (.v .v2) x] at ec
  have sb := ((Same.writeX s (.v .v2) x).imp (gs' := [.r11]) (ch' := ltmps) nil_sub (by decide)).trans
      ((Same.write a .r11 (BitVec.ofNat 64 o)).imp (fun _ h => h) nil_sub)
  have kv : ∀ y, y ≠ .v .v2 → b.readX y = s.readX y := fun y hy => (readX_write _ _ _ _).trans (readX_writeX_of_ne _ _ hy)
  let c : State := { b with mem := s.mem.write (s.gpr base + BitVec.ofNat 64 o) 16 (swapDwords x) }
  have kc : ∀ y, y ≠ .v .v2 → c.readX y = s.readX y := fun y hy => (by cases y <;> rfl : c.readX y = b.readX y).trans (kv y hy)
  refine ⟨c, by rw [storeOne, runBlock_cons, exec_perm, runStep_some, runBlock_cons, exec_li ho, runStep_some, runBlock_cons, ec,
    runStep_some, runBlock_nil]; rfl, sb.mem _, kc _ (by decide), kc _ (by decide), ?_, ?_⟩
  · intro y hy
    exact ite_eq_right (fun h => hy _ List.mem_cons_self h)
  · rw [blockAt_words]
    have w := fun k (hk : k < 4) => readW_store s.mem (s.gpr base + BitVec.ofNat 64 o) x hk
    refine congrArg encodeBlock ?_
    refine app_congr ((rev32_word _ _ _ ?_).symm.trans hx.1) ((rev32_word _ _ _ ?_).symm.trans hx.2)
    · have w0 := w 0 (by decide)
      rw [show s.gpr base + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * 0) = s.gpr base + BitVec.ofNat 64 o from BitVec.add_zero _] at w0
      exact app_congr (congrArg rev32 w0.symm) (congrArg rev32 (w 1 (by decide)).symm)
    · have w3 := w 3 (by decide)
      rw [show s.gpr base + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * 3) = s.gpr base + BitVec.ofNat 64 o + BitVec.ofNat 64 8 + 4 from
        (VG.Offset.add_add _ 8 4).symm] at w3
      exact app_congr (congrArg rev32 (w 2 (by decide)).symm) (congrArg rev32 w3.symm)

end VG.Proof.Camellia.PPC64LE
