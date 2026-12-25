module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBatch
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Divstep.Tc
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Pow
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvBatch
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvMain

-- separate module: the last update and finish, a long block proof kept apart from the setup's so each rebuilds alone

/-!
# The IFMA inversion on x86-64: the end

The last update, the sign of `f` (`-1` against `1`, or `±m` for `x = 0`),
`a`'s words, the seeded `finish`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Divstep

/-- The last update on the numbers: the pending matrix's `-M (f, g)` and a run one update on. -/
theorem updLast_ok {S : Shape} {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob S base size D m mi x) (B : PInv S base size D m mi x c j n N d f g a b s) :
    WP isa (.block (update S D)) s fun u => ∃ a' b' : Int,
      XRep S u (w4 (-(pend N d f g).f) (-(pend N d f g).g) a' b') ∧
      RunOk m x c (j + 1) (n + N) (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' ∧
      GV.gp u = GV.gp s ∧ u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr := by
  have lay := G.lay
  have hL3 : 3 ≤ S.L ∧ S.L ≤ 11 := G.sh
  simp only [oCnt] at lay
  refine WP.mono (update_ok S G.sh s D (fun i hi => in32 B.scr (by simp only [oMT]; omega))
    (in32 B.scr (by simp only [oMI]; omega)) (in32 B.scr (by simp only [oU6, oST]; omega))) fun u hu => ?_
  have hm2 : (m : Int) % 2 = 1 := by have := G.m2; omega
  have hm0 : (0 : Int) < m := by have := G.m1; omega
  have hf := B.run.f_odd hm2
  obtain ⟨⟨f0, f1⟩, ⟨g0, g1⟩⟩ := B.run.fg_le hm2 hm0 G.x0 (by have := G.xm; omega)
  obtain ⟨e0, e1⟩ := rows_dvd (d := d) (g := g) hf B.hN
  obtain ⟨xu, n0, n1, ⟨ka, ka0, ka1, hka⟩, ⟨kb, kb0, kb1, hkb⟩⟩ :=
    update_num (w := w4 f g a b) (m := m) (mi := mi) (D := D) (F := m) G.sh B.xr B.bo B.tb (matOk_of d f g B.hN)
      G.hmi G.hmi64 G.mL le_rfl ⟨f0, f1⟩ ⟨g0, g1⟩ ⟨B.run.a0, B.run.a1⟩ ⟨B.run.b0, B.run.b1⟩
      (by simp only [w4]; rw [e0]; omega) (by simp only [w4]; rw [e1]; omega) hu
  simp only [w4] at n0 n1 hka hkb
  obtain ⟨ef, eg⟩ := fg_next hf B.hN n0 n1
  have R := upd_run hm2 hm0 B.run B.hN n0 n1 ⟨ka, ka0, ka1, hka⟩ ⟨kb, kb0, kb1, hkb⟩
  rw [ef, eg] at R
  refine ⟨wOf S u 2, wOf S u 3, xu.congr (fun j _ => rfl) fun k hk => ?_, R, hu.gp, hu.mem, hu.rd, hu.wr⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact ef
  · exact eg
  · rfl
  · rfl

theorem zmask (y : BitVec 64) :
    ((0 : BitVec 64) - y ||| y).sshiftRight 63 ^^^ (-1 : BitVec 32).signExtend 64 = if y = 0 then -1 else 0 := by
  have e : (0 : BitVec 64) - y = -y := BitVec.zero_sub y
  rw [e, xor_m1, sar63]
  by_cases h : y = 0
  · subst h; decide
  · have hm : (-y ||| y).msb = true := by
      rw [BitVec.msb_or]
      by_cases hy : y.msb = true
      · simp [hy]
      · have hne : y ≠ BitVec.intMin 64 := fun e => hy (by rw [e]; decide)
        simp only [Bool.not_eq_true] at hy
        simp [show y ≠ 0#64 from h, hne, hy]
    have : (-y ||| y).toInt < 0 := by
      have e := BitVec.msb_eq_toInt (x := -y ||| y)
      rw [hm] at e; simpa using e.symm
    simp only [this, ↓reduceIte, h]
    decide

theorem top_zero {T : BitVec 64} (hT : T.toNat < 2 ^ 52) :
    T - (2 ^ 51 : BitVec 64) + (1 : BitVec 64) = 0 ↔ T.toNat = 2 ^ 51 - 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_sub, show (2 ^ 51 : BitVec 64).toNat = 2 ^ 51 from rfl,
      show (1 : BitVec 64).toNat = 1 from rfl, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, show (2 ^ 51 : BitVec 64).toNat = 2 ^ 51 from rfl,
      show (1 : BitVec 64).toNat = 1 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]
    omega

/-- The sign mask: `-1` if `f`'s top limb is `2^51 - 1` (`-2^(52 (L - 1)) ≤ f < 0`), else `0`. -/
theorem fmask_ok (S : Shape) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D : Nat}
    (hD : oBS S D + 8 ≤ size) (hbs : word s.mem base (oBS S D) = 2 ^ 51)
    (ht : (qword256 (s.vy (X (S.L - 1))) 0).toNat < 2 ^ 52) :
    WP isa (.block [.evStore (sc (oCW S D)) (X (S.L - 1)), .mov .r10 (.mem (sc (oCW S D))),
      .alu .sub .r10 (.mem (sc (oBS S D))),
      .alu .add .r10 (.imm 1), .mov .rax (.reg .r10), .neg .rax, .alu .or .rax (.reg .r10), .shift .sar .rax 63,
      .alu .xor .rax (.imm (-1)), .mov .r10 (.reg .rax)]) s fun t =>
      t.gpr .r10 = (if (qword256 (s.vy (X (S.L - 1))) 0).toNat = 2 ^ 51 - 1 then -1 else 0) ∧
      Outside base (oCW S D) 32 s.mem t.mem ∧ (∀ r, r ∉ [Reg.rax, .r10] → t.gpr r = s.gpr r) ∧
      (∀ r, t.vy r = s.vy r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  simp only [oBS] at hD
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (evst_ok hs (X (S.L - 1)) (d := oCW S D) (by simp only [oCW]; omega)) fun s₁ e1 => ?_
  have hs₁ : Scr s₁ base size := by subst e1; exact ⟨hs.rdi, hs.wr, nw⟩
  have w0 : word s₁.mem base (oCW S D) = qword256 (s.vy (X (S.L - 1))) 0 := by
    rw [e1]; have := word_w256_in s.mem base (oCW S D) (s.vy (X (S.L - 1))) (k := 0) (by decide)
    rw [Nat.mul_zero, Nat.add_zero] at this; exact this
  have wb : word s₁.mem base (oBS S D) = 2 ^ 51 := by
    rw [e1]; simp only []
    rw [word_w256_out _ _ _ (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)
      (by simp only [oCW]; omega)]; exact hbs
  have hk : WP isa (.block [.mov .r10 (.mem (sc (oCW S D))), .alu .sub .r10 (.mem (sc (oBS S D))),
      .alu .add .r10 (.imm 1), .mov .rax (.reg .r10), .neg .rax, .alu .or .rax (.reg .r10), .shift .sar .rax 63,
      .alu .xor .rax (.imm (-1)), .mov .r10 (.reg .rax)]) s₁ fun t =>
      t.gpr .r10 = (if word s₁.mem base (oCW S D) - word s₁.mem base (oBS S D) + 1 = 0 then -1 else 0) ∧
      Keeps [.rax, .r10] s₁ t := by
    irun [load_sc hs₁ (d := oCW S D) (by simp only [oCW]; omega), load_sc hs₁ (d := oBS S D) (by simp only [oBS]; omega),
      ea_setReg_sc _ _ _ (by decide : Reg.r10 ≠ .rdi), ea_arithFlags_sc, load64_setReg, load64_arithFlags, execNeg]
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
    · exact zmask _
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ite_false]
  refine WP.mono (vk_keep _ rfl hk) fun t ⟨⟨r10, k⟩, v⟩ => ?_
  refine ⟨?_, ?_, fun r hr => ?_, fun r => ?_, ?_, ?_⟩
  · rw [r10, w0, wb]
    by_cases h : (qword256 (s.vy (X (S.L - 1))) 0).toNat = 2 ^ 51 - 1
    · simp only [(top_zero ht).mpr h, h, ↓reduceIte]
    · simp only [show ¬ (_ - (2 ^ 51 : BitVec 64) + 1 = 0) from fun e => h ((top_zero ht).mp e), h, ↓reduceIte]
  · rw [k.2.1, e1]; exact writeW256_outside' _ _ _ (by simp only [oCW]; omega)
  · rw [k.1 r hr, e1]
  · rw [v, e1]; rfl
  · rw [k.2.2.1, e1]
  · rw [k.2.2.2, e1]

/-- `n` words, the low one first, as a number. -/
def wsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f 0 + 2 ^ 64 * wsum (fun i => f (i + 1)) n

theorem wsum_congr : ∀ {n : Nat} {f g : Nat → Nat}, (∀ i < n, f i = g i) → wsum f n = wsum g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [wsum, h 0 (by omega), wsum_congr (n := n) (f := fun i => f (i + 1)) (g := fun i => g (i + 1))
      fun i hi => h (i + 1) (by omega)]

theorem wordsVal_wsum (m : Mem) (base : Addr) : ∀ (n d : Nat),
    wordsVal m base d n = wsum (fun i => (word m base (d + 8 * i)).toNat) n
  | 0, _ => rfl
  | n + 1, d => by
    have e : wsum (fun i => (word m base (d + 8 + 8 * i)).toNat) n =
        wsum (fun i => (word m base (d + 8 * (i + 1))).toNat) n :=
      wsum_congr fun i _ => by rw [show d + 8 + 8 * i = d + 8 * (i + 1) by omega]
    show (word m base d).toNat + 2 ^ 64 * wordsVal m base (d + 8) n =
      (word m base (d + 8 * 0)).toNat + 2 ^ 64 * wsum (fun i => (word m base (d + 8 * (i + 1))).toNat) n
    rw [wordsVal_wsum m base n (d + 8), e, Nat.mul_zero, Nat.add_zero]

theorem wsum_lt : ∀ {n : Nat} {f : Nat → Nat}, (∀ i < n, f i < 2 ^ 64) → wsum f n < 2 ^ (64 * n)
  | 0, _, _ => by simp only [wsum, Nat.mul_zero, Nat.pow_zero]; omega
  | n + 1, f, h => by
    have := wsum_lt (n := n) (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    have h0 := h 0 (by omega)
    rw [wsum, show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add]
    have : 2 ^ 64 * wsum (fun i => f (i + 1)) n + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
    omega

/-- The top two words apart. -/
theorem wsum_two : ∀ (n : Nat) (f : Nat → Nat),
    wsum f (n + 2) = wsum f n + 2 ^ (64 * n) * (f n + 2 ^ 64 * f (n + 1))
  | 0, f => by simp only [wsum]; omega
  | n + 1, f => by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, wsum, wsum_two n, wsum, show 64 * (n + 1) = 64 + 64 * n by omega,
      Nat.pow_add, show n + 1 + 1 = n + 2 by omega]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- `a`'s words from its limbs `L j` (the top one biased by `2^51`), as `aWord` computes them. -/
def aW (S : Shape) (L : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  let k := 64 * i / 52
  let a := 64 * i - 52 * k
  let b := 52 * (k + 1) - 64 * i
  if i = 0 then L 0 ||| L 1 <<< 52
  else if i = 4 then (L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56
  else if i = S.W then (L (S.L - 1) - 2 ^ 51).sshiftRight (64 * i - 52 * (S.L - 1))
  else if k + 1 = S.L - 1 then L k >>> a ||| (L (S.L - 1) - 2 ^ 51) <<< b
  else L k >>> a ||| L (k + 1) <<< b

/-- An `aWord` without its store. -/
def aB (S : Shape) (P : InvCfg) (i : Nat) : List Instr :=
  let L (j : Nat) : Src := .mem (sc (oXE S P.tbl + 32 * j + 16))
  let k := 64 * i / 52
  let a := 64 * i - 52 * k
  let b := 52 * (k + 1) - 64 * i
  if i = 0 then [.mov .r8 (L 0), .mov .rax (L 1), .shift .shl .rax 52, .alu .or .r8 (.reg .rax)]
  else if i = 4 then
    [.mov .r8 (L 4), .shift .shr .r8 48, .mov .rax (L 5), .shift .shl .rax 4, .alu .or .r8 (.reg .rax),
      .mov .rax (L 6), .shift .shl .rax 56, .alu .or .r8 (.reg .rax)]
  else if i = S.W then [.mov .r8 (.reg .rcx), .shift .sar .r8 (64 * i - 52 * (S.L - 1))]
  else if k + 1 = S.L - 1 then
    [.mov .rcx (L (S.L - 1)), .alu .sub .rcx (.reg .r9), .mov .r8 (L k), .shift .shr .r8 a, .mov .rax (.reg .rcx),
      .shift .shl .rax b, .alu .or .r8 (.reg .rax)]
  else [.mov .r8 (L k), .shift .shr .r8 a, .mov .rax (L (k + 1)), .shift .shl .rax b, .alu .or .r8 (.reg .rax)]

theorem aWord_eq (S : Shape) (P : InvCfg) (i : Nat) :
    aWord S P i = aB S P i ++ ([.store (sc (P.sA + 8 * i)) .r8] : List Instr) := by
  unfold aWord aB
  dsimp only
  split_ifs <;> rfl

/-- What the end needs of a shape beyond `SOk`, checked for each shape (`EOk.p384`, `EOk.p521`): `a`'s words
from limbs, and their value. -/
structure EOk (S : Shape) : Prop where
  s : SOk S
  l7 : 7 ≤ S.L
  w6 : 6 ≤ S.W
  tb : 32 * S.L + 192 ≤ 64 * S.W + 64
  two : ∀ i < S.W, i ≠ 0 → i ≠ 4 → 1 ≤ 64 * i - 52 * (64 * i / 52) ∧ 64 * i - 52 * (64 * i / 52) ≤ 63 ∧
    1 ≤ 52 * (64 * i / 52 + 1) - 64 * i ∧ 52 * (64 * i / 52 + 1) - 64 * i ≤ 63 ∧ 64 * i / 52 + 1 < S.L
  topw : 64 * (S.W - 1) / 52 + 1 = S.L - 1
  topu : ∀ i < S.W, 64 * i / 52 + 1 = S.L - 1 → i = S.W - 1
  xe : 24 * (S.W + 1) + 32 * S.L ≤ 64 * S.W + 64
  sh : 1 ≤ 64 * S.W - 52 * (S.L - 1) ∧ 64 * S.W - 52 * (S.L - 1) ≤ 63
  cl : ∀ r ∈ [Reg.rax, .rcx, .r8, .r9, .r10], r ∈ powClob S.W
  val : ∀ L : Nat → BitVec 64, (∀ j < S.L, (L j).toNat < 2 ^ 52) → ∃ c : Int,
    ((wsum (fun i => (aW S L i).toNat) (S.W + 1) : Nat) : Int) =
      V S.L (fun j => ((L j).toNat : Int)) - 2 ^ 51 * (2 ^ 52) ^ (S.L - 1) + 2 ^ (64 * (S.W + 1)) * c

/-- The registers an `aWord` keeps. -/
theorem keeps_close {s t : State} {l : List Reg} (h : ∀ r, r ∉ l → t.gpr r = s.gpr r) (hm : t.mem = s.mem)
    (hr : t.rd = s.rd) (hw : t.wr = s.wr) : Keeps l s t := ⟨h, hm, hr, hw⟩

section
variable (S : Shape) (P : InvCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
  (hX : oXE S P.tbl + 32 * S.L ≤ size)
include hs hX

/-- Limb `j` of `a`. -/
abbrev aL (S : Shape) (s : State) (base : Addr) (P : InvCfg) (j : Nat) : BitVec 64 :=
  word s.mem base (oXE S P.tbl + 32 * j + 16)

theorem aBz_ok (k k' b : Nat) (hk : k < S.L) (hk' : k' < S.L) (c2 : 1 ≤ b ∧ b ≤ 63) :
    WP isa (.block [.mov .r8 (.mem (sc (oXE S P.tbl + 32 * k + 16))), .mov .rax (.mem (sc (oXE S P.tbl + 32 * k' + 16))),
      .shift .shl .rax b, .alu .or .r8 (.reg .rax)]) s fun t =>
      t.gpr .r8 = (aL S s base P k ||| aL S s base P k' <<< b) ∧ Keeps [.rax, .r8] s t := by
  irun [load_sc hs (d := oXE S P.tbl + 32 * k + 16) (by omega), load_sc hs (d := oXE S P.tbl + 32 * k' + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), load64_setReg, c2, ↓reduceIte]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem aBk_ok (k k' a b : Nat) (hk : k < S.L) (hk' : k' < S.L) (c1 : 1 ≤ a ∧ a ≤ 63) (c2 : 1 ≤ b ∧ b ≤ 63) :
    WP isa (.block [.mov .r8 (.mem (sc (oXE S P.tbl + 32 * k + 16))), .shift .shr .r8 a,
      .mov .rax (.mem (sc (oXE S P.tbl + 32 * k' + 16))), .shift .shl .rax b,
      .alu .or .r8 (.reg .rax)]) s fun t =>
      t.gpr .r8 = (aL S s base P k >>> a ||| aL S s base P k' <<< b) ∧ Keeps [.rax, .r8] s t := by
  irun [load_sc hs (d := oXE S P.tbl + 32 * k + 16) (by omega), load_sc hs (d := oXE S P.tbl + 32 * k' + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), ea_setFlags_sc, load64_setReg, load64_setFlags, c1, c2, ↓reduceIte]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem aB4_ok (hL : 7 ≤ S.L) :
    WP isa (.block [.mov .r8 (.mem (sc (oXE S P.tbl + 32 * 4 + 16))), .shift .shr .r8 48,
      .mov .rax (.mem (sc (oXE S P.tbl + 32 * 5 + 16))), .shift .shl .rax 4, .alu .or .r8 (.reg .rax),
      .mov .rax (.mem (sc (oXE S P.tbl + 32 * 6 + 16))), .shift .shl .rax 56, .alu .or .r8 (.reg .rax)]) s fun t =>
      t.gpr .r8 = ((aL S s base P 4 >>> 48 ||| aL S s base P 5 <<< 4) ||| aL S s base P 6 <<< 56) ∧
      Keeps [.rax, .r8] s t := by
  irun [load_sc hs (d := oXE S P.tbl + 32 * 4 + 16) (by omega), load_sc hs (d := oXE S P.tbl + 32 * 5 + 16) (by omega),
    load_sc hs (d := oXE S P.tbl + 32 * 6 + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), ea_setReg_sc _ _ _ (by decide : Reg.rax ≠ .rdi), ea_setFlags_sc,
    ea_arithFlags_sc, load64_setReg, load64_setFlags, load64_arithFlags]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem aBt_ok (k t a b : Nat) (hk : k < S.L) (ht : t < S.L) (c1 : 1 ≤ a ∧ a ≤ 63) (c2 : 1 ≤ b ∧ b ≤ 63)
    (h9 : s.gpr .r9 = 2 ^ 51) :
    WP isa (.block [.mov .rcx (.mem (sc (oXE S P.tbl + 32 * t + 16))), .alu .sub .rcx (.reg .r9),
      .mov .r8 (.mem (sc (oXE S P.tbl + 32 * k + 16))), .shift .shr .r8 a, .mov .rax (.reg .rcx),
      .shift .shl .rax b, .alu .or .r8 (.reg .rax)]) s fun u =>
      u.gpr .r8 = (aL S s base P k >>> a ||| (aL S s base P t - 2 ^ 51) <<< b) ∧
      u.gpr .rcx = aL S s base P t - 2 ^ 51 ∧ Keeps [.rax, .rcx, .r8] s u := by
  irun [load_sc hs (d := oXE S P.tbl + 32 * t + 16) (by omega), load_sc hs (d := oXE S P.tbl + 32 * k + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.rcx ≠ .rdi), ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), ea_arithFlags_sc,
    ea_setFlags_sc, load64_setReg, load64_arithFlags, load64_setFlags, h9, c1, c2, ↓reduceIte]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2, ite_false]

omit hs hX in
theorem aBw_ok (t e : Nat) (he : 1 ≤ e ∧ e ≤ 63) (hc : s.gpr .rcx = aL S s base P t - 2 ^ 51) :
    WP isa (.block [.mov .r8 (.reg .rcx), .shift .sar .r8 e]) s fun u =>
      u.gpr .r8 = (aL S s base P t - 2 ^ 51).sshiftRight e ∧ Keeps [.r8] s u := by
  irun [hc, he, ↓reduceIte]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]

end

theorem keeps_wide {s t : State} (h : Keeps [.rax, .r8] s t) : Keeps [.rax, .rcx, .r8] s t :=
  ⟨fun r hr => h.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, hr.2.2⟩),
    h.2⟩

theorem aBi_ok (S : Shape) (E : EOk S) (P : InvCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hX : oXE S P.tbl + 32 * S.L ≤ size) {i : Nat} (hi : i ≤ S.W) (h9 : s.gpr .r9 = 2 ^ 51)
    (hc : i = S.W → s.gpr .rcx = aL S s base P (S.L - 1) - 2 ^ 51) :
    WP isa (.block (aB S P i)) s fun t => t.gpr .r8 = aW S (aL S s base P) i ∧
      t.gpr .rcx = (if i = S.W - 1 then aL S s base P (S.L - 1) - 2 ^ 51 else s.gpr .rcx) ∧
      Keeps [.rax, .rcx, .r8] s t := by
  have l7 := E.l7; have w6 := E.w6; have tw := E.topw; have sh := E.sh
  by_cases h0 : i = 0
  · subst h0
    simp only [show (0 : Nat) ≠ S.W - 1 by omega, ↓reduceIte]
    exact WP.mono (aBz_ok S P hs hX 0 1 52 (by omega) (by omega) (by decide)) fun t ⟨a, k⟩ =>
      ⟨a, k.1 _ (by decide), keeps_wide k⟩
  by_cases h4 : i = 4
  · subst h4
    simp only [show (4 : Nat) ≠ S.W - 1 by omega, ↓reduceIte]
    exact WP.mono (aB4_ok S P hs hX l7) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), keeps_wide k⟩
  by_cases hW : i = S.W
  · subst hW
    have eB : aB S P S.W = [.mov .r8 (.reg .rcx), .shift .sar .r8 (64 * S.W - 52 * (S.L - 1))] := by
      simp only [aB, h0, h4, ↓reduceIte]
    have eW : aW S (aL S s base P) S.W = (aL S s base P (S.L - 1) - 2 ^ 51).sshiftRight (64 * S.W - 52 * (S.L - 1)) := by
      simp only [aW, h0, h4, ↓reduceIte]
    rw [eB, eW]
    simp only [show S.W ≠ S.W - 1 by omega, ↓reduceIte]
    refine WP.mono (aBw_ok S P (S.L - 1) _ sh (hc rfl)) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), fun r hr => k.1 r ?_, k.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
    exact hr.2.2
  obtain ⟨a1, a2, b1, b2, kL⟩ := E.two i (by omega) h0 h4
  by_cases ht : 64 * i / 52 + 1 = S.L - 1
  · have hi1 : i = S.W - 1 := E.topu i (by omega) ht
    have eB : aB S P i = [.mov .rcx (.mem (sc (oXE S P.tbl + 32 * (S.L - 1) + 16))), .alu .sub .rcx (.reg .r9),
        .mov .r8 (.mem (sc (oXE S P.tbl + 32 * (64 * i / 52) + 16))), .shift .shr .r8 (64 * i - 52 * (64 * i / 52)),
        .mov .rax (.reg .rcx), .shift .shl .rax (52 * (64 * i / 52 + 1) - 64 * i), .alu .or .r8 (.reg .rax)] := by
      simp only [aB, h0, h4, hW, ht, ↓reduceIte]
    have eW : aW S (aL S s base P) i = (aL S s base P (64 * i / 52) >>> (64 * i - 52 * (64 * i / 52)) |||
        (aL S s base P (S.L - 1) - 2 ^ 51) <<< (52 * (64 * i / 52 + 1) - 64 * i)) := by
      simp only [aW, h0, h4, hW, ht, ↓reduceIte]
    rw [eB, eW]
    have hif : (if i = S.W - 1 then aL S s base P (S.L - 1) - 2 ^ 51 else s.gpr .rcx) =
        aL S s base P (S.L - 1) - 2 ^ 51 := by simp only [hi1, ↓reduceIte]
    rw [hif]
    exact aBt_ok S P hs hX _ _ _ _ (by omega) (by omega) ⟨a1, a2⟩ ⟨b1, b2⟩ h9
  · have eB : aB S P i = [.mov .r8 (.mem (sc (oXE S P.tbl + 32 * (64 * i / 52) + 16))),
        .shift .shr .r8 (64 * i - 52 * (64 * i / 52)),
        .mov .rax (.mem (sc (oXE S P.tbl + 32 * (64 * i / 52 + 1) + 16))),
        .shift .shl .rax (52 * (64 * i / 52 + 1) - 64 * i), .alu .or .r8 (.reg .rax)] := by
      simp only [aB, h0, h4, hW, ht, ↓reduceIte]
    have eW : aW S (aL S s base P) i = (aL S s base P (64 * i / 52) >>> (64 * i - 52 * (64 * i / 52)) |||
        aL S s base P (64 * i / 52 + 1) <<< (52 * (64 * i / 52 + 1) - 64 * i)) := by
      simp only [aW, h0, h4, hW, ht, ↓reduceIte]
    rw [eB, eW]
    have hne : i ≠ S.W - 1 := fun h => ht (by rw [h]; exact tw)
    simp only [hne, ↓reduceIte]
    exact WP.mono (aBk_ok S P hs hX _ _ _ _ (by omega) kL ⟨a1, a2⟩ ⟨b1, b2⟩) fun t ⟨a, k⟩ =>
      ⟨a, k.1 _ (by decide), keeps_wide k⟩

theorem aW_congr (S : Shape) (E : EOk S) {L L' : Nat → BitVec 64} (h : ∀ j < S.L, L j = L' j) {i : Nat}
    (hi : i ≤ S.W) : aW S L i = aW S L' i := by
  have l7 := E.l7; have w6 := E.w6
  unfold aW
  dsimp only
  split_ifs with h0 h4 hW ht
  · rw [h 0 (by omega), h 1 (by omega)]
  · rw [h 4 (by omega), h 5 (by omega), h 6 (by omega)]
  · rw [h (S.L - 1) (by omega)]
  · have := (E.two i (by omega) h0 h4).2.2.2.2
    rw [h (64 * i / 52) (by omega), h (S.L - 1) (by omega)]
  · have := (E.two i (by omega) h0 h4).2.2.2.2
    rw [h (64 * i / 52) (by omega), h (64 * i / 52 + 1) this]

/-- `a`'s `W + 1` words into `sA`. -/
theorem aWords_ok (S : Shape) (E : EOk S) (P : InvCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hX : oXE S P.tbl + 32 * S.L ≤ size) (hA : P.sA + 8 * (S.W + 1) ≤ oXE S P.tbl) (h9 : s.gpr .r9 = 2 ^ 51) :
    ∀ k ≤ S.W + 1, WP isa (.block ((List.range k).flatMap (aWord S P))) s fun t =>
      (∀ i < k, word t.mem base (P.sA + 8 * i) = aW S (aL S s base P) i) ∧ Outside base P.sA (8 * k) s.mem t.mem ∧
      (S.W ≤ k → t.gpr .rcx = aL S s base P (S.L - 1) - 2 ^ 51) ∧
      (∀ r, r ∉ [Reg.rax, .rcx, .r8] → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _,
      fun h => absurd h (by have := E.w6; omega), fun _ _ => rfl, rfl, rfl⟩
  | k + 1, hk => by
    have nw := hs.nowrap
    have w6 := E.w6
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (aWords_ok S E P hs hX hA h9 k (by omega)) fun t ⟨w, O, c6, g, rd, wr⟩ => ?_
    have ht : Scr t base size := ⟨by rw [g _ (by decide)]; exact hs.rdi, wr ▸ hs.wr, nw⟩
    have eL : ∀ j < S.L, aL S t base P j = aL S s base P j := fun j hj => O.word (Or.inr (by omega)) (by omega)
    rw [aWord_eq S P k, WP.block_append_iff]
    refine WP.mono (aBi_ok S E P ht hX (i := k) (by omega) (by rw [g _ (by decide)]; exact h9)
      (fun h => by rw [c6 (by omega), eL (S.L - 1) (by have := E.s.l; unfold LOk at this; omega)])) fun u ⟨r8, rc, ku⟩ => ?_
    have hu : Scr u base size := ht.of_keeps ku (by decide)
    refine WP.mono (storeReg_ok hu .r8 (d := P.sA + 8 * k) (by omega)) fun v ⟨mv, gv, _, kv⟩ =>
      ⟨fun i hi => ?_, ?_, fun h => ?_, fun r hr => ?_, by rw [kv.rd, ku.2.2.1, rd], by rw [kv.wr, ku.2.2.2, wr]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [mv, word_wr_ne (d := P.sA + 8 * i) (e := P.sA + 8 * k) _ _ _ (by omega) (by omega) (by omega), ku.2.1]
        exact w i hi
      · rw [mv, word_writeW_self, r8]; exact aW_congr S E eL (by omega)
    · rw [mv, ku.2.1]
      exact (O.mono le_rfl (by omega)).trans
        ((writeW_outside (d := P.sA + 8 * k) _ _ _ (by omega)).mono (by omega) (by omega))
    · rw [gv, rc]
      by_cases h5 : k = S.W - 1
      · simp only [h5, ↓reduceIte, eL (S.L - 1) (by have := E.s.l; unfold LOk at this; omega)]
      · simp only [h5, ↓reduceIte]; exact c6 (by omega)
    · rw [gv, ku.1 r hr, g r hr]

theorem or_shl' (z y : BitVec 64) {b : Nat} (hb : b ≤ 64) (hz : z.toNat < 2 ^ b) :
    (z ||| y <<< b).toNat = z.toNat + y.toNat * 2 ^ b % 2 ^ 64 := by
  obtain h : z &&& y <<< b = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases hj' : j < b
    · simp [hj']
    · rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide)
        (by omega)))]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have e : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← Nat.pow_add]; congr 1; omega
  have hm : y.toNat * 2 ^ b % 2 ^ 64 = 2 ^ b * (y.toNat % 2 ^ (64 - b)) := by
    rw [e, Nat.mul_comm y.toNat, Nat.mul_mod_mul_left]
  have := Nat.mod_lt y.toNat (Nat.two_pow_pos (64 - b))
  have : 2 ^ b * (y.toNat % 2 ^ (64 - b)) + 2 ^ b ≤ 2 ^ b * 2 ^ (64 - b) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
  rw [hm, Nat.add_comm, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

theorem shr_lt (x : BitVec 64) (a : Nat) {b : Nat} (hx : x.toNat < 2 ^ (a + b)) : (x >>> a).toNat < 2 ^ b := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    Nat.add_comm]
  exact hx

theorem two_val (x y : BitVec 64) {a b : Nat} (hab : 52 ≤ a + b) (hb : b ≤ 64) (hx : x.toNat < 2 ^ 52) :
    (x >>> a ||| y <<< b).toNat = x.toNat / 2 ^ a + y.toNat * 2 ^ b % 2 ^ 64 := by
  rw [or_shl' _ _ hb (shr_lt _ a (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hab))),
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem top_val (y : BitVec 64) : (y - 2 ^ 51 : BitVec 64).toNat = (2 ^ 64 - 2 ^ 51 + y.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_sub]; rfl

theorem top_int (y : BitVec 64) (hy : y.toNat < 2 ^ 52) : (y - 2 ^ 51 : BitVec 64).toInt = (y.toNat : Int) - 2 ^ 51 := by
  rw [BitVec.toInt_eq_toNat_cond, top_val y]
  split <;> omega

theorem sar_val (y : BitVec 64) (hy : y.toNat < 2 ^ 52) (e : Nat) : ∃ c : Int,
    (((y - 2 ^ 51).sshiftRight e).toNat : Int) = ((y.toNat : Int) - 2 ^ 51) / 2 ^ e + 2 ^ 64 * c := by
  have hi : ((y - 2 ^ 51 : BitVec 64).sshiftRight e).toInt = ((y.toNat : Int) - 2 ^ 51) / 2 ^ e := by
    rw [BitVec.toInt_sshiftRight, top_int y hy, Int.shiftRight_eq_div_pow]
    norm_cast
  rw [BitVec.toInt_eq_toNat_cond] at hi
  split at hi
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

/-- `a`'s words for six words (P-384): their value modulo `2^448`. -/
theorem aW_val384 (L : Nat → BitVec 64) (hL : ∀ j < 8, (L j).toNat < 2 ^ 52) : ∃ c : Int,
    ((wsum (fun i => (aW Shape.p384 L i).toNat) 7 : Nat) : Int) =
      V 8 (fun j => ((L j).toNat : Int)) - 2 ^ 51 * (2 ^ 52) ^ 7 + 2 ^ 448 * c := by
  have h0 := hL 0 (by decide); have h1 := hL 1 (by decide); have h2 := hL 2 (by decide)
  have h3 := hL 3 (by decide); have h4 := hL 4 (by decide); have h5 := hL 5 (by decide)
  have h6 := hL 6 (by decide); have h7 := hL 7 (by decide)
  have e0 : (aW Shape.p384 L 0).toNat = (L 0).toNat + (L 1).toNat * 2 ^ 52 % 2 ^ 64 := or_shl' _ _ (by decide) h0
  have e1 : (aW Shape.p384 L 1).toNat = (L 1).toNat / 2 ^ 12 + (L 2).toNat * 2 ^ 40 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h1
  have e2 : (aW Shape.p384 L 2).toNat = (L 2).toNat / 2 ^ 24 + (L 3).toNat * 2 ^ 28 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h2
  have e3 : (aW Shape.p384 L 3).toNat = (L 3).toNat / 2 ^ 36 + (L 4).toNat * 2 ^ 16 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h3
  have i4 : (L 4 >>> 48 ||| L 5 <<< 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h4
  have e4 : (aW Shape.p384 L 4).toNat =
      (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 % 2 ^ 64 + (L 6).toNat * 2 ^ 56 % 2 ^ 64 := by
    show ((L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56).toNat = _
    rw [or_shl' _ _ (by decide) (by rw [i4]; omega), i4]
  have e5 : (aW Shape.p384 L 5).toNat =
      (L 6).toNat / 2 ^ 8 + (2 ^ 64 - 2 ^ 51 + (L 7).toNat) % 2 ^ 64 * 2 ^ 44 % 2 ^ 64 := by
    show (L 6 >>> 8 ||| (L 7 - 2 ^ 51) <<< 44).toNat = _
    rw [two_val _ _ (by decide) (by decide) h6, top_val _]
  obtain ⟨c, hc⟩ := sar_val (L 7) h7 20
  have e6 : (aW Shape.p384 L 6) = (L 7 - 2 ^ 51).sshiftRight 20 := rfl
  rw [← e6] at hc
  refine ⟨c, ?_⟩
  simp only [wsum, V, Nat.reduceAdd, e0, e1, e2, e3, e4, e5]
  omega

/-- `a`'s words for nine words (P-521): their value modulo `2^640`. -/
theorem aW_val521 (L : Nat → BitVec 64) (hL : ∀ j < 11, (L j).toNat < 2 ^ 52) : ∃ c : Int,
    ((wsum (fun i => (aW Shape.p521 L i).toNat) 10 : Nat) : Int) =
      V 11 (fun j => ((L j).toNat : Int)) - 2 ^ 51 * (2 ^ 52) ^ 10 + 2 ^ 640 * c := by
  have h0 := hL 0 (by decide); have h1 := hL 1 (by decide); have h2 := hL 2 (by decide)
  have h3 := hL 3 (by decide); have h4 := hL 4 (by decide); have h5 := hL 5 (by decide)
  have h6 := hL 6 (by decide); have h7 := hL 7 (by decide); have h8 := hL 8 (by decide)
  have h9 := hL 9 (by decide); have h10 := hL 10 (by decide)
  have e0 : (aW Shape.p521 L 0).toNat = (L 0).toNat + (L 1).toNat * 2 ^ 52 % 2 ^ 64 := or_shl' _ _ (by decide) h0
  have e1 : (aW Shape.p521 L 1).toNat = (L 1).toNat / 2 ^ 12 + (L 2).toNat * 2 ^ 40 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h1
  have e2 : (aW Shape.p521 L 2).toNat = (L 2).toNat / 2 ^ 24 + (L 3).toNat * 2 ^ 28 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h2
  have e3 : (aW Shape.p521 L 3).toNat = (L 3).toNat / 2 ^ 36 + (L 4).toNat * 2 ^ 16 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h3
  have i4 : (L 4 >>> 48 ||| L 5 <<< 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h4
  have e4 : (aW Shape.p521 L 4).toNat =
      (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 % 2 ^ 64 + (L 6).toNat * 2 ^ 56 % 2 ^ 64 := by
    show ((L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56).toNat = _
    rw [or_shl' _ _ (by decide) (by rw [i4]; omega), i4]
  have e5 : (aW Shape.p521 L 5).toNat = (L 6).toNat / 2 ^ 8 + (L 7).toNat * 2 ^ 44 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h6
  have e6 : (aW Shape.p521 L 6).toNat = (L 7).toNat / 2 ^ 20 + (L 8).toNat * 2 ^ 32 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h7
  have e7 : (aW Shape.p521 L 7).toNat = (L 8).toNat / 2 ^ 32 + (L 9).toNat * 2 ^ 20 % 2 ^ 64 :=
    two_val _ _ (by decide) (by decide) h8
  have e8 : (aW Shape.p521 L 8).toNat =
      (L 9).toNat / 2 ^ 44 + (2 ^ 64 - 2 ^ 51 + (L 10).toNat) % 2 ^ 64 * 2 ^ 8 % 2 ^ 64 := by
    show (L 9 >>> 44 ||| (L 10 - 2 ^ 51) <<< 8).toNat = _
    rw [two_val _ _ (by decide) (by decide) h9, top_val _]
  obtain ⟨c, hc⟩ := sar_val (L 10) h10 56
  have e9 : (aW Shape.p521 L 9) = (L 10 - 2 ^ 51).sshiftRight 56 := rfl
  rw [← e9] at hc
  refine ⟨c, ?_⟩
  simp only [wsum, V, Nat.reduceAdd, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  omega

theorem EOk.p384 : EOk Shape.p384 where
  s := ⟨by unfold LOk; decide, by decide, by decide⟩
  l7 := by decide
  w6 := by decide
  tb := by decide
  xe := by decide
  two := by decide
  topw := by decide
  topu := by decide
  sh := by decide
  cl := by decide
  val := fun L hL => aW_val384 L hL

theorem EOk.p521 : EOk Shape.p521 where
  s := ⟨by unfold LOk; decide, by decide, by decide⟩
  l7 := by decide
  w6 := by decide
  tb := by decide
  xe := by decide
  two := by decide
  topw := by decide
  topu := by decide
  sh := by decide
  cl := by decide
  val := fun L hL => aW_val521 L hL

theorem vzu_ok (s : State) :
    WP isa (.block [.vop .vzeroupper]) s fun t =>
      t.mem = s.mem ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left',
    VOp.exec_mem, VOp.exec_gpr, VOp.exec_rd, VOp.exec_wr]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- The limb vectors into `XE`. -/
theorem xeStores_ok (S : Shape) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D : Nat}
    (hD : oXE S D + 32 * S.L ≤ size) :
    ∀ k ≤ S.L, WP isa (.block ((List.range k).map (fun j => .evStore (sc (oXE S D + 32 * j)) (X j)))) s fun t =>
      t = { s with mem := t.mem } ∧
      (∀ j < k, ∀ l < 4, word t.mem base (oXE S D + 32 * j + 8 * l) = qword256 (s.vy (X j)) l) ∧
      Outside base (oXE S D) (32 * k) s.mem t.mem
  | 0, _ => WP.block_nil ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have nw := hs.nowrap
    rw [List.range_succ, List.map_append, List.map_singleton, WP.block_append_iff]
    refine WP.mono (xeStores_ok S hs hD k (by omega)) fun t ⟨et, w, O⟩ => ?_
    have ht : Scr t base size := by rw [et]; exact ⟨hs.rdi, hs.wr, nw⟩
    refine WP.mono (evst_ok ht (X k) (d := oXE S D + 32 * k) (by omega)) fun u eu => ⟨?_, fun j hj l hl => ?_, ?_⟩
    · rw [eu]; rw [et]
    · have hv : t.vy (X k) = s.vy (X k) := by rw [et, vy_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [eu, word_w256_out _ _ _ (Or.inl (by omega)) (by omega) (by omega)]; exact w j hj l hl
      · rw [eu, word_w256_in _ _ _ _ hl, hv]
    · rw [eu]
      exact (O.mono le_rfl (by omega)).trans ((writeW256_outside' _ _ _ (by omega)).mono (by omega) (by omega))

/-- After the sign: the limbs into `XE`, `a`'s words into `sA`, the sign into `f`'s top two words. -/
theorem tail_ok (S : Shape) (E : EOk S) (P : InvCfg) (hn : P.M.n = S.W) {u : State} {base : Addr} {size : Nat}
    (hs : Scr u base size) (hT : P.tbl + (64 * S.W + 64) ≤ size)
    (hL : ∀ j < S.L, (qword256 (u.vy (X j)) 2).toNat < 2 ^ 52) :
    WP isa (.block ((List.range S.L).map (fun j => .evStore (sc (oXE S P.tbl + 32 * j)) (X j)) ++
      (([.vop .vzeroupper, .movImm64 .r9 (2 ^ 51)] : List Instr) ++ ((List.range (S.W + 1)).flatMap (aWord S P) ++
      ([.store (sc (P.sF + 8 * P.M.n)) .r10, .store (sc (P.sF + 8 * P.M.n - 8)) .r10] : List Instr))))) u fun t =>
      (∃ c : Int, (wordsVal t.mem base P.sA (S.W + 1) : Int) = wOf S u 2 + 2 ^ (64 * (S.W + 1)) * c) ∧
      word t.mem base (P.sF + 8 * S.W) = u.gpr .r10 ∧ word t.mem base (P.sF + 8 * S.W - 8) = u.gpr .r10 ∧
      Outside base P.tbl (64 * S.W + 64) u.mem t.mem ∧ (∀ r, r ∉ [Reg.rax, .rcx, .r8, .r9] → t.gpr r = u.gpr r) ∧
      t.rd = u.rd ∧ t.wr = u.wr := by
  have nw := hs.nowrap
  have xe := E.xe; have w6 := E.w6
  have eA : P.sA = P.tbl + 16 * (S.W + 1) := by simp only [InvCfg.sA, InvCfg.L, hn]
  have eF : P.sF = P.tbl := rfl
  rw [WP.block_append_iff]
  refine WP.mono (xeStores_ok S hs (D := P.tbl) (by simp only [oXE]; omega) S.L le_rfl) fun t₁ ⟨e₁, w₁, O₁⟩ => ?_
  have hs₁ : Scr t₁ base size := by rw [e₁]; exact ⟨hs.rdi, hs.wr, nw⟩
  have g₁ : t₁.gpr = u.gpr := by rw [e₁]
  rw [List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (vzu_ok t₁) fun t₂ ⟨m₂, g₂, r₂, w₂⟩ => ?_
  have hs₂ : Scr t₂ base size := ⟨by rw [g₂]; exact hs₁.rdi, w₂ ▸ hs₁.wr, nw⟩
  rw [WP.block_append_iff]
  have hm : WP isa (.block [.movImm64 .r9 (2 ^ 51)]) t₂ fun t => t.gpr .r9 = 2 ^ 51 ∧ Keeps [.r9] t₂ t := by
    irun
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]
  refine WP.mono hm fun t₃ ⟨r9, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (aWords_ok S E P hs₃ (by simp only [oXE]; omega) (by simp only [oXE, eA]; omega) r9 (S.W + 1) le_rfl)
    fun t₄ ⟨w₄, O₄, _, g₄, r₄, wr₄⟩ => ?_
  have hs₄ : Scr t₄ base size := ⟨by rw [g₄ _ (by decide)]; exact hs₃.rdi, wr₄ ▸ hs₃.wr, nw⟩
  have hL3 : ∀ j < S.L, aL S t₃ base P j = qword256 (u.vy (X j)) 2 := fun j hj => by
    simp only [aL]; rw [k₃.2.1, m₂, show oXE S P.tbl + 32 * j + 16 = oXE S P.tbl + 32 * j + 8 * 2 by omega]
    exact w₁ j hj 2 (by decide)
  have r10 : t₄.gpr .r10 = u.gpr .r10 := by
    rw [g₄ _ (by decide), k₃.1 _ (by decide), g₂, g₁]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₄ .r10 (d := P.sF + 8 * P.M.n) (by simp only [eF, hn]; omega))
    fun t₅ ⟨m₅, g₅, _, kr₅⟩ => ?_
  have hs₅ : Scr t₅ base size := ⟨by rw [g₅]; exact hs₄.rdi, kr₅.wr ▸ hs₄.wr, nw⟩
  refine WP.mono (storeReg_ok hs₅ .r10 (d := P.sF + 8 * P.M.n - 8) (by simp only [eF, hn]; omega))
    fun t ⟨m₆, g₆, _, kr₆⟩ => ⟨?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := E.val (aL S t₃ base P) fun j hj => by rw [hL3 j hj]; exact hL j hj
    refine ⟨c, ?_⟩
    have hw : ∀ i < S.W + 1, word t.mem base (P.sA + 8 * i) = aW S (aL S t₃ base P) i := fun i hi => by
      rw [m₆, word_wr_ne _ _ _ (Or.inr (by simp only [eA, eF, hn]; omega)) (by simp only [eF, hn]; omega)
        (by simp only [eA]; omega), m₅, word_wr_ne _ _ _ (Or.inr (by simp only [eA, eF, hn]; omega))
        (by simp only [eF, hn]; omega) (by simp only [eA]; omega)]
      exact w₄ i hi
    rw [wordsVal_wsum, wsum_congr (g := fun i => (aW S (aL S t₃ base P) i).toNat) fun i hi => by rw [hw i hi], hc, wOf]
    rw [V_congr (fun j (hj : j < S.L) => show ((aL S t₃ base P j).toNat : Int) = ((qword256 (u.vy (X j)) 2).toNat : Int)
      by rw [hL3 j hj])]
  · rw [m₆, word_wr_ne _ _ _ (Or.inr (by simp only [eF, hn]; omega)) (by simp only [eF, hn]; omega) (by omega), m₅,
      hn, word_writeW_self, r10]
  · rw [m₆, hn, word_writeW_self, g₅, r10]
  · rw [m₆, m₅]
    refine (((O₁.mono (by simp only [oXE]; omega) (by simp only [oXE]; omega)).trans ?_).trans
      (O₄.mono (by simp only [eA]; omega) (by simp only [eA]; omega))).trans
      (((writeW_outside _ _ _ (by omega)).mono (by simp only [eF, hn]; omega) (by simp only [eF, hn]; omega)).trans
      ((writeW_outside _ _ _ (by omega)).mono (by simp only [eF, hn]; omega) (by simp only [eF, hn]; omega)))
    rw [k₃.2.1, m₂]; exact Outside.refl _ _ _ _
  · rw [g₆, g₅, g₄ r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩),
      k₃.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact hr.2.2.2), g₂, g₁]
  · rw [kr₆.rd, kr₅.rd, r₄, k₃.2.2.1, r₂, e₁]
  · rw [kr₆.wr, kr₅.wr, wr₄, k₃.2.2.2, w₂, e₁]

theorem top_iff (S : Shape) (hL : 1 ≤ S.L) (F : Nat → Nat) (hF : ∀ j < S.L, F j < 2 ^ 52) {v : Int}
    (hv : V S.L (fun j => (F j : Int)) - 2 ^ 51 * (2 ^ 52) ^ (S.L - 1) = v) :
    F (S.L - 1) = 2 ^ 51 - 1 ↔ (-((2 : Int) ^ 52) ^ (S.L - 1) ≤ v ∧ v < 0) := by
  rw [V_last hL] at hv
  obtain ⟨r0, r1⟩ := V_bnd (S.L - 1) (z := fun j => (F j : Int))
    fun j hj => ⟨Int.natCast_nonneg _, by have := hF j (by omega); omega⟩
  have hT := hF (S.L - 1) (by omega)
  generalize V (S.L - 1) (fun j => (F j : Int)) = R at r0 r1 hv
  generalize ((2 : Int) ^ 52) ^ (S.L - 1) = Q at r1 hv ⊢
  generalize hTe : ((F (S.L - 1) : Nat) : Int) - 2 ^ 51 = T
  have hv' : v = R + Q * T := by rw [← hv, ← hTe]; ring
  subst hv'
  have hQ : 0 < Q := by omega
  rcases lt_trichotomy T (-1) with h | h | h
  · have := Int.mul_le_mul_of_nonneg_left (show T ≤ -2 by omega) hQ.le
    constructor
    · intro e; omega
    · intro ⟨e, _⟩; omega
  · subst h
    constructor
    · intro _; constructor <;> omega
    · intro _; omega
  · have := Int.mul_nonneg hQ.le (show 0 ≤ T by omega)
    constructor
    · intro e; omega
    · intro ⟨_, e⟩; omega

theorem unch_of_outside {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') : Unch base [(o, n)] m m' :=
  fun x hx => h x (hx _ (List.mem_singleton_self _))

/-- The end: the last update, the sign, `a`'s words, the seeded `finish`. -/
theorem finI_ok (S : Shape) (E : EOk S) (P : InvCfg) (hn : P.M.n = S.W) {base : Addr} {size m mi : Nat} {x c : Int}
    {j n N : Nat} {d f g a b : Int} {s : State} (hL : InvLay P size) (G : IGlob S base size P.tbl m mi x)
    (B : PInv S base size P.tbl m mi x c j n N d f g a b s) (hM : ModOkW P.M size m s.mem base) {sd md : Nat}
    (hS : P.seed = some (sd, md)) :
    WP isa (.block (finishI S P)) s fun t => ∃ d' f' g' a' b' : Int,
      RunOk m x c (j + 1) (n + N) d' f' g' a' b' ∧ ∃ A : Nat, (A : Int) = Divstep.norm m a' ∧
      wordsVal t.mem base P.acc P.M.n = (if -((2 : Int) ^ 52) ^ (S.L - 1) ≤ f' ∧ f' < 0 then m - A else A) ∧
      KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have nw := B.scr.nowrap
  have htbl := hL.tbl; unfold invTbl at htbl; rw [hn] at htbl
  have l7 := E.l7; have w6 := E.w6; have tb := E.tb
  have eL : P.L = S.W + 1 := by simp only [InvCfg.L, hn]
  have eF : P.sF = P.tbl := rfl
  rw [finishI]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (updLast_ok G B) fun u ⟨a', b', xu, R, gu, mu, ru, wu⟩ => ?_
  have gu' : u.gpr = s.gpr := congrArg GV.GP.gpr gu
  have hu : Scr u base size := ⟨by rw [gu']; exact B.scr.rdi, wu ▸ B.scr.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (fmask_ok S hu (D := P.tbl) (by simp only [oBS]; omega) (by rw [mu]; exact B.bs)
    (xu.lt (S.L - 1) (by omega) 0 (by decide))) fun u₂ ⟨r10, O₂, g₂, v₂, r₂, w₂⟩ => ?_
  have hu₂ : Scr u₂ base size := ⟨by rw [g₂ _ (by decide)]; exact hu.rdi, w₂ ▸ hu.wr, nw⟩
  rw [show ∀ (A B C D F : List Instr), A ++ (B ++ (C ++ (D ++ F))) = (A ++ (B ++ (C ++ D))) ++ F from
    fun _ _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  have T := tail_ok S E P hn hu₂ (by omega) fun j hj => by rw [v₂]; exact xu.lt j hj 2 (by decide)
  refine WP.mono T fun t₃ ⟨⟨ca, hca⟩, w48, w40, O₃, g₃, r₃, wr₃⟩ => ?_
  have hs₃ : Scr t₃ base size := ⟨by rw [g₃ _ (by decide)]; exact hu₂.rdi, wr₃ ▸ hu₂.wr, nw⟩
  have U₃ : Unch base [(P.tbl, invTbl P.M.n)] s.mem t₃.mem := by
    rw [← mu]
    refine fun y hy => ?_
    have hy' := hy _ (List.mem_singleton_self _)
    simp only [invTbl, hn] at hy'
    rw [O₃ y (by omega), O₂ y (by simp only [oCW]; omega)]
  have hM₃ : ModOkW P.M size m t₃.mem base := modOk_out hM U₃ (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; have := hL.mo_tbl; unfold invTbl at this; exact this) nw
  -- `f`'s sign.
  have ha : wOf S u₂ 2 = a' := by
    have h := xu.val 2 (by decide); simp only [w4] at h
    simp only [wOf, v₂]; exact h
  have hv0 := xu.val 0 (by decide); simp only [w4] at hv0
  have hti := top_iff S (by omega) (fun j => (qword256 (u.vy (X j)) 0).toNat) (fun j hj => xu.lt j hj 0 (by decide)) hv0
  beta_reduce at hti
  generalize (qword256 (u.vy (X (S.L - 1))) 0).toNat = T7 at r10 hti
  obtain ⟨W, hW⟩ : ∃ W : Int, (wordsVal t₃.mem base P.sF P.L : Int) = W := ⟨_, rfl⟩
  have hWv : wordsVal t₃.mem base P.sF P.L = wsum (fun i => (word t₃.mem base (P.sF + 8 * i)).toNat) (S.W - 1) +
      2 ^ (64 * (S.W - 1)) * ((word t₃.mem base (P.sF + 8 * S.W - 8)).toNat +
        2 ^ 64 * (word t₃.mem base (P.sF + 8 * S.W)).toNat) := by
    rw [eL, wordsVal_wsum, show S.W + 1 = (S.W - 1) + 2 by omega, wsum_two, show S.W - 1 + 1 = S.W by omega,
      show P.sF + 8 * (S.W - 1) = P.sF + 8 * S.W - 8 by omega]
  have hRl := wsum_lt (n := S.W - 1) (f := fun i => (word t₃.mem base (P.sF + 8 * i)).toNat) fun i _ => BitVec.isLt _
  rw [w48, w40, r10] at hWv
  generalize wsum (fun i => (word t₃.mem base (P.sF + 8 * i)).toNat) (S.W - 1) = Rw at hWv hRl
  obtain ⟨A, hA⟩ : ∃ A : Nat, 2 ^ (64 * (S.W - 1)) = A := ⟨_, rfl⟩
  rw [hA] at hWv hRl
  have hA0 : 0 < A := by rw [← hA]; exact Nat.two_pow_pos _
  obtain ⟨σ, hσ⟩ : ∃ σ : Int, (T7 = 2 ^ 51 - 1 → σ = 1 ∧ (A : Int) * 2 ^ 128 - A ≤ W ∧ W < A * 2 ^ 128) ∧
      (¬ T7 = 2 ^ 51 - 1 → σ = 0 ∧ 0 ≤ W ∧ W < A) := by
    by_cases h : T7 = 2 ^ 51 - 1
    · refine ⟨1, fun _ => ⟨rfl, ?_⟩, fun h' => absurd h h'⟩
      simp only [h, ↓reduceIte, show (-1 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at hWv
      rw [← hW, hWv]; omega
    · refine ⟨0, fun h' => absurd h' h, fun _ => ⟨rfl, ?_⟩⟩
      simp only [h, ↓reduceIte, show (0 : BitVec 64).toNat = 0 from rfl] at hWv
      rw [← hW, hWv]; omega
  obtain ⟨Mq, hMq⟩ : ∃ Mq : Int, ((2 ^ (64 * P.L) : Nat) : Int) = Mq := ⟨_, rfl⟩
  have eP : ∀ k, (2 : Nat) ^ (64 * (S.W - 1) + k) = A * 2 ^ k := fun k => by rw [Nat.pow_add, hA]
  have hMqA : Mq = (A : Int) * 2 ^ 128 := by
    rw [← hMq, eL, show 64 * (S.W + 1) = 64 * (S.W - 1) + 128 by omega, eP]; push_cast; rfl
  have hMq' : Mq = (2 : Int) ^ (64 * (S.W + 1)) := by rw [← hMq, eL]; push_cast; rfl
  have hmP : ((2 ^ (64 * P.M.n) : Nat) : Int) = (A : Int) * 2 ^ 64 := by
    rw [hn, show 64 * S.W = 64 * (S.W - 1) + 64 by omega, eP]; push_cast; rfl
  have hsg : W - Mq * σ < 0 ↔ T7 = 2 ^ 51 - 1 := by
    rw [hMqA]
    by_cases h : T7 = 2 ^ 51 - 1
    · have := hσ.1 h; simp only [h, iff_true]; rw [this.1]; omega
    · have := hσ.2 h; simp only [h, iff_false]; rw [this.1]; omega
  have hb : -((A : Int) * 2 ^ 64) < W - Mq * σ ∧ W - Mq * σ < A * 2 ^ 64 := by
    rw [hMqA]
    by_cases h : T7 = 2 ^ 51 - 1
    · have := hσ.1 h; rw [this.1]; omega
    · have := hσ.2 h; rw [this.1]; omega
  have hI : IInv P base ⟨(t₃.gpr .rbx).toInt, W - Mq * σ, (wordsVal t₃.mem base P.sG P.L : Int), a',
      (wordsVal t₃.mem base P.sB P.L : Int)⟩ t₃ := by
    refine ⟨BitVec.ofInt_toInt.symm, ?_, rfl, ?_, rfl⟩
    · show _ % _ = (W - Mq * σ) % _
      rw [hMq, hW, Int.sub_mul_emod_self_left]
    · show _ % _ = a' % _
      rw [hMq, eL, hca, ha, ← hMq', Int.add_mul_emod_self_left]
  refine WP.mono (finishS_ok hL hs₃ hM₃ hI hS R.a0 R.a1 (by rw [hmP]; exact hb.1) (by rw [hmP]; exact hb.2))
    fun t ⟨A', hA', hacc, K₄, U₄⟩ => ?_
  dsimp only at hacc
  refine ⟨_, _, _, a', _, R, A', hA', ?_, ?_, ?_⟩
  · rw [hacc]
    by_cases h : T7 = 2 ^ 51 - 1
    · simp only [hsg.mpr h, hti.mp h, ↓reduceIte, and_self]
    · simp only [show ¬ (W - Mq * σ < 0) from fun e => h (hsg.mp e),
        show ¬ (-((2 : Int) ^ 52) ^ (S.L - 1) ≤ -(pend N d f g).f ∧ -(pend N d f g).f < 0) from fun e => h (hti.mpr e),
        ↓reduceIte]
  · refine ⟨fun r hr => ?_, by rw [K₄.rd, r₃, r₂, ru], by rw [K₄.wr, wr₃, w₂, wu]⟩
    have hsub : ∀ r' ∈ [Reg.rax, .rcx, .r8, .r9, .r10], r' ∈ powClob P.M.n := by rw [hn]; exact E.cl
    have n3 : r ∉ [Reg.rax, .rcx, .r8, .r9] := fun h => hr (hsub r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h <;> simp only [h, true_or, or_true]))
    have n2 : r ∉ [Reg.rax, .r10] := fun h => hr (hsub r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h <;> simp only [h, true_or, or_true]))
    rw [K₄.gpr r hr, g₃ r n3, g₂ r n2, gu']
  · refine (U₃.trans U₄).mono fun w hw => ?_
    simp only [invW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with hw | hw | hw | hw <;> simp only [hw, true_or, or_true]

end VG.Proof.Weierstrass.X86_64.IV
