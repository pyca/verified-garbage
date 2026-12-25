module

public import VerifiedGarbage.Proof.Framework.AArch64.Interleave
import VerifiedGarbage.Proof.Framework.AArch64.Schedule
import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.MlKem.CoeffW
public import VerifiedGarbage.Proof.MlKem.AArch64.Dot.Table
public import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
public import VerifiedGarbage.Impl.MlKem.AArch64.AddSubW
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
public import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Arith
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
public import VerifiedGarbage.Proof.MlKem.AArch64.Codec16.Lanes
public import VerifiedGarbage.Proof.MlKem.AArch64.Common
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Impl.MlKem.AArch64.Codec16
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.PolyW
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.MlKem.AArch64.NttCommon
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Impl.MlKem.AArch64.DotW
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec

/-!
# ML-KEM's fused dot product of polynomials stored with 16 bits, on AArch64

`Impl.MlKem.AArch64.DotW.dotW bo bf bg out terms` writes a polynomial that represents `Σ F ∘ G`
(`polySum`) to `bo + out` (`dotW_ok`), for `F` stored as least residues and `G` as the NTT leaves it.
Each of the sixteen iterations gathers the even and odd coefficients of eight pairs of each polynomial
(`gatherW_ok`), adds their products to the sums (`accumulateW_ok`, on lanes `Dot.WSum.next`), reduces the sums
(`finishR_ok`, `Dot.WSum.finish`) and stores the sixteen coefficients (`storeW_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.DotW

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Impl.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Dot
open VG.AArch64.Interleave (Fp fp regFp gbit Indep Indeps Merge run_merge runBlock_append)
open VG.Proof.MlKem.AArch64.Ntt16 (Rep)

/-! ## Halfwords -/

/-- The halfwords of `x` represent `f`, within bounds. -/
def HRep (x : BitVec 128) (f : Nat → Zq) (lo hi : Int) : Prop := ∀ e < 8, Rep (vhalf x e) (f e) lo hi

/-- Eight coefficients from `j` in a vector. -/
theorem hrep_coeffs {m : Mem} {p : Addr} {f : Poly} {lo hi : Int} (h : PolyIsS lo hi m p f) {j : Nat} (hj : j + 8 ≤ 256) :
    HRep (m.read (p + BitVec.ofNat 64 (2 * j)) 16) (fun e => f[j + e]!) lo hi := fun e he => by
  rw [show vhalf (m.read (p + BitVec.ofNat 64 (2 * j)) 16) e = coeffAtW 16 m p (j + e) from
    BitVec.eq_of_toNat_eq (vhalf_read_coeff m p j he)]
  exact h _ (by omega_using [hj, he])

/-- The coefficients `i < t` of `f` are written. -/
def UpTo (lo hi : Int) (m : Mem) (p : Addr) (f : Poly) (t : Nat) : Prop :=
  ∀ i < t, Rep (coeffAtW 16 m p i) f[i]! lo hi

theorem UpTo.write16 {lo hi : Int} {m : Mem} {p : Addr} {f : Poly} {t : Nat} (h : UpTo lo hi m p f t) (ht : t + 8 ≤ 256)
    {x : BitVec 128} (hx : HRep x (fun e => f[t + e]!) lo hi) :
    UpTo lo hi (m.write (p + BitVec.ofNat 64 (2 * t)) 16 x) p f (t + 8) := fun i hi => by
  rw [coeffAtW16_write _ _ (Nat.le_trans ht (by decide)) (by omega_using [hi, ht])]
  by_cases c : t ≤ i
  · rw [ite_eq_left ⟨c, hi⟩]
    have := hx (i - t) (by omega_using [hi, c])
    dsimp only at this
    rw [show t + (i - t) = i by omega_using [c]] at this
    exact this
  · rw [ite_eq_right (fun h => c h.1)]
    exact h i (by omega_using [c])

/-- The even and odd coefficients of eight pairs, from two vectors of sixteen. -/
theorem gatherW_lanes {x y : BitVec 128} {f : Poly} {k : Nat} {lo hi : Int}
    (hx : HRep x (fun e => f[2 * k + e]!) lo hi) (hy : HRep y (fun e => f[2 * k + 8 + e]!) lo hi) :
    HRep (VPermOp.eval .uzp1 .h8 x y) (fun e => f[2 * (k + e)]!) lo hi ∧
    HRep (VPermOp.eval .uzp2 .h8 x y) (fun e => f[2 * (k + e) + 1]!) lo hi := by
  constructor <;> intro e he <;> rw [Ntt16.vhalf_perm_h8 _ _ _ he] <;> dsimp only <;> split
  · have := hx (2 * e) (by omega_arith)
    dsimp only at this
    rw [show 2 * k + 2 * e = 2 * (k + e) by omega_using []] at this; exact this
  · have := hy (2 * e - 8) (by omega_arith)
    dsimp only at this
    rw [show 2 * k + 8 + (2 * e - 8) = 2 * (k + e) by omega_arith] at this; exact this
  · have := hx (2 * e + 1) (by omega_arith)
    dsimp only at this
    rw [show 2 * k + (2 * e + 1) = 2 * (k + e) + 1 by omega_using []] at this; exact this
  · have := hy (2 * e - 7) (by omega_arith)
    dsimp only at this
    rw [show 2 * k + 8 + (2 * e - 7) = 2 * (k + e) + 1 by omega_arith] at this; exact this

/-- The low halfwords of the words of `x`, then of `y`. -/
theorem narrow_lanes {x y : BitVec 128} {f : Nat → Zq} {lo hi : Int}
    (hx : ∀ e < 4, Rep ((vword x e).extractLsb' 0 16) (f e) lo hi)
    (hy : ∀ e < 4, Rep ((vword y e).extractLsb' 0 16) (f (4 + e)) lo hi) :
    HRep (VPermOp.eval .uzp1 .h8 x y) f lo hi := fun e he => by
  rw [Ntt16.vhalf_perm_h8 _ _ _ he]
  dsimp only
  split <;> rename_i c
  · rw [← Ntt16.vword_lo]; exact hx e c
  · have := hy (e - 4) (by omega_using [he])
    rw [show 4 + (e - 4) = e by omega_using [c]] at this
    rw [show 2 * e - 8 = 2 * (e - 4) by omega_using [], ← Ntt16.vword_lo]
    exact this

/-- Eight pairs of coefficients, interleaved. -/
theorem interleave_lanes {x y : BitVec 128} {f : Poly} {k : Nat} {lo hi : Int}
    (hx : HRep x (fun e => f[2 * (k + e)]!) lo hi) (hy : HRep y (fun e => f[2 * (k + e) + 1]!) lo hi) :
    HRep (VPermOp.eval .zip1 .h8 x y) (fun e => f[2 * k + e]!) lo hi ∧
    HRep (VPermOp.eval .zip2 .h8 x y) (fun e => f[2 * k + 8 + e]!) lo hi := by
  constructor <;> intro e he <;> rw [Ntt16.vhalf_perm_h8 _ _ _ he] <;> dsimp only <;> split
  · have := hx (e / 2) (by omega_arith)
    dsimp only at this
    rw [show 2 * (k + e / 2) = 2 * k + e by omega_arith] at this; exact this
  · have := hy (e / 2) (by omega_arith)
    dsimp only at this
    rw [show 2 * (k + e / 2) + 1 = 2 * k + e by omega_arith] at this; exact this
  · have := hx (4 + e / 2) (by omega_arith)
    dsimp only at this
    rw [show 2 * (k + (4 + e / 2)) = 2 * k + 8 + e by omega_arith] at this; exact this
  · have := hy (4 + e / 2) (by omega_arith)
    dsimp only at this
    rw [show 2 * (k + (4 + e / 2)) + 1 = 2 * k + 8 + e by omega_arith] at this; exact this

/-! ## A term -/

def gatherW : List Instr :=
  [.vop (.perm .uzp1 .h8 .v6 .v0 .v1), .vop (.perm .uzp2 .h8 .v7 .v0 .v1),
   .vop (.perm .uzp1 .h8 .v19 .v4 .v5), .vop (.perm .uzp2 .h8 .v20 .v4 .v5)]

def accumulateW : List Instr :=
  [.vop (.smlalH false .v21 .v6 .v19), .vop (.smlalH true .v25 .v6 .v19),
   .vop (.smlalH false .v22 .v7 .v20), .vop (.smlalH true .v26 .v7 .v20),
   .vop (.smlalH false .v23 .v6 .v20), .vop (.smlalH true .v27 .v6 .v20),
   .vop (.smlalH false .v23 .v7 .v19), .vop (.smlalH true .v27 .v7 .v19)]

/-- `x1` and `x2` to the coefficients of a term: `bf` and `bg` plus its offsets, plus `x12`. -/
def pointersW (bf bg : Reg) (fg : Nat × Nat) : List Instr :=
  Impl.MlKem.AArch64.ptrTo .x1 bf fg.1 ++ Impl.MlKem.AArch64.ptrTo .x2 bg fg.2 ++ [.add .x .x1 .x1 .x12, .add .x .x2 .x2 .x12]

theorem not_mem_x12 {r : Reg} (h : r ∉ clob) : r ∉ [Reg.x1, .x2] := fun e => h (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with rfl | rfl <;> decide)

theorem pointersW_ok {s : State} {bf bg : Reg} {fg : Nat × Nat} (hbf : bf ∉ clob) (hbg : bg ∉ clob)
    (hf : fg.1 < 65536) (hg : fg.2 < 65536) :
    WP isa (.block (pointersW bf bg fg)) s fun s' =>
      Only [.x1, .x2] s s' ∧ s'.v = s.v ∧
      s'.gpr .x1 = s.gpr bf + BitVec.ofNat 64 fg.1 + s.gpr .x12 ∧
      s'.gpr .x2 = s.gpr bg + BitVec.ofNat 64 fg.2 + s.gpr .x12 := by
  have n1 : ∀ r, r ∉ clob → r ≠ .x1 := fun r h e => h (by rw [e]; decide)
  have n2 : ∀ r, r ∉ clob → r ≠ .x2 := fun r h e => h (by rw [e]; decide)
  refine WP.mono (WP.keepV (Q := fun s' => Only [.x1, .x2] s s' ∧
    s'.gpr .x1 = s.gpr bf + BitVec.ofNat 64 fg.1 + s.gpr .x12 ∧
    s'.gpr .x2 = s.gpr bg + BitVec.ofNat 64 fg.2 + s.gpr .x12) ?_ ?_) ?_
  · simp only [pointersW, Impl.MlKem.AArch64.ptrTo]
    split <;> split <;> rfl
  · simp only [pointersW, List.append_assoc]
    refine wp_ptrTo (n1 bf hbf).symm hf fun s₁ h₁ e₁ => wp_ptrTo (n2 bg hbg).symm hg fun s₂ h₂ e₂ =>
      wp_add fun s₃ h₃ e₃ => wp_add fun s₄ h₄ e₄ => wp_nil ?_
    refine ⟨(((h₁.trans h₂).trans h₃).trans h₄).mono, ?_, ?_⟩
    · rw [h₄.get .x1, e₃, h₂.get .x1, e₁, h₂.get .x12, h₁.get .x12]
    · rw [e₄, h₃.get .x2, e₂, h₁.get bg (by simpa using n1 bg hbg), h₃.get .x12, h₂.get .x12,
        h₁.get .x12]
  · intro s' h
    exact ⟨h.1.1, h.2, h.1.2⟩

/-- A term with its pointers, in the order of the algorithm. -/
def fullTermW (bf bg : Reg) (fg : Nat × Nat) : List Instr :=
  Impl.MlKem.AArch64.ptrTo .x1 bf fg.1 ++ Impl.MlKem.AArch64.ptrTo .x2 bg fg.2 ++ Impl.MlKem.AArch64.DotW.termW

theorem fullTermW_partition (bf bg : Reg) (fg : Nat × Nat) :
    fullTermW bf bg fg = pointersW bf bg fg ++ (loads ++ gatherW ++ accumulateW) := by
  simp only [fullTermW, Impl.MlKem.AArch64.DotW.termW, pointersW, loads, gatherW, accumulateW,
    List.append_assoc, List.cons_append, List.nil_append]

/-- The sums of pairs `k … k + 3` (`v21`–`v23`) and `k + 4 … k + 7` (`v25`–`v27`) after `n` products of
polynomials, whose sum is `P`. -/
def AccumW (s : State) (n : Nat) (P : Poly) (k : Nat) : Prop := ∀ e < 4,
  WSum (vword (s.v .v21) e) (vword (s.v .v22) e) (vword (s.v .v23) e) n P (k + e) ∧
  WSum (vword (s.v .v25) e) (vword (s.v .v26) e) (vword (s.v .v27) e) n P (k + (4 + e))

section
variable {rest : List Instr} {Q : State → Prop}

/-- `smlal d, n, m` (or `smlal2`): the words of `d` with the signed products of halfwords `p + e`, `p = 4` for
`smlal2`, added. -/
theorem smlal_ok {s : State} (hi : Bool) (d n m : VReg)
    (k : ∀ s', VChg [d] s s' →
      (∀ e < 4, vword (s'.v d) e = vword (s.v d) e + (vhalf (s.v n) ((if hi then 4 else 0) + e)).signExtend 32 *
        (vhalf (s.v m) ((if hi then 4 else 0) + e)).signExtend 32) → WP isa (.block rest) s' Q) :
    WP isa (.block (.vop (.smlalH hi d n m) :: rest)) s Q := by
  refine wp_vop rfl fun s' h => k s' h.chg fun e he => ?_
  rw [h.v, vword_ofVWords _ _ _ _ he]
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> rfl

theorem gatherW_ok {s : State} {F G : Poly} {k : Nat} {l h l' h' : Int}
    (f0 : HRep (s.v .v0) (fun e => F[2 * k + e]!) l h) (f1 : HRep (s.v .v1) (fun e => F[2 * k + 8 + e]!) l h)
    (g0 : HRep (s.v .v4) (fun e => G[2 * k + e]!) l' h') (g1 : HRep (s.v .v5) (fun e => G[2 * k + 8 + e]!) l' h')
    (c : ∀ s', VChg [.v6, .v7, .v19, .v20] s s' →
      HRep (s'.v .v6) (fun e => F[2 * (k + e)]!) l h → HRep (s'.v .v7) (fun e => F[2 * (k + e) + 1]!) l h →
      HRep (s'.v .v19) (fun e => G[2 * (k + e)]!) l' h' → HRep (s'.v .v20) (fun e => G[2 * (k + e) + 1]!) l' h' →
      WP isa (.block rest) s' Q) :
    WP isa (.block (gatherW ++ rest)) s Q := by
  simp only [gatherW, List.cons_append, List.nil_append]
  refine wp_vop (d := .v6) rfl fun s₁ h₁ => wp_vop (d := .v7) rfl fun s₂ h₂ =>
    wp_vop (d := .v19) rfl fun s₃ h₃ => wp_vop (d := .v20) rfl fun s₄ h₄ => ?_
  refine c s₄ (((h₁.chg.trans h₂.chg).trans h₃.chg).trans h₄.chg).mono ?_ ?_ ?_ ?_
  · rw [h₄.get .v6, h₃.get .v6, h₂.get .v6, h₁.v]; exact (gatherW_lanes f0 f1).1
  · rw [h₄.get .v7, h₃.get .v7, h₂.v, h₁.get .v0, h₁.get .v1]
    exact (gatherW_lanes f0 f1).2
  · rw [h₄.get .v19, h₃.v, h₂.get .v4, h₂.get .v5, h₁.get .v4, h₁.get .v5]
    exact (gatherW_lanes g0 g1).1
  · rw [h₄.v, h₃.get .v4, h₃.get .v5, h₂.get .v4, h₂.get .v5, h₁.get .v4, h₁.get .v5]
    exact (gatherW_lanes g0 g1).2

theorem accumulateW_ok {s : State} {n k : Nat} {P F G : Poly} (ha : AccumW s n P k) (hn : n < 4) (hk : k + 8 ≤ 128)
    (hfe : HRep (s.v .v6) (fun e => F[2 * (k + e)]!) 0 3328) (hfo : HRep (s.v .v7) (fun e => F[2 * (k + e) + 1]!) 0 3328)
    (hge : HRep (s.v .v19) (fun e => G[2 * (k + e)]!) (-18288) 18288)
    (hgo : HRep (s.v .v20) (fun e => G[2 * (k + e) + 1]!) (-18288) 18288)
    (c : ∀ s', VChg [.v21, .v25, .v22, .v26, .v23, .v27] s s' → AccumW s' (n + 1) (add P (multiplyNTTs F G)) k →
      WP isa (.block rest) s' Q) :
    WP isa (.block (accumulateW ++ rest)) s Q := by
  simp only [accumulateW, List.cons_append, List.nil_append]
  refine smlal_ok false .v21 .v6 .v19 fun s₁ c₁ l₁ => smlal_ok true .v25 .v6 .v19 fun s₂ c₂ l₂ =>
    smlal_ok false .v22 .v7 .v20 fun s₃ c₃ l₃ => smlal_ok true .v26 .v7 .v20 fun s₄ c₄ l₄ =>
    smlal_ok false .v23 .v6 .v20 fun s₅ c₅ l₅ => smlal_ok true .v27 .v6 .v20 fun s₆ c₆ l₆ =>
    smlal_ok false .v23 .v7 .v19 fun s₇ c₇ l₇ => smlal_ok true .v27 .v7 .v19 fun s₈ c₈ l₈ => ?_
  have C₂ := c₁.trans c₂
  have C₃ := C₂.trans c₃
  have C₄ := C₃.trans c₄
  have C₅ := C₄.trans c₅
  have C₆ := C₅.trans c₆
  have C₇ := C₆.trans c₇
  refine c s₈ (C₇.trans c₈).mono fun e he => ?_
  obtain ⟨lo, hi⟩ := ha e he
  have e4 : 4 + e < 8 := by omega_using [he]
  have e0 : e < 8 := by omega_using [he]
  constructor
  · have w := lo.next (F := F) (G := G) hn (by omega_using [hk, he]) (hfe e e0) (hfo e e0) (hge e e0) (hgo e e0)
    rw [c₈.get .v21, c₇.get .v21, c₆.get .v21, c₅.get .v21, c₄.get .v21, c₃.get .v21, c₂.get .v21, l₁ e he,
      c₈.get .v22, c₇.get .v22, c₆.get .v22, c₅.get .v22, c₄.get .v22, l₃ e he, C₂.get .v22, C₂.get .v7, C₂.get .v20,
      c₈.get .v23, l₇ e he, c₆.get .v23, l₅ e he, C₄.get .v23, C₄.get .v6, C₄.get .v20, C₆.get .v7, C₆.get .v19]
    simpa only [Bool.false_eq_true, ite_false, Nat.zero_add] using w
  · have w := hi.next (F := F) (G := G) hn (by omega_using [hk, he]) (hfe _ e4) (hfo _ e4) (hge _ e4) (hgo _ e4)
    rw [c₈.get .v25, c₇.get .v25, c₆.get .v25, c₅.get .v25, c₄.get .v25, c₃.get .v25, l₂ e he,
      c₁.get .v25, c₁.get .v6, c₁.get .v19,
      c₈.get .v26, c₇.get .v26, c₆.get .v26, c₅.get .v26, l₄ e he, C₃.get .v26, C₃.get .v7, C₃.get .v20,
      l₈ e he, c₇.get .v27, l₆ e he, C₅.get .v27, C₅.get .v6, C₅.get .v20, C₇.get .v7, C₇.get .v19]
    simpa only [ite_true] using w

end

/-- What a term needs: the two polynomials, at `bf` and `bg` plus its offsets, base registers the loop keeps. -/
structure TermInputW (s : State) (bf bg : Reg) (fg : Nat × Nat) (F G : Poly) : Prop where
  baseF : bf ∉ clob
  baseG : bg ∉ clob
  offF : fg.1 < 65536
  offG : fg.2 < 65536
  valueF : PolyIsS 0 3328 s.mem (s.gpr bf + BitVec.ofNat 64 fg.1) F
  valueG : PolyIsNtt s.mem (s.gpr bg + BitVec.ofNat 64 fg.2) G
  readF : ∀ o, o + 16 ≤ 512 → InRegions (s.rd ++ s.wr) (s.gpr bf + BitVec.ofNat 64 fg.1 + BitVec.ofNat 64 o) 16
  readG : ∀ o, o + 16 ≤ 512 → InRegions (s.rd ++ s.wr) (s.gpr bg + BitVec.ofNat 64 fg.2 + BitVec.ofNat 64 o) 16

theorem TermInputW.keep {s s' : State} {bf bg : Reg} {fg : Nat × Nat} {F G : Poly}
    (h : TermInputW s bf bg fg F G) (hk : Only [.x1, .x2] s s') : TermInputW s' bf bg fg F G := by
  refine ⟨h.baseF, h.baseG, h.offF, h.offG, ?_, ?_, ?_, ?_⟩
  · rw [hk.mem, hk.get bf (not_mem_x12 h.baseF)]; exact h.valueF
  · rw [hk.mem, hk.get bg (not_mem_x12 h.baseG)]; exact h.valueG
  · rw [hk.rd, hk.wr, hk.get bf (not_mem_x12 h.baseF)]; exact h.readF
  · rw [hk.rd, hk.wr, hk.get bg (not_mem_x12 h.baseG)]; exact h.readG

theorem fullTermW_ok {s : State} {bf bg : Reg} {fg : Nat × Nat} {P F G : Poly}
    {n k : Nat} (h : TermInputW s bf bg fg F G) (hx : s.gpr .x12 = BitVec.ofNat 64 (2 * (2 * k))) (hk : k + 8 ≤ 128)
    (hc : VConsts s) (ha : AccumW s n P k) (hn : n < 4) :
    WP isa (.block (fullTermW bf bg fg)) s fun s' =>
      Only [.x1, .x2] s s' ∧ VConsts s' ∧ AccumW s' (n + 1) (add P (multiplyNTTs F G)) k := by
  rw [fullTermW_partition, WP.block_append_iff]
  refine WP.mono (pointersW_ok h.baseF h.baseG h.offF h.offG) fun s₁ ⟨h₁, v₁, e₁, e₂⟩ => ?_
  have hc₁ : VConsts s₁ := ⟨by rw [v₁]; exact hc.q, by rw [v₁]; exact hc.m⟩
  have ha₁ : AccumW s₁ n P k := by simpa only [AccumW, v₁] using ha
  rw [hx] at e₁ e₂
  have two : ∀ i < 2, 2 * (2 * k) + 16 * i + 16 ≤ 512 := fun i hi => by omega_using [hk, hi]
  have next : ∀ a : Addr, a + BitVec.ofNat 64 (2 * (2 * k)) + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 (2 * (2 * k + 8)) :=
    fun a => ptr_add a _ _
  rw [List.append_assoc, ← List.append_nil accumulateW]
  refine loads_ok (fun i hi => by rw [h₁.rd, h₁.wr, e₁, ptr_add]; exact h.readF _ (two i hi))
    (fun i hi => by rw [h₁.rd, h₁.wr, e₂, ptr_add]; exact h.readG _ (two i hi)) fun s₂ c₂ l0 l1 l4 l5 => ?_
  rw [e₁, h₁.mem] at l0
  rw [e₁, h₁.mem, next] at l1
  rw [e₂, h₁.mem] at l4
  rw [e₂, h₁.mem, next] at l5
  refine gatherW_ok (by rw [l0]; exact hrep_coeffs h.valueF (by omega_using [hk]))
    (by rw [l1]; exact hrep_coeffs h.valueF (by omega_using [hk]))
    (by rw [l4]; exact hrep_coeffs h.valueG (by omega_using [hk]))
    (by rw [l5]; exact hrep_coeffs h.valueG (by omega_using [hk])) fun s₃ c₃ fe fo ge go => ?_
  have C₃ := c₂.trans c₃
  have ha₃ : AccumW s₃ n P k := by
    simpa only [AccumW, C₃.get .v21, C₃.get .v22, C₃.get .v23, C₃.get .v25, C₃.get .v26, C₃.get .v27] using ha₁
  refine accumulateW_ok ha₃ hn hk fe fo ge go fun s₄ c₄ a₄ => wp_nil ?_
  have C := C₃.trans c₄
  refine ⟨?_, hc₁.chg C, a₄⟩
  exact ⟨fun r hr => by rw [C.gpr]; exact h₁.gpr r hr, C.mem.trans h₁.mem, C.rd.trans h₁.rd,
    C.wr.trans h₁.wr, C.sp.trans h₁.sp, fun r hr => by rw [C.v r (by revert r hr; decide +kernel)]; exact h₁.vcs r hr⟩

theorem termsW_ok {bf bg : Reg} (terms : List (Nat × Nat)) {F G : (Nat × Nat) → Poly}
    {s : State} {P : Poly} {n k : Nat} (hx : s.gpr .x12 = BitVec.ofNat 64 (2 * (2 * k))) (hk : k + 8 ≤ 128)
    (hc : VConsts s) (ha : AccumW s n P k) (hn : n + terms.length ≤ 4)
    (hin : ∀ fg ∈ terms, TermInputW s bf bg fg (F fg) (G fg)) :
    WP isa (.block (terms.flatMap (fullTermW bf bg))) s fun s' =>
      Only [.x1, .x2] s s' ∧ VConsts s' ∧ AccumW s' (n + terms.length) (polySum terms F G P) k := by
  induction terms generalizing s P n with
  | nil => exact wp_nil ⟨Only.refl _ _, hc, ha⟩
  | cons fg terms ih =>
    simp only [List.length_cons] at hn
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (fullTermW_ok (hin fg (by simp)) hx hk hc ha (by omega_using [hn])) fun s₁ ⟨h₁, hc₁, ha₁⟩ => ?_
    refine WP.mono (ih (by rw [h₁.get .x12]; exact hx) hc₁ ha₁ (by omega_using [hn])
      (fun fg hf => (hin fg (by simp [hf])).keep h₁)) fun s₂ ⟨h₂, hc₂, ha₂⟩ => ?_
    refine ⟨(h₁.trans h₂).mono (by simp), hc₂, ?_⟩
    rw [List.length_cons, show n + (terms.length + 1) = n + 1 + terms.length by omega_using []]
    exact ha₂

/-! ## The reduction -/

section
variable {rest : List Instr} {Q : State → Prop}

/-- `sqdmulh t, d, M; mls d, t, q`: `barr` of each lane of `d`. -/
theorem barrW_ok {s : State} {d t : VReg} (hdt : d ≠ t := by decide) (ht16 : t ≠ .v16 := by decide)
    (hc : VConsts s)
    (k : ∀ s', VChg [t, d] s s' → (∀ e < 4, vword (s'.v d) e = barr (vword (s.v d) e)) → WP isa (.block rest) s' Q) :
    WP isa (.block (.vop (.sqdmulh t d .v17) :: .vop (.mls d t .v16) :: rest)) s Q := by
  have m : ∀ e < 4, vword (s.v .v17) e = 645084#32 := fun e he => BitVec.eq_of_toNat_eq (hc.m e he)
  have q : ∀ e < 4, vword (s.v .v16) e = 3329#32 := fun e he => BitVec.eq_of_toNat_eq (hc.q e he)
  have l : ∀ x : BitVec 32, sqdmulhLane x 645084#32 = some (BitVec.ofInt 32 ((2 * x.toInt * 645084) >>> 32)) := fun x => by
    rw [sqdmulhLane, ite_eq_right (fun h => absurd h.2 (by decide))]; rfl
  refine wp_vop (d := t) (x := ofVWords (BitVec.ofInt 32 ((2 * (vword (s.v d) 0).toInt * 645084) >>> 32))
    (BitVec.ofInt 32 ((2 * (vword (s.v d) 1).toInt * 645084) >>> 32))
    (BitVec.ofInt 32 ((2 * (vword (s.v d) 2).toInt * 645084) >>> 32))
    (BitVec.ofInt 32 ((2 * (vword (s.v d) 3).toInt * 645084) >>> 32)))
    (by simp only [VOp.eval, m 0 (by decide), m 1 (by decide), m 2 (by decide), m 3 (by decide), l]) fun s₁ h₁ => ?_
  refine wp_vop (d := d) rfl fun s₂ h₂ => k s₂ (h₁.chg.trans h₂.chg) fun e he => ?_
  rw [h₂.v, vword_mapWords3 _ _ _ _ he, h₁.get d hdt, h₁.get .v16 ht16.symm, h₁.v, q e he, vword_ofVWords _ _ _ _ he, barr]
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> rfl

/-- `finishR a b c g t`: `barr (a + barr b · g)` in `a` and `barr c` in `c`. -/
theorem finishR_ok {s : State} {a b c g t : VReg}
    (hab : a ≠ b := by decide) (hac : a ≠ c := by decide) (hat : a ≠ t := by decide)
    (hbc : b ≠ c := by decide) (hbt : b ≠ t := by decide) (hct : c ≠ t := by decide)
    (hgb : g ≠ b := by decide) (hgt : g ≠ t := by decide)
    (ha16 : a ≠ .v16 := by decide) (ha17 : a ≠ .v17 := by decide)
    (hb16 : b ≠ .v16 := by decide) (hb17 : b ≠ .v17 := by decide)
    (ht16 : t ≠ .v16 := by decide) (ht17 : t ≠ .v17 := by decide) (hc : VConsts s)
    (k : ∀ s', VChg ([t, b] ++ [a] ++ [t, a] ++ [t, c]) s s' →
      (∀ e < 4, vword (s'.v a) e = barr (vword (s.v a) e + barr (vword (s.v b) e) * vword (s.v g) e)) →
      (∀ e < 4, vword (s'.v c) e = barr (vword (s.v c) e)) → WP isa (.block rest) s' Q) :
    WP isa (.block (Impl.MlKem.AArch64.DotW.finishR a b c g t ++ rest)) s Q := by
  simp only [Impl.MlKem.AArch64.DotW.finishR, List.cons_append, List.nil_append]
  refine barrW_ok hbt ht16 hc fun s₁ h₁ l₁ => wp_vop (d := a) rfl fun s₂ h₂ => ?_
  have c₂ := (hc.chg h₁ (by simp [hb16.symm, ht16.symm]) (by simp [hb17.symm, ht17.symm])).chg h₂.chg
    (by simp [ha16.symm]) (by simp [ha17.symm])
  refine barrW_ok hat ht16 c₂ fun s₃ h₃ l₃ => ?_
  have c₃ := c₂.chg h₃ (by simp [ha16.symm, ht16.symm]) (by simp [ha17.symm, ht17.symm])
  refine barrW_ok hct ht16 c₃ fun s₄ h₄ l₄ => ?_
  refine k s₄ (((h₁.trans h₂.chg).trans h₃).trans h₄) (fun e he => ?_) fun e he => ?_
  · rw [h₄.get a (by simp [hat, hac]), l₃ e he, h₂.v, vword_mapWords3 _ _ _ _ he, l₁ e he,
      h₁.get a (by simp [hat, hab]), h₁.get g (by simp [hgt, hgb])]
  · rw [l₄ e he, h₃.get c (by simp [hct, hac.symm]), h₂.get c hac.symm, h₁.get c (by simp [hct, hbc.symm])]

theorem clearW_ok {s : State} {k : Nat} (hk : k + 8 ≤ 128)
    (c : ∀ s', VChg [.v21, .v22, .v23, .v25, .v26, .v27] s s' → AccumW s' 0 zero k →
      WP isa (.block rest) s' Q) :
    WP isa (.block (Impl.MlKem.AArch64.DotW.clearW ++ rest)) s Q := by
  simp only [Impl.MlKem.AArch64.DotW.clearW, List.cons_append, List.nil_append]
  refine wp_vop (d := .v21) rfl fun s₁ h₁ => wp_vop (d := .v22) rfl fun s₂ h₂ =>
    wp_vop (d := .v23) rfl fun s₃ h₃ => wp_vop (d := .v25) rfl fun s₄ h₄ =>
    wp_vop (d := .v26) rfl fun s₅ h₅ => wp_vop (d := .v27) rfl fun s₆ h₆ => ?_
  refine c s₆ (((((h₁.chg.trans h₂.chg).trans h₃.chg).trans h₄.chg).trans h₅.chg).trans h₆.chg).mono fun e he => ?_
  have z : ∀ e, vword 0 e = 0 := fun e => by simp [vword]
  rw [h₆.get .v21, h₅.get .v21, h₄.get .v21, h₃.get .v21, h₂.get .v21, h₁.v,
    h₆.get .v22, h₅.get .v22, h₄.get .v22, h₃.get .v22, h₂.v, h₆.get .v23, h₅.get .v23, h₄.get .v23, h₃.v,
    h₆.get .v25, h₅.get .v25, h₄.v, h₆.get .v26, h₅.v, h₆.v, z]
  exact ⟨WSum.zero (by omega_using [hk, he]), WSum.zero (by omega_using [hk, he])⟩

end

/-- The low halfwords of the words of `x` and `y` are the pairs from `k` on of `R`, as the dot product
leaves them. -/
def PairsW (x y : BitVec 128) (R : Poly) (k : Nat) : Prop := ∀ e < 4,
  Rep ((vword x e).extractLsb' 0 16) (R[2 * (k + e)]!) (-225) 3553 ∧
  Rep ((vword y e).extractLsb' 0 16) (R[2 * (k + e) + 1]!) (-225) 3553

def computeW (bf bg : Reg) (terms : List (Nat × Nat)) : List Instr :=
  Impl.MlKem.AArch64.DotW.clearW ++ terms.flatMap (fullTermW bf bg) ++
    [.ldrq .v18 .x3 0, .ldrq .v28 .x3 16] ++
    Impl.MlKem.AArch64.DotW.finishR .v21 .v22 .v23 .v18 .v24 ++
    Impl.MlKem.AArch64.DotW.finishR .v25 .v26 .v27 .v28 .v24

theorem computeW_ok {s : State} {rF rG : Reg} (terms : List (Nat × Nat)) {F G : (Nat × Nat) → Poly} {k : Nat} {t : Addr}
    (hx : s.gpr .x12 = BitVec.ofNat 64 (2 * (2 * k))) (hk : k + 8 ≤ 128) (hc : VConsts s) (hn : terms.length ≤ 4)
    (hin : ∀ fg ∈ terms, TermInputW s rF rG fg (F fg) (G fg)) (h3 : s.gpr .x3 = t + BitVec.ofNat 64 (4 * k))
    (hr : ∀ i < 2, InRegions (s.rd ++ s.wr) (t + BitVec.ofNat 64 (4 * (k + 4 * i))) 16)
    (hg : GammaArtifact s.mem t) :
    WP isa (.block (computeW rF rG terms)) s fun s' =>
      Only [.x1, .x2] s s' ∧ VConsts s' ∧
      PairsW (s'.v .v21) (s'.v .v23) (polySum terms F G) k ∧ PairsW (s'.v .v25) (s'.v .v27) (polySum terms F G) (k + 4) := by
  simp only [computeW, List.append_assoc]
  refine clearW_ok hk fun s₁ h₁ a₁ => ?_
  have k₁ := only_vchg h₁
  rw [WP.block_append_iff]
  refine WP.mono (termsW_ok terms (F := F) (G := G) (by rw [k₁.get .x12]; exact hx) hk (hc.chg h₁) a₁
    (by simpa only [Nat.zero_add] using hn) fun fg hf => (hin fg hf).keep (k₁.mono (by simp))) fun s₂ ⟨k₂, c₂, a₂⟩ => ?_
  rw [Nat.zero_add] at a₂
  have K₂ := k₁.trans k₂
  simp only [List.cons_append, List.nil_append]
  refine wp_ldrq (a := t + BitVec.ofNat 64 (4 * k)) (by decide) (by rw [K₂.get .x3, h3, BitVec.add_zero])
    (by rw [K₂.rd, K₂.wr]; exact hr 0 (by decide)) fun s₃ h₃ => ?_
  refine wp_ldrq (a := t + BitVec.ofNat 64 (4 * (k + 4))) (by decide) (by rw [h₃.gpr, K₂.get .x3, h3, ptr_add]; congr 2)
    (by rw [h₃.rd, h₃.wr, K₂.rd, K₂.wr]; exact hr 1 (by decide)) fun s₄ h₄ => ?_
  have C₄ := h₃.chg.trans h₄.chg
  have c₄ := c₂.chg C₄
  refine finishR_ok (a := .v21) (b := .v22) (c := .v23) (g := .v18) (t := .v24) (hc := c₄) (k := fun s₅ h₅ l21 l23 => ?_)
  rw [← List.append_nil (Impl.MlKem.AArch64.DotW.finishR _ _ _ _ _)]
  refine finishR_ok (a := .v25) (b := .v26) (c := .v27) (g := .v28) (t := .v24) (hc := c₄.chg h₅)
    (k := fun s₆ h₆ l25 l27 => wp_nil ?_)
  refine ⟨((((k₁.trans k₂).trans (only_vchg C₄)).trans (only_vchg h₅)).trans (only_vchg h₆)).mono (by simp),
    (c₄.chg h₅).chg h₆, fun e he => ?_, fun e he => ?_⟩
  · rw [h₆.get .v21, h₆.get .v23, l21 e he, l23 e he, C₄.get .v21, C₄.get .v22, C₄.get .v23]
    exact (a₂ e he).1.finish hn (by
      rw [h₄.get .v18, h₃.v, K₂.mem, hg.vword (by omega_using [hk]) he])
  · rw [l25 e he, l27 e he, h₅.get .v25, h₅.get .v26, h₅.get .v27, h₅.get .v28, C₄.get .v25, C₄.get .v26, C₄.get .v27,
      Nat.add_assoc k 4 e]
    exact (a₂ e he).2.finish hn (by
      rw [h₄.v, h₃.mem, K₂.mem, hg.vword (by omega_using [hk]) he, Nat.add_assoc k 4 e])

/-! ## The store -/

theorem storeW_ok {s : State} {p : Addr} {k : Nat} {R : Poly}
    (hx0 : s.gpr .x0 = p + BitVec.ofNat 64 (2 * (2 * k))) (hk : k + 8 ≤ 128)
    (hw : ∀ o, o + 16 ≤ 512 → InRegions s.wr (p + BitVec.ofNat 64 o) 16) (hc : VConsts s)
    (lo : PairsW (s.v .v21) (s.v .v23) R k) (hi : PairsW (s.v .v25) (s.v .v27) R (k + 4))
    (ho : UpTo (-225) 3553 s.mem p R (2 * k)) :
    WP isa (.block Impl.MlKem.AArch64.DotW.storeW) s fun s' => Keep [] s s' ∧ VConsts s' ∧
      Frame [⟨p, 512⟩] s.mem s'.mem ∧ UpTo (-225) 3553 s'.mem p R (2 * k + 8 + 8) := by
  simp only [Impl.MlKem.AArch64.DotW.storeW]
  refine wp_vop (d := .v0) rfl fun s₁ h₁ => wp_vop (d := .v1) rfl fun s₂ h₂ =>
    wp_vop (d := .v2) rfl fun s₃ h₃ => wp_vop (d := .v3) rfl fun s₄ h₄ => ?_
  have E := narrow_lanes (f := fun e => R[2 * (k + e)]!) (fun e he => (lo e he).1) (fun e he => by
    have := (hi e he).1; rw [Nat.add_assoc] at this; exact this)
  have O := narrow_lanes (f := fun e => R[2 * (k + e) + 1]!) (fun e he => (lo e he).2) (fun e he => by
    have := (hi e he).2; rw [Nat.add_assoc] at this; exact this)
  obtain ⟨z1, z2⟩ := interleave_lanes E O
  refine wp_strq (a := p + BitVec.ofNat 64 (2 * (2 * k))) (by decide)
    (by rw [h₄.gpr, h₃.gpr, h₂.gpr, h₁.gpr, hx0, BitVec.add_zero])
    (by rw [h₄.wr, h₃.wr, h₂.wr, h₁.wr]; exact hw _ (by omega_using [hk])) fun s₅ h₅ => ?_
  refine wp_strq (a := p + BitVec.ofNat 64 (2 * (2 * k + 8))) (by decide)
    (by rw [h₅.gpr, h₄.gpr, h₃.gpr, h₂.gpr, h₁.gpr, hx0, ptr_add]; congr 2)
    (by rw [h₅.wr, h₄.wr, h₃.wr, h₂.wr, h₁.wr]; exact hw _ (by omega_using [hk])) fun s₆ h₆ => wp_nil ?_
  have hm : s₆.mem = (s.mem.write (p + BitVec.ofNat 64 (2 * (2 * k))) 16 (s₄.v .v2)).write
      (p + BitVec.ofNat 64 (2 * (2 * k + 8))) 16 (s₄.v .v3) := by
    rw [h₆.mem, h₅.mem, h₄.mem, h₃.mem, h₂.mem, h₁.mem, h₅.v]
  rw [← h₁.v] at z1 z2
  rw [show VPermOp.eval .uzp1 .h8 (s.v .v23) (s.v .v27) = s₂.v .v1 by rw [h₂.v, h₁.get .v23, h₁.get .v27],
    ← h₂.get .v0] at z1 z2
  refine ⟨(((((h₁.keep.trans h₂.keep).trans h₃.keep).trans h₄.keep).trans h₅.keep).trans h₆.keep).mono,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h₆.v, h₅.v, h₄.get .v16, h₃.get .v16, h₂.get .v16, h₁.get .v16]; exact hc.q
  · rw [h₆.v, h₅.v, h₄.get .v17, h₃.get .v17, h₂.get .v17, h₁.get .v17]; exact hc.m
  · rw [hm]
    exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ (contains_off (by omega_using [hk]) (by decide))).write
      (List.mem_singleton_self _) _ (contains_off (by omega_using [hk]) (by decide))
  · rw [hm]
    exact (ho.write16 (by omega_using [hk]) (by rw [h₄.get .v2, h₃.v]; exact z1)).write16 (by omega_using [hk])
      (by rw [h₄.v, h₃.get .v0, h₃.get .v1]; exact z2)

/-! ## The loop -/

/-- What the loop needs, from the state before it: the polynomials of each term, the output
apart from them and from the table of `γ`. -/
structure LoopDataW (s₀ : State) (bf bg : Reg) (p t : Addr) (terms : List (Nat × Nat))
    (F G : (Nat × Nat) → Poly) : Prop where
  count : terms.length ≤ 4
  input : ∀ fg ∈ terms, TermInputW s₀ bf bg fg (F fg) (G fg)
  apartF : ∀ fg ∈ terms, (⟨p, 512⟩ : Region).Disjoint ⟨s₀.gpr bf + BitVec.ofNat 64 fg.1, 512⟩
  apartG : ∀ fg ∈ terms, (⟨p, 512⟩ : Region).Disjoint ⟨s₀.gpr bg + BitVec.ofNat 64 fg.2, 512⟩
  write : ∀ o, o + 16 ≤ 512 → InRegions s₀.wr (p + BitVec.ofNat 64 o) 16
  tableApart : (⟨p, 512⟩ : Region).Disjoint ⟨t, 512⟩
  tableRead : ∀ o, o + 16 ≤ 512 → InRegions (s₀.rd ++ s₀.wr) (t + BitVec.ofNat 64 o) 16
  table : GammaArtifact s₀.mem t

/-- After `c` iterations. -/
structure LoopInvW (s₀ : State) (p t : Addr) (R : Poly) (c : Nat) (s : State) : Prop where
  keep : Keep clob s₀ s
  frame : Frame [⟨p, 512⟩] s₀.mem s.mem
  constants : VConsts s
  x0 : s.gpr .x0 = p + BitVec.ofNat 64 (32 * c)
  x3 : s.gpr .x3 = t + BitVec.ofNat 64 (32 * c)
  x12 : s.gpr .x12 = BitVec.ofNat 64 (32 * c)
  x11 : (s.gpr .x11).toNat = 16 - c
  out : UpTo (-225) 3553 s.mem p R (16 * c)

/-- A polynomial apart from the frame. -/
theorem polyIsS_frame512 {lo hi : Int} {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {q : Addr} {f : Poly}
    (hd : ∀ r ∈ rs, (⟨q, 512⟩ : Region).Disjoint r) (h : PolyIsS lo hi m q f) : PolyIsS lo hi m' q f := fun i hi => by
  rw [show coeffAtW 16 m' q i = coeffAtW 16 m q i from
    hf.readW (r := ⟨q, 512⟩) (contains_off (show 2 * i + 16 / 8 ≤ 512 by omega_using [hi]) (by decide)) hd (by decide)]
  exact h i hi

theorem LoopInvW.input {s₀ s : State} {bf bg : Reg} {p t : Addr} {terms : List (Nat × Nat)}
    {F G : (Nat × Nat) → Poly} {R : Poly} {c : Nat} (h : LoopInvW s₀ p t R c s)
    (hd : LoopDataW s₀ bf bg p t terms F G) {fg : Nat × Nat} (hf : fg ∈ terms) : TermInputW s bf bg fg (F fg) (G fg) := by
  have i := hd.input fg hf
  have ef := h.keep.get bf i.baseF
  have eg := h.keep.get bg i.baseG
  refine ⟨i.baseF, i.baseG, i.offF, i.offG, ?_, ?_, ?_, ?_⟩
  · rw [ef]; exact polyIsS_frame512 h.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (hd.apartF fg hf).symm) i.valueF
  · rw [eg]; exact polyIsS_frame512 h.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (hd.apartG fg hf).symm) i.valueG
  · rw [h.keep.rd, h.keep.wr, ef]; exact i.readF
  · rw [h.keep.rd, h.keep.wr, eg]; exact i.readG

theorem LoopInvW.table {s₀ s : State} {bf bg : Reg} {p t : Addr} {terms : List (Nat × Nat)}
    {F G : (Nat × Nat) → Poly} {R : Poly} {c : Nat} (h : LoopInvW s₀ p t R c s)
    (hd : LoopDataW s₀ bf bg p t terms F G) : GammaArtifact s.mem t := fun i hi => by
  rw [show s.mem.readW (t + BitVec.ofNat 64 (8 * i)) 64 = s₀.mem.readW (t + BitVec.ofNat 64 (8 * i)) 64 from
    h.frame.readW (r := ⟨t, 512⟩) (contains_off (show 8 * i + 64 / 8 ≤ 512 by omega_using [hi]) (by decide))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.tableApart.symm) (by decide)]
  exact hd.table i hi

/-! ## The order of an iteration

`bodyW` runs the pieces of an iteration in the order `order`. A piece that is taken before others touches nothing
that they do, which is checked on footprints: those of all the instructions that a `ptrTo` may consist of, so that
the check does not depend on the offsets. -/

/-- `x`'s instructions are among those whose footprints `x` lists. -/
def Covered (x : List Instr × List Fp) : Prop := ∀ i ∈ x.1, ∃ F ∈ x.2, fp .x0 i = some F

/-- Each piece that `arrange` takes is independent of those it overtakes. -/
def okP : List Nat → List (List Fp) → Bool
  | [], _ => true
  | k :: ks, gs =>
    match gs[k]? with
    | some g => (gs.take k).all (fun h => h.all fun a => g.all fun b => a.indep .x0 b) && okP ks (gs.eraseIdx k)
    | none => true

theorem run_swap {a b : List Instr} (h : Indeps .x0 a b) (s : State) :
    runBlock isa (b ++ a) s = runBlock isa (a ++ b) s := by
  have l : ∀ a : List Instr, Merge a a [] := fun a => by
    induction a with
    | nil => exact .nil
    | cons x a ih => exact .left ih
  have m : ∀ b : List Instr, Merge (b ++ a) a b := fun b => by
    induction b with
    | nil => exact l a
    | cons y b ih => exact .right ih
  exact run_merge (m b) h s

theorem run_arrange : ∀ (ks : List Nat) {xs : List (List Instr × List Fp)}, (∀ x ∈ xs, Covered x) →
    okP ks (xs.map (·.2)) = true → ∀ s,
    runBlock isa (Impl.MlKem.AArch64.DotW.arrange ks (xs.map (·.1))) s = runBlock isa (xs.map (·.1)).flatten s
  | [], _, _, _, _ => rfl
  | k :: ks, xs, hc, h, s => by
    unfold Impl.MlKem.AArch64.DotW.arrange
    rw [List.getElem?_map]
    rcases hx : xs[k]? with _ | x
    · rfl
    · obtain ⟨hk, ex⟩ := List.getElem?_eq_some_iff.mp hx
      simp only [okP, List.getElem?_map, hx, Option.map_some, Bool.and_eq_true] at h
      rw [← Schedule.map_erase] at h
      simp only [Option.map_some, ← Schedule.map_erase]
      have ih := run_arrange ks (fun y hy => hc y (List.mem_of_mem_eraseIdx hy)) h.2
      have ind : Indeps .x0 ((xs.take k).map (·.1)).flatten x.1 := fun i hi j hj => by
        obtain ⟨p, hp, hip⟩ := List.mem_flatten.mp hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
        obtain ⟨F, hF, eF⟩ := hc y (List.mem_of_mem_take hy) i hip
        obtain ⟨G, hG, eG⟩ := hc x (List.mem_of_getElem? hx) j hj
        have t := h.1
        rw [← List.map_take] at t
        exact ⟨F, G, eF, eG, Indep.of (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t _
          (List.mem_map_of_mem hy)) F hF) G hG)⟩
      have e : (xs.map (·.1)).flatten =
          ((xs.take k).map (·.1)).flatten ++ x.1 ++ ((xs.drop (k + 1)).map (·.1)).flatten := by
        conv => lhs; rw [show xs = xs.take k ++ x :: xs.drop (k + 1) by
          rw [← ex, List.getElem_cons_drop, List.take_append_drop]]
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.append_assoc]
      have r : runBlock isa (((xs.take k).map (·.1)).flatten ++ x.1 ++ ((xs.drop (k + 1)).map (·.1)).flatten) s =
          runBlock isa (x.1 ++ (((xs.take k).map (·.1)).flatten ++ ((xs.drop (k + 1)).map (·.1)).flatten)) s := by
        rw [runBlock_append (_ ++ x.1), ← run_swap ind, ← runBlock_append, List.append_assoc]
      rw [e, r, runBlock_append, runBlock_append x.1, funext ih, List.eraseIdx_eq_take_drop_succ, List.map_append,
        List.flatten_append]

/-- An instruction as a piece, with its footprint. -/
def one (i : Instr) : List Instr × List Fp := ([i], (fp .x0 i).toList)

/-- A `ptrTo` as a piece, with the footprints of its two forms. -/
def ptr (d b : Reg) (off : Nat) : List Instr × List Fp :=
  (Impl.MlKem.AArch64.ptrTo d b off, [regFp 0 (gbit d), regFp (gbit b ||| gbit d) (gbit d), regFp (gbit b) (gbit d)])

theorem ptr_covered (d b : Reg) (off : Nat) : Covered (ptr d b off) := fun i hi => by
  simp only [ptr, Impl.MlKem.AArch64.ptrTo] at hi ⊢
  split at hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  · subst hi; exact ⟨_, by simp, rfl⟩
  · rcases hi with rfl | rfl
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩

theorem one_covered {l : List Instr} (h : l.all (fun i => (fp .x0 i).isSome) = true) :
    ∀ x ∈ l.map one, Covered x := fun x hx i hi => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  obtain rfl := List.mem_singleton.mp hi
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h _ hj)
  exact ⟨F, by simp [one, hF], hF⟩

def termX (bf bg : Reg) (fg : Nat × Nat) : List (List Instr × List Fp) :=
  ptr .x1 bf fg.1 :: ptr .x2 bg fg.2 :: Impl.MlKem.AArch64.DotW.termW.map one

/-- The pieces of an iteration with their footprints. -/
def piecesX (bf bg : Reg) (terms : List (Nat × Nat)) : List (List Instr × List Fp) :=
  Impl.MlKem.AArch64.DotW.clearW.map one ++ terms.flatMap (termX bf bg) ++ Impl.MlKem.AArch64.DotW.restW.map one

theorem piecesX_covered (bf bg : Reg) (terms : List (Nat × Nat)) : ∀ x ∈ piecesX bf bg terms, Covered x := by
  intro x hx
  simp only [piecesX, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | ⟨fg, -, hx⟩) | hx
  · exact one_covered (by decide +kernel) x hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ptr_covered _ _ _
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ptr_covered _ _ _
      · exact one_covered (by decide +kernel) x hx
  · exact one_covered (by decide +kernel) x hx

theorem one_fst (l : List Instr) : (l.map one).map (·.1) = l.map ([·]) := by
  rw [List.map_map]; rfl

theorem piecesX_fst (bf bg : Reg) (terms : List (Nat × Nat)) :
    (piecesX bf bg terms).map (·.1) = Impl.MlKem.AArch64.DotW.pieces bf bg terms := by
  simp only [piecesX, Impl.MlKem.AArch64.DotW.pieces, List.map_append, List.map_flatMap, termX, List.map_cons, one_fst]
  rfl

theorem singles_flatten (l : List Instr) : (l.map ([·])).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

theorem pieces_flatten (bf bg : Reg) (terms : List (Nat × Nat)) :
    (Impl.MlKem.AArch64.DotW.pieces bf bg terms).flatten =
      computeW bf bg terms ++ Impl.MlKem.AArch64.DotW.storeW := by
  have t : (terms.flatMap fun fg => Impl.MlKem.AArch64.ptrTo .x1 bf fg.1 :: Impl.MlKem.AArch64.ptrTo .x2 bg fg.2 ::
      Impl.MlKem.AArch64.DotW.termW.map ([·])).flatten = terms.flatMap (fullTermW bf bg) := by
    induction terms with
    | nil => rfl
    | cons fg terms ih =>
      rw [List.flatMap_cons, List.flatten_append, ih, List.flatMap_cons, List.flatten_cons, List.flatten_cons,
        singles_flatten, fullTermW]
      simp only [List.append_assoc]
  simp only [Impl.MlKem.AArch64.DotW.pieces, List.flatten_append, singles_flatten, t, computeW,
    Impl.MlKem.AArch64.DotW.restW, List.append_assoc]

/-- The bases of the factors of the rows. -/
def Bases (bf bg : Reg) : Prop := (bf, bg) ∈ [(Reg.x27, Reg.x27), (.x19, .x27), (.x13, .x14)]

/-- The footprints depend on the number of terms only. -/
theorem piecesX_snd (bf bg : Reg) (terms : List (Nat × Nat)) :
    (piecesX bf bg terms).map (·.2) = (piecesX bf bg (List.replicate terms.length (0, 0))).map (·.2) := by
  simp only [piecesX, List.map_append]
  congr 2
  induction terms with
  | nil => rfl
  | cons fg terms ih =>
    simp only [List.length_cons, List.replicate_succ, List.flatMap_cons, List.map_append, ih]
    rfl

theorem order_ok {bf bg : Reg} (hb : Bases bf bg) (terms : List (Nat × Nat)) (hn : terms.length ≤ 4) :
    okP (Impl.MlKem.AArch64.DotW.order terms.length) ((piecesX bf bg terms).map (·.2)) = true := by
  rw [piecesX_snd]
  exact (show ∀ b ∈ [(Reg.x27, Reg.x27), (.x19, .x27), (.x13, .x14)], ∀ n < 5,
    okP (Impl.MlKem.AArch64.DotW.order n) ((piecesX b.1 b.2 (List.replicate n (0, 0))).map (·.2)) = true
    by decide +kernel) _ hb _ (Nat.lt_succ_of_le hn)

theorem bodyW_ok {s : State} {bf bg : Reg} (hb : Bases bf bg) {terms : List (Nat × Nat)} (hn : terms.length ≤ 4)
    {Q : State → Prop} (w : WP isa (.block (computeW bf bg terms ++ (Impl.MlKem.AArch64.DotW.storeW ++
      Impl.MlKem.AArch64.DotW.bumpW))) s Q) :
    WP isa (.block (Impl.MlKem.AArch64.DotW.bodyW bf bg terms)) s Q := by
  obtain ⟨t, x, hq⟩ := VG.Interleave.runBlock_of_WP w
  refine WP.of_runBlock ⟨t, ?_, hq⟩
  rw [Impl.MlKem.AArch64.DotW.bodyW, runBlock_append, ← piecesX_fst,
    run_arrange _ (piecesX_covered bf bg terms) (order_ok hb terms hn), piecesX_fst, pieces_flatten, ← runBlock_append,
    List.append_assoc]
  exact x

theorem bumpW_ok (s : State) : WP isa (.block Impl.MlKem.AArch64.DotW.bumpW) s fun s' =>
    Only [.x0, .x3, .x12, .x11] s s' ∧ s'.v = s.v ∧
    s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 32 ∧
    s'.gpr .x3 = s.gpr .x3 + BitVec.ofNat 64 32 ∧
    s'.gpr .x12 = s.gpr .x12 + BitVec.ofNat 64 32 ∧
    s'.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1 := by
  refine WP.mono (WP.keepV (Q := fun s' => Only [.x0, .x3, .x12, .x11] s s' ∧
    s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 32 ∧
    s'.gpr .x3 = s.gpr .x3 + BitVec.ofNat 64 32 ∧
    s'.gpr .x12 = s.gpr .x12 + BitVec.ofNat 64 32 ∧
    s'.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1) (by decide) ?_) ?_
  · refine wp_addImm (by decide) fun s₁ h₁ e₁ => wp_addImm (by decide) fun s₂ h₂ e₂ =>
      wp_addImm (by decide) fun s₃ h₃ e₃ => wp_subImm (by decide) fun s₄ h₄ e₄ => wp_nil ?_
    exact ⟨(((h₁.trans h₂).trans h₃).trans h₄).mono,
      by rw [h₄.get .x0, h₃.get .x0, h₂.get .x0, e₁],
      by rw [h₄.get .x3, h₃.get .x3, e₂, h₁.get .x3],
      by rw [h₄.get .x12, e₃, h₂.get .x12, h₁.get .x12],
      by rw [e₄, h₃.get .x11, h₂.get .x11, h₁.get .x11]⟩
  · intro s' h; exact ⟨h.1.1, h.2, h.1.2⟩

theorem stepW_ok {s₀ s : State} {bf bg : Reg} {p t : Addr} {terms : List (Nat × Nat)}
    {F G : (Nat × Nat) → Poly} {c : Nat} (hb : Bases bf bg)
    (hd : LoopDataW s₀ bf bg p t terms F G) (hc : c < 16)
    (h : LoopInvW s₀ p t (polySum terms F G) c s) :
    WP isa (.block (Impl.MlKem.AArch64.DotW.bodyW bf bg terms)) s fun s' =>
      LoopInvW s₀ p t (polySum terms F G) (c + 1) s' ∧ ((s'.gpr .x11).toNat ≠ 0 ↔ c + 1 ≠ 16) := by
  refine bodyW_ok hb hd.count ?_
  rw [WP.block_append_iff]
  have e32 : 32 * c = 2 * (2 * (8 * c)) := by omega_using []
  refine WP.mono (computeW_ok terms (F := F) (G := G) (k := 8 * c) (t := t) (by rw [h.x12, e32]) (by omega_using [hc])
    h.constants hd.count (fun _ hf => h.input hd hf) (by rw [h.x3]; congr 2; omega_using [])
    (fun i hi => by rw [h.keep.rd, h.keep.wr]; exact hd.tableRead _ (by omega_using [hc, hi]))
    (h.table hd)) fun s₁ ⟨k₁, c₁, lo, hi⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeW_ok (p := p) (k := 8 * c) (by rw [k₁.get .x0, h.x0, e32]) (by omega_using [hc])
    (fun o ho => by rw [k₁.wr, h.keep.wr]; exact hd.write o ho) c₁ lo hi
    (by rw [k₁.mem, show 2 * (8 * c) = 16 * c by omega_using []]; exact h.out)) fun s₂ ⟨k₂, c₂, f₂, o₂⟩ => ?_
  refine WP.mono (bumpW_ok s₂) fun s₃ ⟨k₃, v₃, e0, e3, e12, e11⟩ => ?_
  have counter : (s₃.gpr .x11).toNat = 16 - (c + 1) := by
    rw [e11, k₂.get .x11, k₁.get .x11, toNat_sub_n (by rw [h.x11]; simp only [BitVec.toNat_ofNat]; omega_using [hc]), h.x11]
    simp only [BitVec.toNat_ofNat]
    omega_using []
  refine ⟨⟨((h.keep.trans ((k₁.keep.trans k₂).trans k₃.keep)).mono), h.frame.trans ?_,
    ⟨by rw [v₃]; exact c₂.q, by rw [v₃]; exact c₂.m⟩, ?_, ?_, ?_, counter, ?_⟩, by rw [counter]; omega_using [hc]⟩
  · rw [k₃.mem, ← k₁.mem]; exact f₂
  · rw [e0, k₂.get .x0, k₁.get .x0, h.x0, ptr_add]; rfl
  · rw [e3, k₂.get .x3, k₁.get .x3, h.x3, ptr_add]; rfl
  · rw [e12, k₂.get .x12, k₁.get .x12, h.x12, ← BitVec.ofNat_add]; rfl
  · rw [k₃.mem, show 16 * (c + 1) = 2 * (8 * c) + 8 + 8 by omega_using []]; exact o₂

theorem loopW_ok {s₀ s : State} {bf bg : Reg} {p t : Addr} {terms : List (Nat × Nat)}
    {F G : (Nat × Nat) → Poly} (hb : Bases bf bg) (hd : LoopDataW s₀ bf bg p t terms F G)
    (h : LoopInvW s₀ p t (polySum terms F G) 0 s) :
    WP isa (.loop (.block (Impl.MlKem.AArch64.DotW.bodyW bf bg terms)) (.nonzero .x .x11)) s
      (LoopInvW s₀ p t (polySum terms F G) 16) :=
  count_loop (by decide) (LoopInvW s₀ p t (polySum terms F G)) (fun _ hc _ hi => stepW_ok hb hd hc hi) h

def setupW (bo : Reg) (out : Nat) : List Instr := ptrTo .x0 bo out ++ vconsts ++
  [.adrSym .x3 "VG_MLKEM_GAMMA", .movz .x .x11 16 0, .movz .x .x12 0 0]

theorem setupW_ok {s : State} {bo : Reg} (hbo : bo ≠ .x0) {out : Nat} (ho : out < 65536)
    (R : Poly) :
    WP isa (.block (setupW bo out)) s
      (LoopInvW s (s.gpr bo + BitVec.ofNat 64 out) (s.syms "VG_MLKEM_GAMMA") R 0) := by
  unfold setupW
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono_syms (wp_ptrTo' (d := .x0) (b := bo) (s := s)
    (Q := fun s' => Only [.x0] s s' ∧ s'.gpr .x0 = s.gpr bo + BitVec.ofNat 64 out)
    hbo.symm ho (fun _ hk hx => ⟨hk, hx⟩)) ?_
  intro s₁ h₁ sy₁
  rw [WP.block_append_iff]
  refine WP.mono_syms (Ntt.vconsts_ok s₁) ?_
  intro s₂ ⟨k₂, m₂, c₂, _⟩ sy₂
  refine WP.mono (WP.keepV (Q := fun s₃ => Only [.x3, .x11, .x12] s₂ s₃ ∧
    s₃.gpr .x3 = s₂.syms "VG_MLKEM_GAMMA" ∧ s₃.gpr .x11 = BitVec.ofNat 64 16 ∧ s₃.gpr .x12 = 0)
    (by rfl) (wp_x (by rfl) fun s₃ k₃ e₃ => wp_movz fun s₄ k₄ e₄ =>
      wp_movz fun s₅ k₅ e₅ => wp_nil ⟨((k₃.trans k₄).trans k₅).mono,
        by rw [k₅.get .x3, k₄.get .x3, e₃], by rw [k₅.get .x11, e₄]; rfl, by rw [e₅]; rfl⟩))
    fun s₃ ⟨⟨k₃, e₃, e11, e12⟩, v₃⟩ => ?_
  have hm : s₃.mem = s.mem := k₃.mem.trans (m₂.trans h₁.1.mem)
  refine ⟨((h₁.1.keep.trans k₂).trans k₃.keep).mono,
    by rw [hm]; exact Frame.refl _ _, ⟨by rw [v₃]; exact c₂.q, by rw [v₃]; exact c₂.m⟩,
    ?_, ?_, e12, ?_, ?_⟩
  · rw [k₃.get .x0, k₂.get .x0, h₁.2]; exact (BitVec.add_zero _).symm
  · rw [e₃, sy₂, sy₁]; exact (BitVec.add_zero _).symm
  · rw [e11]; rfl
  · intro i hi; exact absurd hi (Nat.not_lt_zero i)

theorem dotW_partition (bo bf bg : Reg) (out : Nat) (terms : List (Nat × Nat)) :
    Impl.MlKem.AArch64.DotW.dotW bo bf bg out terms =
      .seq (.block (setupW bo out))
        (.loop (.block (Impl.MlKem.AArch64.DotW.bodyW bf bg terms)) (.nonzero .x .x11)) := by
  simp only [Impl.MlKem.AArch64.DotW.dotW, setupW, List.append_assoc]

theorem dotW_ok {s : State} {bo bf bg : Reg} (hbo : bo ≠ .x0) (hb : Bases bf bg) {out : Nat} (ho : out < 65536)
    (terms : List (Nat × Nat)) {F G : (Nat × Nat) → Poly}
    (hd : LoopDataW s bf bg (s.gpr bo + BitVec.ofNat 64 out) (s.syms "VG_MLKEM_GAMMA") terms F G) :
    WP isa (Impl.MlKem.AArch64.DotW.dotW bo bf bg out terms) s fun s' =>
      Keep clob s s' ∧ Frame [⟨s.gpr bo + BitVec.ofNat 64 out, 512⟩] s.mem s'.mem ∧
      PolyIsDot s'.mem (s.gpr bo + BitVec.ofNat 64 out) (polySum terms F G) := by
  rw [dotW_partition]
  exact WP.seq (WP.mono (setupW_ok hbo ho (polySum terms F G)) fun s₁ h₁ =>
    WP.mono (loopW_ok hb hd h₁) fun s₂ h₂ => ⟨h₂.keep, h₂.frame, h₂.out⟩)

/-- `TermInputW` in a state that agrees on what it reads, from other bases. -/
theorem TermInputW.congr {s s' : State} {bf bg bf' bg' : Reg} {fg fg' : Nat × Nat} {F G : Poly}
    (h : TermInputW s bf bg fg F G) (hf : bf' ∉ clob) (hg : bg' ∉ clob) (h1 : fg'.1 < 65536) (h2 : fg'.2 < 65536)
    (ef : s'.gpr bf' + BitVec.ofNat 64 fg'.1 = s.gpr bf + BitVec.ofNat 64 fg.1)
    (eg : s'.gpr bg' + BitVec.ofNat 64 fg'.2 = s.gpr bg + BitVec.ofNat 64 fg.2)
    (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : TermInputW s' bf' bg' fg' F G :=
  ⟨hf, hg, h1, h2, by rw [hm, ef]; exact h.valueF, by rw [hm, eg]; exact h.valueG,
    by rw [hrd, hwr, ef]; exact h.readF, by rw [hrd, hwr, eg]; exact h.readG⟩

/-- `LoopDataW` in a state that agrees on what it reads. -/
theorem LoopDataW.congr {s s' : State} {bf bg : Reg} {p t : Addr} {T : List (Nat × Nat)}
    {F G : (Nat × Nat) → Poly} (h : LoopDataW s bf bg p t T F G)
    (ef : s'.gpr bf = s.gpr bf) (eg : s'.gpr bg = s.gpr bg)
    (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : LoopDataW s' bf bg p t T F G :=
  ⟨h.count, fun fg hfg => (h.input fg hfg).congr (h.input fg hfg).baseF (h.input fg hfg).baseG (h.input fg hfg).offF
      (h.input fg hfg).offG (by rw [ef]) (by rw [eg]) hm hrd hwr,
    fun fg hfg => by rw [ef]; exact h.apartF fg hfg, fun fg hfg => by rw [eg]; exact h.apartG fg hfg,
    fun o ho => by rw [hwr]; exact h.write o ho, h.tableApart,
    fun c hc => by rw [hrd, hwr]; exact h.tableRead c hc, by rw [hm]; exact h.table⟩

/-- `LoopDataW` with the factors' bases moved by `f0` and `g0` into the offsets. -/
theorem LoopDataW.rebase {s s' : State} {bf bg bf' bg' : Reg} {p t : Addr} {T : List (Nat × Nat)} {f0 g0 : Nat}
    {F G : (Nat × Nat) → Poly}
    (h : LoopDataW s bf bg p t (T.map fun fg => (f0 + fg.1, g0 + fg.2)) F G)
    (hf' : bf' ∉ clob) (hg' : bg' ∉ clob)
    (ef : s'.gpr bf' = s.gpr bf + BitVec.ofNat 64 f0) (eg : s'.gpr bg' = s.gpr bg + BitVec.ofNat 64 g0)
    (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    LoopDataW s' bf' bg' p t T (fun fg => F (f0 + fg.1, g0 + fg.2)) (fun fg => G (f0 + fg.1, g0 + fg.2)) := by
  have mm : ∀ fg ∈ T, (f0 + fg.1, g0 + fg.2) ∈ T.map fun fg => (f0 + fg.1, g0 + fg.2) :=
    fun fg h => List.mem_map_of_mem h
  have af : ∀ fg : Nat × Nat, s'.gpr bf' + BitVec.ofNat 64 fg.1 = s.gpr bf + BitVec.ofNat 64 (f0 + fg.1) :=
    fun fg => by rw [ef, BitVec.add_assoc, BitVec.ofNat_add]
  have ag : ∀ fg : Nat × Nat, s'.gpr bg' + BitVec.ofNat 64 fg.2 = s.gpr bg + BitVec.ofNat 64 (g0 + fg.2) :=
    fun fg => by rw [eg, BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨?_, fun fg hfg => ?_, fun fg hfg => ?_, fun fg hfg => ?_, fun o ho => ?_, h.tableApart,
    fun c hc => ?_, by rw [hm]; exact h.table⟩
  · have c := h.count; rw [List.length_map] at c; exact c
  · have i := h.input _ (mm fg hfg)
    exact i.congr hf' hg' (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) i.offF)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) i.offG) (af fg) (ag fg) hm hrd hwr
  · have a := h.apartF _ (mm fg hfg); dsimp only at a; rw [af]; exact a
  · have a := h.apartG _ (mm fg hfg); dsimp only at a; rw [ag]; exact a
  · rw [hwr]; exact h.write o ho
  · rw [hrd, hwr]; exact h.tableRead c hc

theorem polySum_map (T : List (Nat × Nat)) (f : Nat × Nat → Nat × Nat) (F G : (Nat × Nat) → Poly) :
    polySum (T.map f) F G = polySum T (fun fg => F (f fg)) (fun fg => G (f fg)) := by
  simp only [polySum, List.foldl_map]

/-- `rowCall`: `dotW_ok` for the function, from its caller's state. -/
theorem rowCall_ok {s : State} {k sf sg : Nat} {F G : (Nat × Nat) → Poly}
    (hd : LoopDataW s .x13 .x14 (s.gpr .x15) (s.syms "VG_MLKEM_GAMMA") (Impl.MlKem.AArch64.DotW.rowTerms k sf sg)
      F G) :
    WP isa (Impl.MlKem.AArch64.DotW.rowCall k sf sg) s fun t =>
      Keep (linkRegs ++ clob) s t ∧ Frame [⟨s.gpr .x15, 512⟩] s.mem t.mem ∧
      PolyIsDot t.mem (s.gpr .x15) (polySum (Impl.MlKem.AArch64.DotW.rowTerms k sf sg) F G) := by
  have e13 : s.callEntry.gpr .x13 = s.gpr .x13 := State.callEntry_gpr s (by decide)
  have e14 : s.callEntry.gpr .x14 = s.gpr .x14 := State.callEntry_gpr s (by decide)
  have e15 : s.callEntry.gpr .x15 + BitVec.ofNat 64 0 = s.gpr .x15 := by
    rw [State.callEntry_gpr s (by decide)]; exact BitVec.add_zero _
  have hd' : LoopDataW s.callEntry .x13 .x14 (s.callEntry.gpr .x15 + BitVec.ofNat 64 0)
      (s.callEntry.syms "VG_MLKEM_GAMMA") (Impl.MlKem.AArch64.DotW.rowTerms k sf sg)
      F G := by
    rw [e15]; exact hd.congr e13 e14 rfl rfl rfl
  obtain ⟨tr, t, ex, kt, ft, pt⟩ := dotW_ok (s := s.callEntry) (bo := .x15) (by decide) (by simp [Bases]) (by decide) _ hd'
  have h30 : t.gpr .x30 = s.callEntry.gpr .x30 := kt.gpr .x30 (by decide)
  have ret : isa.ret s.callEntry t = some t := by simp only [isa, VG.AArch64.ret, h30, ↓reduceIte]
  rw [e15] at ft pt
  exact ⟨_, _, Exec.call (call_callEntry s) ex ret,
    ⟨fun r hr => by
      rw [kt.gpr r (fun h => hr (List.mem_append_right _ h)),
        State.callEntry_gpr s (fun h => hr (List.mem_append_left _ h))], kt.rd, kt.wr, kt.sp, kt.vcs⟩, ft, pt⟩

/-- `dotRow`: the row's bases into `x13`–`x15`, then `rowCall`. The terms are those of `dotW` with the bases'
offsets `f0` and `g0` added. -/
theorem dotRow_ok {s : State} {bo bf bg : Reg} (hf : bf ∉ [Reg.x13]) (hg : bg ∉ [Reg.x13, .x14])
    (hb : bo ∉ [Reg.x13, .x14, .x15]) {out f0 g0 k sf sg : Nat} (ho : out < 65536) (hf0 : f0 < 65536)
    (hg0 : g0 < 65536) {terms : List (Nat × Nat)}
    (hT : terms = (Impl.MlKem.AArch64.DotW.rowTerms k sf sg).map fun fg => (f0 + fg.1, g0 + fg.2))
    {F G : (Nat × Nat) → Poly}
    (hd : LoopDataW s bf bg (s.gpr bo + BitVec.ofNat 64 out) (s.syms "VG_MLKEM_GAMMA") terms
      F G) :
    WP isa (Impl.MlKem.AArch64.DotW.dotRow bo bf bg out f0 g0 k sf sg) s fun t =>
      Keep (([.x13, .x14, .x15] : List Reg) ++ (linkRegs ++ clob)) s t ∧ Frame [⟨s.gpr bo + BitVec.ofNat 64 out, 512⟩] s.mem t.mem ∧
      PolyIsDot t.mem (s.gpr bo + BitVec.ofNat 64 out) (polySum terms F G) := by
  subst hT
  unfold Impl.MlKem.AArch64.DotW.dotRow
  rw [List.append_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf hg hb
  refine WP.seq (WP.mono_syms (wp_ptrTo (Ne.symm hf) hf0 fun s₁ h₁ e₁ =>
    wp_ptrTo (Ne.symm hg.2) hg0 fun s₂ h₂ e₂ => wp_ptrTo' (Ne.symm hb.2.2) ho fun s₃ h₃ e₃ =>
      (⟨(h₁.trans h₂).trans h₃,
        by rw [h₃.get .x13, h₂.get .x13, e₁],
        by rw [h₃.get .x14, e₂, h₁.get bg (by simpa using hg.1)],
        by rw [e₃, h₂.get bo (by simpa using hb.2.1), h₁.get bo (by simpa using hb.1)]⟩ :
        Only ([.x13] ++ [.x14] ++ [.x15]) s s₃ ∧ s₃.gpr .x13 = s.gpr bf + BitVec.ofNat 64 f0 ∧
          s₃.gpr .x14 = s.gpr bg + BitVec.ofNat 64 g0 ∧ s₃.gpr .x15 = s.gpr bo + BitVec.ofNat 64 out))
    fun s₃ ⟨h, x13, x14, x15⟩ hy => ?_)
  have hd' := hd.rebase (s' := s₃) (bf' := .x13) (bg' := .x14) (by decide) (by decide) x13 x14 h.mem h.rd h.wr
  rw [← x15, ← hy] at hd'
  refine WP.mono (rowCall_ok hd') fun t ⟨kt, ft, pt⟩ => ⟨(h.keep.trans kt), ?_, ?_⟩
  · rw [← x15, ← h.mem]; exact ft
  · rw [← x15, polySum_map]; exact pt

/-- `rowDot`: `dotW_ok` or `dotRow_ok`, with the registers of both. -/
theorem rowDot_ok {s : State} {bo bf bg : Reg} (h0 : bo ≠ .x0) (hB : Bases bf bg) (hf : bf ∉ [Reg.x13]) (hg : bg ∉ [Reg.x13, .x14])
    (hb : bo ∉ [Reg.x13, .x14, .x15]) {out f0 g0 k sf sg : Nat} (ho : out < 65536) (hf0 : f0 < 65536)
    (hg0 : g0 < 65536) {terms : List (Nat × Nat)}
    (hT : terms = (Impl.MlKem.AArch64.DotW.rowTerms k sf sg).map fun fg => (f0 + fg.1, g0 + fg.2))
    {F G : (Nat × Nat) → Poly}
    (hd : LoopDataW s bf bg (s.gpr bo + BitVec.ofNat 64 out) (s.syms "VG_MLKEM_GAMMA") terms
      F G) :
    WP isa (Impl.MlKem.AArch64.DotW.rowDot bo bf bg out f0 g0 k sf sg terms) s fun t =>
      Keep (([.x13, .x14, .x15] : List Reg) ++ (linkRegs ++ clob)) s t ∧ Frame [⟨s.gpr bo + BitVec.ofNat 64 out, 512⟩] s.mem t.mem ∧
      PolyIsDot t.mem (s.gpr bo + BitVec.ofNat 64 out) (polySum terms F G) := by
  unfold Impl.MlKem.AArch64.DotW.rowDot
  split
  · exact WP.mono (dotW_ok h0 hB ho terms hd) fun t ⟨kt, ft, pt⟩ =>
      ⟨kt.mono fun r hr => List.mem_append_right _ (List.mem_append_right _ hr), ft, pt⟩
  · exact dotRow_ok hf hg hb ho hf0 hg0 hT hd

/-! ## Polynomials in 544-byte buffers

`ReadyW`: what the fused dot product needs of polynomials stored with 16 bits in the first half of
buffers of 544 bytes, from which `ReadyW.data` gives `dotW`'s `LoopDataW`. -/

structure ReadyW (s : State) (p t : Addr) (terms : List (Nat × Nat))
    (F G : (Nat × Nat) → Poly) : Prop where
  count : terms.length ≤ 4
  offF : ∀ fg ∈ terms, fg.1 < 65536
  offG : ∀ fg ∈ terms, fg.2 < 65536
  inputF : ∀ fg ∈ terms, PolyIsW 16 s.mem (s.gpr .x27+BitVec.ofNat 64 fg.1) (F fg)
  inputG : ∀ fg ∈ terms, PolyIsNtt s.mem (s.gpr .x27+BitVec.ofNat 64 fg.2) (G fg)
  apartF : ∀ fg ∈ terms, (slotRegion p).Disjoint (slotRegion (s.gpr .x27+BitVec.ofNat 64 fg.1))
  apartG : ∀ fg ∈ terms, (slotRegion p).Disjoint (slotRegion (s.gpr .x27+BitVec.ofNat 64 fg.2))
  readF : ∀ fg ∈ terms, Covers [slotRegion (s.gpr .x27+BitVec.ofNat 64 fg.1)] (s.rd++s.wr)
  readG : ∀ fg ∈ terms, Covers [slotRegion (s.gpr .x27+BitVec.ofNat 64 fg.2)] (s.rd++s.wr)
  write : Covers [slotRegion p] s.wr
  tableApart : (slotRegion p).Disjoint ⟨t,512⟩
  tableRead : Covers [⟨t,512⟩] (s.rd++s.wr)
  table : GammaArtifact s.mem t

theorem half_sub (p : Addr) : Region.Sub ⟨p, 512⟩ (slotRegion p) := Region.sub_prefix (by decide)

theorem ReadyW.data {s : State} {p t : Addr} {terms : List (Nat × Nat)}
    {F G : (Nat × Nat) → Poly} (h : ReadyW s p t terms F G) : LoopDataW s .x27 .x27 p t terms F G := by
  have rd : ∀ {a : Addr}, Covers [slotRegion a] (s.rd ++ s.wr) → ∀ o, o + 16 ≤ 512 →
      InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 o) 16 := fun h o ho =>
    h _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [ho]) (by decide)))
  refine ⟨h.count, fun fg hf => ⟨by decide, by decide, h.offF fg hf, h.offG fg hf, polyIsS_of (h.inputF fg hf),
    h.inputG fg hf, rd (h.readF fg hf), rd (h.readG fg hf)⟩, ?_, ?_, ?_, h.tableApart.sub_left (half_sub p), ?_, h.table⟩
  · intro fg hf; exact ((h.apartF fg hf).sub_left (half_sub p)).sub_right (half_sub _)
  · intro fg hf; exact ((h.apartG fg hf).sub_left (half_sub p)).sub_right (half_sub _)
  · intro o ho
    exact h.write _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [ho]) (by decide)))
  · intro o ho
    exact h.tableRead _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [ho]) (by decide)))

/-- `ReadyW` with the first polynomial of each term at `bf` plus its offset, its
coefficients' 512 bytes alone read (`Â` after the key, where the next 512
bytes are the next entry's). -/
structure ReadyWB (s : State) (bf : Reg) (p t : Addr) (terms : List (Nat × Nat))
    (F G : (Nat × Nat) → Poly) : Prop where
  base : bf ∉ clob
  count : terms.length ≤ 4
  offF : ∀ fg ∈ terms, fg.1 < 65536
  offG : ∀ fg ∈ terms, fg.2 < 65536
  inputF : ∀ fg ∈ terms, PolyIsW 16 s.mem (s.gpr bf+BitVec.ofNat 64 fg.1) (F fg)
  inputG : ∀ fg ∈ terms, PolyIsNtt s.mem (s.gpr .x27+BitVec.ofNat 64 fg.2) (G fg)
  apartF : ∀ fg ∈ terms, (slotRegion p).Disjoint ⟨s.gpr bf+BitVec.ofNat 64 fg.1, 512⟩
  apartG : ∀ fg ∈ terms, (slotRegion p).Disjoint (slotRegion (s.gpr .x27+BitVec.ofNat 64 fg.2))
  readF : ∀ fg ∈ terms, Covers [⟨s.gpr bf+BitVec.ofNat 64 fg.1, 512⟩] (s.rd++s.wr)
  readG : ∀ fg ∈ terms, Covers [slotRegion (s.gpr .x27+BitVec.ofNat 64 fg.2)] (s.rd++s.wr)
  write : Covers [slotRegion p] s.wr
  tableApart : (slotRegion p).Disjoint ⟨t,512⟩
  tableRead : Covers [⟨t,512⟩] (s.rd++s.wr)
  table : GammaArtifact s.mem t

theorem ReadyWB.data {s : State} {bf : Reg} {p t : Addr} {terms : List (Nat × Nat)}
    {F G : (Nat × Nat) → Poly} (h : ReadyWB s bf p t terms F G) : LoopDataW s bf .x27 p t terms F G := by
  refine ⟨h.count, fun fg hf => ⟨h.base, by decide, h.offF fg hf, h.offG fg hf, polyIsS_of (h.inputF fg hf),
    h.inputG fg hf, fun o ho => ?_, fun o ho => ?_⟩, ?_, ?_, ?_, h.tableApart.sub_left (half_sub p), ?_, h.table⟩
  · exact h.readF fg hf _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [ho]) (by decide)))
  · exact h.readG fg hf _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [ho]) (by decide)))
  · intro fg hf; exact (h.apartF fg hf).sub_left (half_sub p)
  · intro fg hf; exact ((h.apartG fg hf).sub_left (half_sub p)).sub_right (half_sub _)
  · intro o ho
    exact h.write _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [ho]) (by decide)))
  · intro o ho
    exact h.tableRead _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [ho]) (by decide)))

end VG.Proof.MlKem.AArch64.DotW

end

/-!
# Sums of polynomials stored with 16 bits, on AArch64

`addW` adds the polynomial at `x1` to the one at `x0`, coefficient by coefficient without a reduction: the
bounds add up (`addW_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.AddSubW

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.Rc4.AArch64
open VG.Impl.MlKem.AArch64.AddSubW
open VG.Proof.MlKem.AArch64.DotW (HRep hrep_coeffs UpTo polyIsS_frame512)
open VG.Proof.MlKem.AArch64.Ntt16 (Rep)

/-- Code that writes none of `preservedV` keeps their low halves. -/
theorem WP.vcs {c : Prog isa} {s : State} {Q : State → Prop}
    (hc : (instrs c).all (fun i => preservedV.all fun r => !vclobbers i r) = true)
    (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 := by
  obtain ⟨t, s', he, hq⟩ := h
  refine ⟨t, s', he, hq, fun r hr => ?_⟩
  rw [Exec.vec (r := r) (fun i hi => ?_) he]
  have := List.all_eq_true.mp hc i hi
  have := List.all_eq_true.mp this r hr
  simpa using this

/-- What `addW` needs of the state `s₀` it starts in: the polynomials at `x0`, which it can write, and at `x1`,
apart, whose coefficients' sums fit 16 bits. -/
structure AddData (s₀ : State) (F G : Poly) (l h l' h' : Int) : Prop where
  rf : ∀ j, j + 16 ≤ 512 → InRegions s₀.wr (s₀.gpr .x0 + BitVec.ofNat 64 j) 16
  rg : ∀ j, j + 16 ≤ 512 → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .x1 + BitVec.ofNat 64 j) 16
  apart : (⟨s₀.gpr .x0, 512⟩ : Region).Disjoint ⟨s₀.gpr .x1, 512⟩
  f : PolyIsS l h s₀.mem (s₀.gpr .x0) F
  g : PolyIsS l' h' s₀.mem (s₀.gpr .x1) G
  lo : -32768 ≤ l + l'
  hi : h + h' < 32768

/-- The registers `addW` writes. -/
abbrev addClob : List Reg := [.x0, .x1, .x11]

/-- After `k` iterations. -/
structure AddInv (s₀ : State) (F G : Poly) (l h l' h' : Int) (k : Nat) (s : State) : Prop where
  gpr : ∀ r, r ∉ addClob → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  x0 : s.gpr .x0 = s₀.gpr .x0 + BitVec.ofNat 64 (32 * k)
  x1 : s.gpr .x1 = s₀.gpr .x1 + BitVec.ofNat 64 (32 * k)
  count : (s.gpr .x11).toNat = 16 - k
  done : UpTo (l + l') (h + h') s.mem (s₀.gpr .x0) (add F G) (16 * k)
  left : ∀ i, 16 * k ≤ i → i < 256 → Rep (coeffAtW 16 s.mem (s₀.gpr .x0) i) F[i]! l h
  frame : Frame [⟨s₀.gpr .x0, 512⟩] s₀.mem s.mem

theorem add_lanes {x y : BitVec 128} {F G : Poly} {j : Nat} {l h l' h' : Int} (hj : j + 8 ≤ 256)
    (hx : HRep x (fun e => F[j + e]!) l h) (hy : HRep y (fun e => G[j + e]!) l' h') (hl : -32768 ≤ l + l')
    (hh : h + h' < 32768) :
    HRep (VArr.h8.map2 (fun _ a b => a + b) x y) (fun e => (add F G)[j + e]!) (l + l') (h + h') := fun e he => by
  rw [Ntt16.vhalf_map2 _ _ _ he]
  dsimp only
  rw [add_get _ _ (show j + e < 256 by omega_using [hj, he])]
  exact (hx e he).add (hy e he) hl hh

theorem add_step {s₀ : State} {F G : Poly} {l h l' h' : Int} (hd : AddData s₀ F G l h l' h') {k : Nat} (hk : k < 16)
    {s : State} (i : AddInv s₀ F G l h l' h' k s) :
    WP isa (.block addBodyW) s fun s' => AddInv s₀ F G l h l' h' (k + 1) s' ∧ ((s'.gpr .x11).toNat ≠ 0 ↔ k + 1 ≠ 16) := by
  simp only [addBodyW]
  have b0 : ∀ o, o + 16 ≤ 512 → InRegions s.wr (s₀.gpr .x0 + BitVec.ofNat 64 o) 16 := by rw [i.wr]; exact hd.rf
  have b1 : ∀ o, o + 16 ≤ 512 → InRegions (s.rd ++ s.wr) (s₀.gpr .x1 + BitVec.ofNat 64 o) 16 := by
    rw [i.rd, i.wr]; exact hd.rg
  have a0 : ∀ p : Addr, p + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (2 * (16 * k)) := fun p => by
    rw [ptr_add]; congr 2; omega_using []
  have a1 : ∀ p : Addr, p + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 16 = p + BitVec.ofNat 64 (2 * (16 * k + 8)) :=
    fun p => by rw [ptr_add]; congr 2; omega_using []
  refine wp_ldrq (by decide) (by rw [i.x0, a0]) (in_rd_wr (b0 _ (by omega_using [hk]))) fun s₁ h₁ => ?_
  refine wp_ldrq (by decide) (by rw [h₁.gpr, i.x0, a1])
    (by rw [h₁.rd, h₁.wr]; exact in_rd_wr (b0 _ (by omega_using [hk]))) fun s₂ h₂ => ?_
  refine wp_ldrq (by decide) (by rw [h₂.gpr, h₁.gpr, i.x1, a0])
    (by rw [h₂.rd, h₂.wr, h₁.rd, h₁.wr]; exact b1 _ (by omega_using [hk])) fun s₃ h₃ => ?_
  refine wp_ldrq (by decide) (by rw [h₃.gpr, h₂.gpr, h₁.gpr, i.x1, a1])
    (by rw [h₃.rd, h₃.wr, h₂.rd, h₂.wr, h₁.rd, h₁.wr]; exact b1 _ (by omega_using [hk])) fun s₄ h₄ => ?_
  refine wp_vop (d := .v0) rfl fun s₅ h₅ => wp_vop (d := .v1) rfl fun s₆ h₆ => ?_
  have C := ((((h₁.chg.trans h₂.chg).trans h₃.chg).trans h₄.chg).trans h₅.chg).trans h₆.chg
  have lf : ∀ {j : Nat}, 16 * k ≤ j → j + 8 ≤ 256 →
      HRep (s.mem.read (s₀.gpr .x0 + BitVec.ofNat 64 (2 * j)) 16) (fun e => F[j + e]!) l h := fun {j} hj hj' e he => by
    rw [show vhalf (s.mem.read (s₀.gpr .x0 + BitVec.ofNat 64 (2 * j)) 16) e = coeffAtW 16 s.mem (s₀.gpr .x0) (j + e) from
      BitVec.eq_of_toNat_eq (vhalf_read_coeff _ _ j he)]
    exact i.left _ (by omega_using [hj]) (by omega_using [hj', he])
  have hg := polyIsS_frame512 i.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.apart.symm) hd.g
  have w0 : HRep (s₆.v .v0) (fun e => (add F G)[16 * k + e]!) (l + l') (h + h') := by
    rw [h₆.get .v0, h₅.v, h₄.get .v0, h₄.get .v2, h₃.get .v0, h₃.v, h₂.get .v0, h₂.mem, h₁.v, h₁.mem]
    exact add_lanes (by omega_using [hk]) (lf (Nat.le_refl _) (by omega_using [hk])) (hrep_coeffs hg (by omega_using [hk])) hd.lo hd.hi
  have w1 : HRep (s₆.v .v1) (fun e => (add F G)[16 * k + 8 + e]!) (l + l') (h + h') := by
    rw [h₆.v, h₅.get .v1, h₅.get .v3, h₄.get .v1, h₄.v, h₃.get .v1, h₃.mem, h₂.v, h₂.mem, h₁.mem]
    exact add_lanes (by omega_using [hk]) (lf (by omega_using []) (by omega_using [hk])) (hrep_coeffs hg (by omega_using [hk])) hd.lo hd.hi
  refine wp_strq (by decide) (by rw [C.gpr, i.x0, a0]) (by rw [C.wr]; exact b0 _ (by omega_using [hk])) fun s₇ h₇ => ?_
  refine wp_strq (by decide) (by rw [h₇.gpr, C.gpr, i.x0, a1]) (by rw [h₇.wr, C.wr]; exact b0 _ (by omega_using [hk]))
    fun s₈ h₈ => ?_
  refine wp_addImm (by decide) fun s₉ h₉ e₉ => wp_addImm (by decide) fun s₁₀ h₁₀ e₁₀ =>
    wp_subImm (by decide) fun s' h' e' => wp_nil ?_
  have K := (h₉.trans h₁₀).trans h'
  have g8 : s₈.gpr = s.gpr := by rw [h₈.gpr, h₇.gpr, C.gpr]
  have v11 : (s'.gpr .x11).toNat = 16 - (k + 1) := by
    rw [e', h₁₀.get .x11, h₉.get .x11, g8, toNat_sub_n (by rw [i.count]; simp only [BitVec.toNat_ofNat]; omega_using [hk]), i.count]
    simp only [BitVec.toNat_ofNat]; omega_using []
  have mm : s'.mem = (s.mem.write (s₀.gpr .x0 + BitVec.ofNat 64 (2 * (16 * k))) 16 (s₆.v .v0)).write
      (s₀.gpr .x0 + BitVec.ofNat 64 (2 * (16 * k + 8))) 16 (s₆.v .v1) := by
    rw [K.mem, h₈.mem, h₇.mem, h₇.v, C.mem]
  refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, v11, ?_, fun j hj hj' => ?_, ?_⟩, by rw [v11]; omega_using [hk]⟩
  · rw [K.gpr r (by simpa using hr), g8, i.gpr r hr]
  · rw [K.rd, h₈.rd, h₇.rd, C.rd, i.rd]
  · rw [K.wr, h₈.wr, h₇.wr, C.wr, i.wr]
  · rw [K.sp, h₈.sp, h₇.sp, C.sp, i.sp]
  · rw [h'.get .x0, h₁₀.get .x0, e₉, g8, i.x0, ptr_add]; rfl
  · rw [h'.get .x1, e₁₀, h₉.get .x1, g8, i.x1, ptr_add]; rfl
  · rw [mm]
    exact (i.done.write16 (by omega_using [hk]) w0).write16 (by omega_using [hk]) w1
  · rw [mm, coeffAtW16_write _ _ (by omega_using [hk]) hj', ite_eq_right (by omega_using [hj]),
      coeffAtW16_write _ _ (by omega_using [hk]) hj', ite_eq_right (by omega_using [hj])]
    exact i.left j (by omega_using [hj]) hj'
  · rw [mm]
    exact (i.frame.write (List.mem_singleton_self _) _ (contains_off (by omega_using [hk]) (by decide))).write
      (List.mem_singleton_self _) _ (contains_off (by omega_using [hk]) (by decide))

theorem addW_ok {s : State} {F G : Poly} {l h l' h' : Int} (hd : AddData s F G l h l' h') :
    WP isa addW s fun s' => Keep addClob s s' ∧ Frame [⟨s.gpr .x0, 512⟩] s.mem s'.mem ∧
      PolyIsS (l + l') (h + h') s'.mem (s.gpr .x0) (add F G) := by
  refine WP.mono (WP.vcs (by decide +kernel) (WP.seq (WP.mono (show WP isa (.block [.movz .x .x11 16 0]) s
      (AddInv s F G l h l' h' 0) from wp_movz fun s₁ h₁ e₁ => wp_nil
        ⟨fun r hr => h₁.gpr r fun h => hr (by rw [List.mem_singleton.1 h]; decide), h₁.rd, h₁.wr, h₁.sp,
          by rw [h₁.get .x0]; exact (BitVec.add_zero _).symm, by rw [h₁.get .x1]; exact (BitVec.add_zero _).symm,
          by rw [e₁]; rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ hi => by rw [h₁.mem]; exact hd.f i hi,
          by rw [h₁.mem]; exact Frame.refl _ _⟩) fun s₁ h₁ =>
    count_loop (by decide) (AddInv s F G l h l' h') (fun k hk t ht => add_step hd hk ht) h₁)))
    fun s' ⟨i, vcs⟩ => ⟨⟨i.gpr, i.rd, i.wr, i.sp, vcs⟩, i.frame, i.done⟩

end VG.Proof.MlKem.AArch64.AddSubW

end

/-! # Fused accumulators compute the existing K-PKE dot product -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Optimized
open VG VG.Spec.MlKem VG.Proof.MlKem

theorem polySum_dotK (offsets : Nat → Nat × Nat) (F G : (Nat × Nat) → Poly)
    (a b : Nat → Poly) {k : Nat}
    (hf : ∀ j<k, F (offsets j)=a j) (hg : ∀ j<k, G (offsets j)=b j) :
    Dot.polySum ((List.range k).map offsets) F G = KPke.dotK a b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrec := ih (fun j hj => hf j (by omega_using [hj])) (fun j hj => hg j (by omega_using [hj]))
    unfold Dot.polySum at *
    rw [List.range_succ,List.map_append,List.foldl_append,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil,hrec,hf k (by omega_using []),hg k (by omega_using [])]
    exact (KPke.foldK_succ zero_add_poly (fun j => multiplyNTTs (a j) (b j)) k).symm

end VG.Proof.MlKem.AArch64.Optimized
