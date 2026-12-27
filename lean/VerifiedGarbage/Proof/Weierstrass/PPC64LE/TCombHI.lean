module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombI
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb's `[k]G` with the addition inlined, on PPC64LE

`combHI` (`Impl/Weierstrass/PPC64LE/TCombHI.lean`), for coordinates of more
than 6 words, on the ladder's layout (`LayoutI`), over the bits of `B` at
`hb`: the digit and sign of comb `c` in round `i` (`hdigit_ok`,
`hsignMask_ok`), its signed entry selected to the ladder's `T`
(`hentryI_ok`: the point `[hDig]P` of `Proof/Weierstrass/Hamburg.lean`), and the
shape of the additions inlined by the curve's form (`formSI_b3`).
-/

-- separate module: the signed comb of the curves of more than 6 words, which each one's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombHI

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The configuration, and what the additions keep -/

/-- The side conditions of a signed comb with the addition inlined, of `J`
combs of `w` teeth `st` apart, over the `w st J` bits of `B` at `hb`, from
the point `P`, with `b` at `bAt` for `a = -3`, but the table's facts
(`HConfigI`). -/
structure HConfigIR (K : TCombCfg) (C : Curve) (st hb bAt : Nat) : Prop where
  layout : LayoutI K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : ModOk K.L.M.n C.p
  odd : C.p % 2 = 1
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  J15 : K.J < 2 ^ 15
  ws15 : K.w * st < 2 ^ 15
  bitsEnd : hb + K.w * st * K.J ≤ 8192
  bitsApart : ∀ r ∈ ladWx K.L, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  row : 16 * K.L.M.n * K.H < 2 ^ 15
  n18 : K.L.M.n ≤ 18
  /-- `b`'s slot for `a = -3` (`bAt`): in the field arithmetic's slots, apart
  from the ladder's, from what it writes, from zero and from the bits. -/
  bLe : bAt + 8 * K.L.M.n ≤ own K.L.M.n
  bMo : bAt + 8 * K.L.M.n ≤ K.L.M.mo ∨ K.L.M.mo + 8 * K.L.M.n ≤ bAt
  bTmp : bAt + 8 * K.L.M.n ≤ K.L.M.tmp ∨ K.L.M.tmp + 8 * K.L.M.n ≤ bAt
  bSlots : ∀ x ∈ ladSlots K.L, bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt
  bW : ∀ w ∈ ladWx K.L, bAt + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ bAt
  bZero : bAt + 8 * K.L.M.n ≤ K.zero ∨ K.zero + 8 * K.L.M.n ≤ bAt
  bBits : hb + K.w * st * K.J ≤ bAt ∨ bAt + 8 * K.L.M.n ≤ hb

/-- `HConfigIR` of a comb of at least two combs, of rounds `st`, whose table
`tbl` is Hamburg's from `P`. -/
structure HConfigI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb bAt : Nat) :
    Prop extends HConfigIR K C st hb bAt where
  hamb : HambOk C P K.J K.w st tbl
  st1 : 1 ≤ st
  J2 : 2 ≤ K.J

/-- What every addition keeps: the working space, the table, zero, the bits of
`B`, the ladder's `a`, and the curve's form's `b` or `3b` (`CombForm.b3`) in its
slot (in Montgomery's form). -/
structure HInputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb N bAt : Nat)
    (s : State) : Prop where
  wsr : WsReg s base
  table : TableMem s T (tableWords K C tbl)
  symbol : s.syms K.tsym = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ q < N, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0
  coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p
  coeffB : wordsVal s.mem base (K.formSI (CombForm.ofA C.p C.a) bAt).b3 K.L.M.n =
    (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p

/-- `HInputsI` for the comb's `w st J` bits. -/
abbrev HCurveInputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (s : State) : Prop :=
  HInputsI K C tbl base T B hb (K.w * st * K.J) bAt s

/-- The side conditions of the signed comb's entries (`hentryE_ok`):
`HConfigI` but `b`'s slot. -/
structure HConfigE (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb : Nat) :
    Prop where
  layout : LayoutI K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : ModOk K.L.M.n C.p
  odd : C.p % 2 = 1
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  hamb : HambOk C P K.J K.w st tbl
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  st1 : 1 ≤ st
  J2 : 2 ≤ K.J
  J15 : K.J < 2 ^ 15
  ws15 : K.w * st < 2 ^ 15
  bitsEnd : hb + K.w * st * K.J ≤ 8192
  bitsApart : ∀ r ∈ ladWx K.L, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  row : 16 * K.L.M.n * K.H < 2 ^ 15
  n18 : K.L.M.n ≤ 18

theorem HConfigI.toE {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) : HConfigE K C P tbl st hb :=
  ⟨h.layout, h.fieldK, h.fieldM, h.modulus, h.odd, h.unit, h.hamb, h.one_lt, h.one, h.w2, h.w9, h.st1, h.J2,
    h.J15, h.ws15, h.bitsEnd, h.bitsApart, h.row, h.n18⟩

/-- What the entries need kept: `HInputsI` but the curve's coefficients. -/
structure HInputsE (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb N : Nat)
    (s : State) : Prop where
  wsr : WsReg s base
  table : TableMem s T (tableWords K C tbl)
  symbol : s.syms K.tsym = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ q < N, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0

/-- `HInputsE` for the comb's `w st J` bits. -/
abbrev HCurveInputsE (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s : State) : Prop :=
  HInputsE K C tbl base T B hb (K.w * st * K.J) s

theorem HInputsI.toE {K : TCombCfg} {C : Curve} {tbl : List (List (Nat × Nat))} {base T : Addr} {B hb N bAt : Nat}
    {s : State} (i : HInputsI K C tbl base T B hb N bAt s) : HInputsE K C tbl base T B hb N s :=
  ⟨i.wsr, i.table, i.symbol, i.zero, i.bits⟩

/-! ### The form's slots -/

theorem formSI_b3 (K : TCombCfg) (f : CombForm) (bAt : Nat) :
    (K.formSI f bAt).b3 = bAt ∨ (K.formSI f bAt).b3 = K.L.S.b3 := by
  cases f
  · exact .inr rfl
  · exact .inl rfl
  · exact .inr rfl

/-- The slots `Sl` and one more, `b`, apart from them. -/
theorem lay_cons {M : VG.Impl.Mont.Mod} {size : Nat} {Sl : Nat → Prop} (h : Lay M size Sl) {b : Nat}
    (hle : b + 8 * M.n ≤ size) (hS : ∀ y, Sl y → b + 8 * M.n ≤ y ∨ y + 8 * M.n ≤ b)
    (hmo : b + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ b) (htmp : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) :
    Lay M size (fun x => x = b ∨ Sl x) where
  le x hx := by
    rcases hx with rfl | hx
    · exact hle
    · exact h.le x hx
  apart x y hx hy hxy := by
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hS y hy
    · exact (hS x hx).symm
    · exact h.apart x y hx hy hxy
  mo x hx := by
    rcases hx with rfl | hx
    · exact hmo
    · exact h.mo x hx
  tmp x hx := by
    rcases hx with rfl | hx
    · exact htmp
    · exact h.tmp x hx

/-- The slot of the form's `b` or `3b`: in the field arithmetic's slots, apart
from what the ladder writes. -/
theorem HConfigIR.formB {K : TCombCfg} {C : Curve}
    {st hb bAt : Nat} (h : HConfigIR K C st hb bAt) (f : CombForm) :
    (K.formSI f bAt).b3 + 8 * K.L.M.n ≤ own K.L.M.n ∧
      ∀ w ∈ ladWx K.L, (K.formSI f bAt).b3 + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ (K.formSI f bAt).b3 := by
  rcases formSI_b3 K f bAt with e | e <;> rw [e]
  · exact ⟨h.bLe, h.bW⟩
  · obtain ⟨-, lo, -⟩ := h.layout.nums
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨b, -⟩⟩ := lo
    exact ⟨b, h.layout.lad.apart_wx (ladR_slots K.L _ (by simp [ladR, ladRo]))
      (h.layout.lad.lay.ro _ (by simp [ladRo]))⟩

theorem HConfigIR.n1 {K : TCombCfg} {C : Curve}
    {st hb bAt : Nat} (h : HConfigIR K C st hb bAt) : 1 ≤ K.L.M.n := by
  refine Nat.pos_of_ne_zero fun e => ?_
  have := h.modulus.m_lt
  rw [e] at this
  have := h.odd
  omega_arith

theorem HConfigIR.keep {K : TCombCfg} {C : Curve} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigIR K C st hb bAt) {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HCurveInputsI K C tbl base T B hb st bAt s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (ladWx K.L) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputsI K C tbl base T B hb st bAt t := by
  obtain ⟨-, lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, ⟨z, -⟩, ⟨a, -⟩, -⟩ := lo
  obtain ho := own_lt K.L.M.n
  have nowrap := i.wsr.nowrap
  have hbE := h.bitsEnd
  obtain ⟨b, rb⟩ := h.formB (CombForm.ofA C.p C.a)
  obtain ra : ∀ w ∈ ladWx K.L, K.L.S.a + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.S.a :=
    h.layout.lad.apart_wx (ladR_slots K.L _ (by simp [ladR, ladRo])) (h.layout.lad.lay.ro _ (by simp [ladRo]))
  refine ⟨i.wsr.of_rk keep r3, i.table.unch (by rw [keep.rd, keep.wr]) mem
    (fun w hw => by have := h.layout.wx w hw; omega_using [this]) hd, by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.layout.zeroW (by omega_using [z, ho]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => by rcases h.bitsApart w hw with e | e
                                 · exact .inl (by omega_using [e, hj])
                                 · exact .inr (by omega_using [e])) (by omega_using [hbE, hj]),
      i.bits j hj]
  · rw [mem.wordsVal ra (by omega_using [a, ho]), i.coeffA]
  · rw [mem.wordsVal rb (by omega_using [b, ho]), i.coeffB]

theorem HConfigE.keep {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigE K C P tbl st hb) {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HCurveInputsE K C tbl base T B hb st s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (ladWx K.L) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputsE K C tbl base T B hb st t := by
  obtain ⟨-, lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, ⟨z, -⟩, -, -⟩ := lo
  obtain ho := own_lt K.L.M.n
  have nowrap := i.wsr.nowrap
  have hbE := h.bitsEnd
  refine ⟨i.wsr.of_rk keep r3, i.table.unch (by rw [keep.rd, keep.wr]) mem
    (fun w hw => by have := h.layout.wx w hw; omega_using [this]) hd, by rw [syms]; exact i.symbol, ?_, ?_⟩
  · rw [mem.wordsVal h.layout.zeroW (by omega_using [z, ho]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => by rcases h.bitsApart w hw with e | e
                                 · exact .inl (by omega_using [e, hj])
                                 · exact .inr (by omega_using [e])) (by omega_using [hbE, hj]),
      i.bits j hj]

/-- `-y`'s slot and the own working space are among the ladder's writes. -/
theorem _root_.VG.Proof.Weierstrass.PPC64LE.TComb.LayoutI.neg_own {K : TCombCfg} (h : LayoutI K) :
    (K.neg, 8 * K.L.M.n) ∈ ladWx K.L ∧ (own K.L.M.n, 64 * K.L.M.n) ∈ ladWx K.L := by
  refine ⟨?_, own_ladWx K.L⟩
  rw [h.negD]
  apply mem_ladWx
  mem_list

/-! ## The signed entry -/

/-- What the signed entry writes: `-y`'s slot, the own working space and the entry. -/
def entryW (K : TCombCfg) : List (Nat × Nat) :=
  [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] ++ [(K.Q.y, 8 * K.L.M.n)] ++
    [(K.Q.x, 8 * K.L.M.n), (K.Q.x + 8 * K.L.M.n, 8 * K.L.M.n), (K.Q.x + 16 * K.L.M.n, 8 * K.L.M.n)]

/-- The entry of comb `c = r31` in round `i`, signed, in the ladder's `T`:
`[hDig B w st c i]P`. -/
theorem hentryE_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigE K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputsE K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.hentry hb st i) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      Unch base (entryW K) s.mem t.mem := by
  unfold TCombCfg.hentry
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain hn1 : 1 ≤ K.L.M.n := by
    refine Nat.pos_of_ne_zero fun e => ?_
    have := h.modulus.m_lt
    rw [e] at this
    have := h.odd
    omega_arith
  obtain ⟨hown, lo, hqy, hqz, qap, -, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨⟨rx, -⟩, ⟨ry, -⟩, ⟨rz, -⟩, ⟨qx, hq4⟩, ⟨qy, -⟩, ⟨qz, -⟩, ⟨ng, -⟩, ⟨zr, hz4⟩, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, qzr, -⟩ := qap
  have nowrap := inp.wsr.nowrap
  have hbE := h.bitsEnd
  obtain hH15 : K.H + 1 ≤ 2 ^ 15 := by
    have := h.row
    have := Nat.le_mul_of_pos_left K.H (show 0 < 16 * K.L.M.n by omega_using [hn1])
    omega_arith
  refine WP.seq (WP.mono_syms (hdigit_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc hbE gc inp.bits)
    fun u ⟨gu, ku, mu⟩ syu => ?_)
  obtain iu : HCurveInputsE K C tbl base T B hb st u :=
    h.keep inp hd (ku.rk (rs' := fnClob)) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTable_ok K (a := hIdx B K.w st c i + 1) iu.wsr hq4 hz4
    (by omega_using [hown, qx, hqz, qz]) (by omega_using [hown, zr]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero hn1 h.n18 hH15 h.row
    (by omega_using [hidx, hHd]) gu (by rw [ku.g]; exact gc) iu.table iu.symbol h.hamb.len h.hamb.lenH hc
    (by have := h.J15; omega_using [this]) hp hfit hd)
    fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ov3 := unch_three ov.unch
  obtain ouv : Unch base (ladWx K.L) u.mem v.mem :=
    ov3.cover fun w hw => h.layout.entry_cover w (List.mem_append_right _ hw)
  obtain iv : HCurveInputsE K C tbl base T B hb st v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.unch.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega_using [qx'])
      (by omega_using [hown, lowx]), mu]
  obtain ⟨mn, mo⟩ := h.layout.neg_own
  obtain an := h.bitsApart _ mn
  obtain ao := h.bitsApart _ mo
  dsimp only at an ao
  obtain mask : ∀ a, Rk fnClob v a → Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMask hb st i)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] a b ∧
          b.mem = a.mem := by
    intro a ka ma
    obtain wa := iv.wsr.of_rk ka
    refine WP.mono (hsignMask_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      hbE (by rw [ka.g, kv.g, ku.g]; exact gc) fun q hq => ?_)
      fun t ⟨v', k', m'⟩ => ⟨v', k'.mono (by decide), m'⟩
    rw [ma.byte (fun w hw' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · rcases an with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])
        · rcases ao with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negateI_ok K (hTop B K.w st c i = true) h.layout iv.wsr h.fieldM h.fieldK h.modulus iv.zero ylt
    mask) fun t ⟨kt, ot, rt, xt, yt, zt⟩ => ?_
  refine ⟨((ku.rk (rs' := fnClob)).trans ((kv.mono (by decide)).trans kt)), ?_,
    fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_, ?_⟩
  · have ou : Unch base (ladWx K.L) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans (ot.cover fun w hw => h.layout.entry_cover w
      (List.mem_append_left _ hw)))).cover fun w hw' => ⟨w, by
        simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [xt, yt, zt, xv, zv]
    refine ⟨Nat.mod_lt _ hp, ?_, h.one_lt⟩
    split
    · exact ylt
    · exact Nat.mod_lt _ hp
  · obtain hR : Rep C (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.x K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.y K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.z K.L.M.n))
        (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hDig_pt h.hamb (by have := h.w2; omega_using [this]) hc]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = _
    rw [zt, zv]
    exact h.one
  · rw [← mu]
    refine (ov3.trans ot).cover fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [entryW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h) | (h | h) | h <;> simp only [h, true_or, or_true]

/-- `hentryE_ok` for round `i` from `r30 = i + 1` (`hentry30`, `hb ≥ 1`): the entry of comb
`c = r31` in round `i`, signed, in the ladder's `T`: `[hDig B w st c i]P`. -/
theorem hentryER_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigE K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputsE K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c) (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1)) (hb1 : 1 ≤ hb)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.hentry30 hb st) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      Unch base (entryW K) s.mem t.mem := by
  unfold TCombCfg.hentry30
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain hn1 : 1 ≤ K.L.M.n := by
    refine Nat.pos_of_ne_zero fun e => ?_
    have := h.modulus.m_lt
    rw [e] at this
    have := h.odd
    omega_arith
  obtain ⟨hown, lo, hqy, hqz, qap, -, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨⟨rx, -⟩, ⟨ry, -⟩, ⟨rz, -⟩, ⟨qx, hq4⟩, ⟨qy, -⟩, ⟨qz, -⟩, ⟨ng, -⟩, ⟨zr, hz4⟩, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, qzr, -⟩ := qap
  have nowrap := inp.wsr.nowrap
  have hbE := h.bitsEnd
  obtain hH15 : K.H + 1 ≤ 2 ^ 15 := by
    have := h.row
    have := Nat.le_mul_of_pos_left K.H (show 0 < 16 * K.L.M.n by omega_using [hn1])
    omega_arith
  refine WP.seq (WP.mono_syms (hdigitR_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc hbE hb1 gc g30 inp.bits)
    fun u ⟨gu, ku, mu⟩ syu => ?_)
  obtain iu : HCurveInputsE K C tbl base T B hb st u :=
    h.keep inp hd (ku.rk (rs' := fnClob)) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTable_ok K (a := hIdx B K.w st c i + 1) iu.wsr hq4 hz4
    (by omega_using [hown, qx, hqz, qz]) (by omega_using [hown, zr]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero hn1 h.n18 hH15 h.row
    (by omega_using [hidx, hHd]) gu (by rw [ku.g]; exact gc) iu.table iu.symbol h.hamb.len h.hamb.lenH hc
    (by have := h.J15; omega_using [this]) hp hfit hd)
    fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ov3 := unch_three ov.unch
  obtain ouv : Unch base (ladWx K.L) u.mem v.mem :=
    ov3.cover fun w hw => h.layout.entry_cover w (List.mem_append_right _ hw)
  obtain iv : HCurveInputsE K C tbl base T B hb st v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.unch.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega_using [qx'])
      (by omega_using [hown, lowx]), mu]
  obtain ⟨mn, mo⟩ := h.layout.neg_own
  obtain an := h.bitsApart _ mn
  obtain ao := h.bitsApart _ mo
  dsimp only at an ao
  obtain mask : ∀ a, Rk fnClob v a → Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMaskR hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] a b ∧
          b.mem = a.mem := by
    intro a ka ma
    obtain wa := iv.wsr.of_rk ka
    refine WP.mono (hsignMaskR_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      hbE hb1 (by rw [ka.g, kv.g, ku.g]; exact gc) (by rw [ka.g, kv.g, ku.g]; exact g30) fun q hq => ?_)
      fun t ⟨v', k', m'⟩ => ⟨v', k'.mono (by decide), m'⟩
    rw [ma.byte (fun w hw' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · rcases an with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])
        · rcases ao with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negateI_ok K (hTop B K.w st c i = true) h.layout iv.wsr h.fieldM h.fieldK h.modulus iv.zero ylt
    mask) fun t ⟨kt, ot, rt, xt, yt, zt⟩ => ?_
  refine ⟨((ku.rk (rs' := fnClob)).trans ((kv.mono (by decide)).trans kt)), ?_,
    fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_, ?_⟩
  · have ou : Unch base (ladWx K.L) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans (ot.cover fun w hw => h.layout.entry_cover w
      (List.mem_append_left _ hw)))).cover fun w hw' => ⟨w, by
        simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [xt, yt, zt, xv, zv]
    refine ⟨Nat.mod_lt _ hp, ?_, h.one_lt⟩
    split
    · exact ylt
    · exact Nat.mod_lt _ hp
  · obtain hR : Rep C (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.x K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.y K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.z K.L.M.n))
        (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hDig_pt h.hamb (by have := h.w2; omega_using [this]) hc]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = _
    rw [zt, zv]
    exact h.one
  · rw [← mu]
    refine (ov3.trans ot).cover fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [entryW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h) | (h | h) | h <;> simp only [h, true_or, or_true]

/-- `hentryE_ok` under `HConfigI`. -/
theorem hentryI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputsI K C tbl base T B hb st bAt s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.hentry hb st i) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 :=
  WP.mono (hentryE_ok K h.toE hC inp.toE hi hc gc hd) fun _ ⟨a, b, c, d, e, f, _⟩ => ⟨a, b, c, d, e, f⟩

/-! ## The rounds -/

/-- The slots of `R` and the entry's, from the layout: aligned, in the
working space and apart. -/
theorem _root_.VG.Proof.Weierstrass.PPC64LE.TComb.LayoutI.rq {K : TCombCfg} (h : LayoutI K) :
    (∀ d ∈ [K.Q.x, K.Q.y, K.Q.z, K.L.R.x, K.L.R.y, K.L.R.z], d % 4 = 0) ∧
    (∀ d ∈ [K.Q.x, K.Q.y, K.Q.z, K.L.R.x, K.L.R.y, K.L.R.z], d + 8 * K.L.M.n ≤ 8192) ∧
    (K.L.R.x + 8 * K.L.M.n ≤ K.L.R.y ∨ K.L.R.y + 8 * K.L.M.n ≤ K.L.R.x) ∧
    (K.L.R.x + 8 * K.L.M.n ≤ K.L.R.z ∨ K.L.R.z + 8 * K.L.M.n ≤ K.L.R.x) ∧
    (K.L.R.y + 8 * K.L.M.n ≤ K.L.R.z ∨ K.L.R.z + 8 * K.L.M.n ≤ K.L.R.y) ∧
    (K.Q.x + 8 * K.L.M.n ≤ K.Q.y ∨ K.Q.y + 8 * K.L.M.n ≤ K.Q.x) ∧
    (K.Q.x + 8 * K.L.M.n ≤ K.Q.z ∨ K.Q.z + 8 * K.L.M.n ≤ K.Q.x) ∧
    (K.Q.y + 8 * K.L.M.n ≤ K.Q.z ∨ K.Q.z + 8 * K.L.M.n ≤ K.Q.y) ∧
    (∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ e ∈ [K.Q.x, K.Q.y, K.Q.z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d) := by
  obtain ⟨hown, lo, hqy, hqz, qap, -, -⟩ := h.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨⟨rx, rx4⟩, ⟨ry, ry4⟩, ⟨rz, rz4⟩, ⟨qx, qx4⟩, ⟨qy, qy4⟩, ⟨qz, qz4⟩, -, -, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, -, -⟩ := qap
  obtain hn := h.lad.lay.rne
  obtain hp : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ y ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ≠ y →
      x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x := fun x hx y hy hne =>
    h.lad.lay.lay.apart x y (ladPts_slots K.L x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      (ladPts_slots K.L y (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; rcases hy with h | h | h <;> simp [h])) hne
  obtain ⟨rxy, rxz, ryz⟩ := hn
  refine ⟨?_, ?_, hp _ (by simp) _ (by simp) rxy, hp _ (by simp) _ (by simp) rxz, hp _ (by simp) _ (by simp) ryz,
    by omega_using [hqy], by omega_using [hqz], by omega_using [hqy, hqz], ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨qx4, qy4, qz4, rx4, ry4, rz4⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [hown, rx, ry, rz, qx, qy, qz]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [hqy, hqz, qrx, qry, qrz]

theorem formSI_b3_ne (K : TCombCfg) {f : CombForm} (hf : f ≠ .m3) (bAt b : Nat) :
    (K.formSI f bAt).b3 = K.L.S.b3 ∧ f.b3 b = 3 * b := by
  cases f
  · exact ⟨rfl, rfl⟩
  · exact absurd rfl hf
  · exact ⟨rfl, rfl⟩

end VG.Proof.Weierstrass.PPC64LE.TCombHI
