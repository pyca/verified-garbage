module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Reduce
public import VerifiedGarbage.Proof.MlKem.NttLayer
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Reduce
meta import VerifiedGarbage.Proof.MlKem.NttLayer
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
public import VerifiedGarbage.Proof.MlKem.PPC64LE.NttVBfly
import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms

/-!
# ML-KEM on PPC64LE: `vg_mlkem_ntt`

The vector NTT (`Impl/MlKem/PPC64LE/Ntt.lean`): the table of `ζ` and `ζ'`
from a table of constants (`exec_zload`, `zv_words`) and the constant vectors built (`vconsts_ok`,
`setup_ok`); then the six layers with `len ≥ 4` as three nested loops of
`nttLayer`, `nttBlock` and `nttBlockN` (`Proof/MlKem/Ntt.lean`), with an
invariant each (`LInv`, `BInv`, `FInv`) saying which polynomial `f` holds,
four butterflies a step (`fstep`, from `VBfly.body_ok` and
`VBfly.group_poly`); then the last layer, `len = 2`, two blocks a step
(`PInv`, `pstep`). Layer `ℓ` has `len = 128 / 2^ℓ` and `2^ℓ` blocks. The
inverse NTT (`Proof/MlKem/PPC64LE/NttInv.lean`) shares the setup
(`vsetup_ok`) and what every loop keeps (`VEnv`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Ntt

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem

/-! ## Loops -/

section
variable (s₀ : State)

abbrev F : Addr := s₀.gpr .r3
abbrev S : Addr := s₀.gpr .r4
abbrev P : Poly := polyAt s₀.mem (F s₀)

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = []
  wr : s₀.wr = [polyRegion (F s₀), polyRegion (S s₀)]
  disj : (polyRegion (F s₀)).Disjoint (polyRegion (S s₀))
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitS : (S s₀).toNat + 1024 ≤ 2 ^ 64
  red : Reduced s₀.mem (F s₀)

theorem sub_low (p : Addr) {k L : Nat} (h : k ≤ L) : Region.Sub ⟨p, k⟩ ⟨p, L⟩ := fun a ha => by
  simp only [Region.Contains] at ha ⊢; omega_arith

/-! ## The vector NTT: the table of `ζ` and `ζ'` -/

theorem ztbl_length : ztbl.length = 128 := by simp only [ztbl, List.length_map, List.length_range]

theorem ztbl_getD {i : Nat} (hi : i < 128) : ztbl.getD i 0 = zw i := by
  simp only [ztbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

/-- Entries `k` and `k + 1` of the table, as `zload` loads them. -/
def zv (k : Nat) : BitVec 128 := zw k ++ zw (k + 1)

theorem exec_zload {s : State} {k : Nat} (hs : s.gpr .r4 = s.syms zSym) (hk : k + 2 ≤ 128)
    (hb : s.gpr .r7 = BitVec.ofNat 64 (8 * k)) : exec zload s = some (s.writeV .v11 (zv k)) := by
  have ho : (s.gpr .r7).toNat = 8 * k := by
    rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk])]
  simp only [zload, reduceExec, ho, hs, ztbl_length, show 8 * k % 8 = 0 by omega_using [],
    show 8 * k / 8 = k by omega_using [], hk, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true,
    ztbl_getD (show k < 128 by omega_using [hk]), ztbl_getD (show k + 1 < 128 by omega_using [hk]), zv]

theorem zw_lo {k : Nat} (hk : k < 128) : (zw k).extractLsb' 0 32 = BitVec.ofNat 32 (zeta k).val := by
  have hz := val_lt (zeta k)
  have hp : zetaPrime (zeta k).val < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega_using [hz])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, zw, zetaTable_eq, zetas_getD hk, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_zero]
  omega_using [hz, hp]

theorem zw_hi {k : Nat} (hk : k < 128) :
    (zw k).extractLsb' 32 32 = BitVec.ofNat 32 (zetaPrime (zeta k).val) := by
  have hz := val_lt (zeta k)
  have hp : zetaPrime (zeta k).val < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega_using [hz])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, zw, zetaTable_eq, zetas_getD hk, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega_using [hz, hp]

theorem vword_append64 (x y : BitVec 64) :
    vword (x ++ y) 0 = x.extractLsb' 32 32 ∧ vword (x ++ y) 1 = x.extractLsb' 0 32 ∧
    vword (x ++ y) 2 = y.extractLsb' 32 32 ∧ vword (x ++ y) 3 = y.extractLsb' 0 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro r hr
    simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hr, decide_true, Bool.true_and]
    split <;> first | omega | exact congrArg _ (by omega_using [])

/-- The words of the entries `k` and `k + 1` of the table. -/
theorem zv_words {k : Nat} (hk : k + 1 < 128) :
    vword (zv k) 1 = BitVec.ofNat 32 (zeta k).val ∧
    vword (zv k) 0 = BitVec.ofNat 32 (zetaPrime (zeta k).val) ∧
    vword (zv k) 3 = BitVec.ofNat 32 (zeta (k + 1)).val ∧
    vword (zv k) 2 = BitVec.ofNat 32 (zetaPrime (zeta (k + 1)).val) := by
  obtain ⟨v0, v1, v2, v3⟩ := vword_append64 (zw k) (zw (k + 1))
  exact ⟨by rw [zv, v1, zw_lo (by omega_using [hk])], by rw [zv, v0, zw_hi (by omega_using [hk])],
    by rw [zv, v3, zw_lo hk], by rw [zv, v2, zw_hi hk]⟩

/-- The state `zhead` leaves: the table's address in `r4`, `r0` written. -/
structure HeadOut (s₀ t : State) : Prop where
  r4 : t.gpr .r4 = t.syms zSym
  gpr : ∀ r, r ≠ .r0 → r ≠ .r4 → t.gpr r = s₀.gpr r
  vpr : t.vpr = s₀.vpr
  mem : t.mem = s₀.mem
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sp : t.sp = s₀.sp
  lr : t.lr = s₀.lr

theorem zhead_ok (s₀ : State) : WP isa (.block zhead) s₀ (HeadOut s₀) := by
  unfold zhead
  refine WP.block_cons_iff.2 ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.2 ⟨_, exec_adrSym (d := .r4) (by decide), ?_⟩
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩
  refine ⟨?_, fun r h0 h4 => ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [State.write, ite_true]
  · simp only [State.write, h0, h4, ite_false]
  · simp only [State.write, reduceCtorEq, ite_false, ite_true]

/-! ## The vector NTT: the constants -/

theorem hi_lo (v : BitVec 128) : v.extractLsb' 64 64 ++ v.extractLsb' 0 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp only [show i < 64 by omega_arith, decide_true, Bool.true_and, Nat.zero_add]
  · simp only [show i - 64 < 64 by omega_using [hi], decide_true, Bool.true_and]
    exact congrArg v.getLsbD (by omega_arith)

/-- What `vconst` and `vconsts` change. -/
structure VC (vs : List VReg) (s s' : State) : Prop where
  v : ∀ r, r ∉ vs → s'.vpr r = s.vpr r
  g : ∀ r, r ≠ .r11 → r ≠ .r12 → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem vconst_ok {s : State} (d : VReg) (v : BitVec 128) {z : VReg} (hd : d ≠ .v15) (hdz : d ≠ z)
    (hz15 : z ≠ .v15) (hz : s.vpr z = 0) :
    WP isa (.block (vconst d v z)) s fun s' => s'.vpr d = v ∧ VC [d, .v15] s s' := by
  rw [vconst, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (const64_ok .r11 _ s) fun s₁ e₁ => ?_
  subst e₁
  refine WP.mono (const64_ok .r12 _ _) fun s₂ e₂ => ?_
  subst e₂
  refine WP.mono (pair_ok d .v15 z .r11 .r12 _ hd hdz (Ne.symm hz15) (by rw [vpr_write, vpr_write]; exact hz))
    fun s₃ ⟨h₃, hv⟩ => ⟨?_, fun r hr => ?_, fun r h11 h12 => ?_, hv.mem, hv.rd, hv.wr, hv.sp, hv.lr⟩
  · rw [h₃, RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_self, RegUpd.gpr_write_self, hi_lo]
  · rw [hv.v r hr, vpr_write, vpr_write]
  · rw [hv.gpr, RegUpd.gpr_write_of_ne _ _ h12, RegUpd.gpr_write_of_ne _ _ h11]

theorem exec_splat0 (s : State) : exec (.vop (.splatImm true .v14 0)) s = some (s.writeV .v14 0) := rfl

/-- The constant vectors the loops read. -/
structure Consts (s : State) : Prop where
  v0 : s.vpr .v0 = qVec
  v1 : s.vpr .v1 = ctlHi
  v2 : s.vpr .v2 = ctlLo
  v3 : s.vpr .v3 = ctlHi2
  v12 : s.vpr .v12 = ctlPw
  v13 : s.vpr .v13 = ctlPwp
  v14 : s.vpr .v14 = VBfly.q2Vec
  v16 : s.vpr .v16 = VBfly.q4Vec
  v17 : s.vpr .v17 = VBfly.q8Vec
  v18 : s.vpr .v18 = VBfly.q64Vec

theorem Consts.write {s : State} (h : Consts s) (r : Reg) (v : BitVec 64) : Consts (s.write r v) :=
  ⟨h.v0, h.v1, h.v2, h.v3, h.v12, h.v13, h.v14, h.v16, h.v17, h.v18⟩

/-- `Consts` survives a change of the vector registers the loops use as scratch. -/
theorem Consts.of_kept {s s' : State} (h : Consts s) (hv : ∀ r, r ≠ .v4 → r ≠ .v5 → r ≠ .v6 → r ≠ .v7 → r ≠ .v8 →
    r ≠ .v9 → r ≠ .v10 → r ≠ .v11 → r ≠ .v15 → r ≠ .v19 → s'.vpr r = s.vpr r) : Consts s' :=
  ⟨(hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v0,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v1,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v2,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v3,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v12,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v13,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v14,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v16,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v17,
   (hv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v18⟩

theorem vconsts_ok {s : State} :
    WP isa (.block vconsts) s fun s' => Consts s' ∧
      VC [.v0, .v1, .v2, .v3, .v12, .v13, .v14, .v15, .v16, .v17, .v18] s s' := by
  rw [vconsts]
  iterate 7 rw [WP.block_append_iff]
  refine WP.cons (exec_splat0 s) (wp_nil ?_)
  have z₀ : (s.writeV .v14 0).vpr .v14 = 0 := by rw [vpr_writeV]; rfl
  refine WP.mono (vconst_ok .v0 qVec (by decide) (by decide) (by decide) z₀) fun s₁ ⟨e₁, c₁⟩ => ?_
  have z₁ := (c₁.v .v14 (by decide)).trans z₀
  refine WP.mono (vconst_ok .v1 ctlHi (by decide) (by decide) (by decide) z₁) fun s₂ ⟨e₂, c₂⟩ => ?_
  have z₂ := (c₂.v .v14 (by decide)).trans z₁
  refine WP.mono (vconst_ok .v2 ctlLo (by decide) (by decide) (by decide) z₂) fun s₃ ⟨e₃, c₃⟩ => ?_
  have z₃ := (c₃.v .v14 (by decide)).trans z₂
  refine WP.mono (vconst_ok .v3 ctlHi2 (by decide) (by decide) (by decide) z₃) fun s₄ ⟨e₄, c₄⟩ => ?_
  have z₄ := (c₄.v .v14 (by decide)).trans z₃
  refine WP.mono (vconst_ok .v12 ctlPw (by decide) (by decide) (by decide) z₄) fun s₅ ⟨e₅, c₅⟩ => ?_
  have z₅ := (c₅.v .v14 (by decide)).trans z₄
  refine WP.mono (vconst_ok .v13 ctlPwp (by decide) (by decide) (by decide) z₅) fun s₆ ⟨e₆, c₆⟩ => ?_
  have q₆ : s₆.vpr .v0 = qVec := by
    rw [c₆.v _ (by decide), c₅.v _ (by decide), c₄.v _ (by decide), c₃.v _ (by decide), c₂.v _ (by decide), e₁]
  refine WP.cons (VBfly.exec_vadd _ _ _ _) (WP.cons (VBfly.exec_vadd _ _ _ _) (WP.cons (VBfly.exec_vadd _ _ _ _)
    (WP.cons (VBfly.exec_vadd _ _ _ _) (WP.cons (VBfly.exec_vadd _ _ _ _) (WP.cons (VBfly.exec_vadd _ _ _ _) (wp_nil ?_))))))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun r hr => ?_, fun r h11 h12 => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals try simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  · exact q₆
  · rw [c₆.v _ (by decide), c₅.v _ (by decide), c₄.v _ (by decide), c₃.v _ (by decide), e₂]
  · rw [c₆.v _ (by decide), c₅.v _ (by decide), c₄.v _ (by decide), e₃]
  · rw [c₆.v _ (by decide), c₅.v _ (by decide), e₄]
  · rw [c₆.v _ (by decide), e₅]
  · exact e₆
  · rw [q₆]; rfl
  · rw [q₆]; rfl
  · rw [q₆]; rfl
  · rw [q₆]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n0, n1, n2, n3, n12, n13, n14, n15, n16, n17, n18⟩ := hr
    simp only [ite_eq_right n14, ite_eq_right n16, ite_eq_right n17, ite_eq_right n18]
    rw [c₆.v _ (by simp [n13, n15]), c₅.v _ (by simp [n12, n15]), c₄.v _ (by simp [n3, n15]),
      c₃.v _ (by simp [n2, n15]), c₂.v _ (by simp [n1, n15]), c₁.v _ (by simp [n0, n15]), vpr_writeV,
      ite_eq_right n14]
  · simp only [gpr_writeV]
    rw [c₆.g r h11 h12, c₅.g r h11 h12, c₄.g r h11 h12, c₃.g r h11 h12, c₂.g r h11 h12, c₁.g r h11 h12]; rfl
  · simp only [mem_writeV]; rw [c₆.mem, c₅.mem, c₄.mem, c₃.mem, c₂.mem, c₁.mem]; rfl
  · simp only [rd_writeV]; rw [c₆.rd, c₅.rd, c₄.rd, c₃.rd, c₂.rd, c₁.rd]; rfl
  · simp only [wr_writeV]; rw [c₆.wr, c₅.wr, c₄.wr, c₃.wr, c₂.wr, c₁.wr]; rfl
  · simp only [sp_writeV]; rw [c₆.sp, c₅.sp, c₄.sp, c₃.sp, c₂.sp, c₁.sp]; rfl
  · simp only [lr_writeV]; rw [c₆.lr, c₅.lr, c₄.lr, c₃.lr, c₂.lr, c₁.lr]; rfl

/-! ## The vector NTT: what every loop keeps -/

open VG.Proof.MlKem.PPC64LE.VBfly

/-- What the setup leaves in memory `m₁`: the polynomial. -/
structure VSetup (s₀ : State) (m₁ : Mem) : Prop where
  poly : PolyIs m₁ (F s₀) (P s₀)

/-- What every loop keeps. -/
structure VEnv (s₀ : State) (m₁ : Mem) (s : State) : Prop where
  r3 : s.gpr .r3 = F s₀
  r4 : s.gpr .r4 = s.syms zSym
  kept : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  c : Consts s
  lr : s.lr = s₀.lr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [polyRegion (F s₀)] m₁ s.mem

theorem pres_ne : ∀ r ∈ preserved, r ≠ .r0 ∧ r ≠ .r5 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r9 ∧ r ≠ .r10 ∧
    r ≠ .r11 ∧ r ≠ .r12 := by decide

theorem VEnv.rowR {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {s : State} (h : VEnv s₀ m₁ s) {j : Nat}
    (hj : j + 4 ≤ 256) : InRegions (s.rd ++ s.wr) (coeffAddr (F s₀) j) 16 := by
  rw [h.rd, h.wr, hp.rd, hp.wr]; exact ⟨polyRegion (F s₀), by simp, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩

theorem VEnv.rowW {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {s : State} (h : VEnv s₀ m₁ s) {j : Nat}
    (hj : j + 4 ≤ 256) : InRegions s.wr (coeffAddr (F s₀) j) 16 := by
  rw [h.wr, hp.wr]; exact ⟨polyRegion (F s₀), by simp, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩

theorem toNat_zp (z : Zq) : (BitVec.ofNat 32 (zetaPrime z.val)).toNat = z.val * 2 ^ 32 / 3329 := by
  rw [BitVec.toNat_ofNat, zetaPrime, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by have := val_lt z; omega_using [this]))]

theorem add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem sub_nz {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = decide (a ≠ b) := by
  have := ptr_ne 0 ha hb
  rwa [show (0 : BitVec 64) = 0#64 from rfl, BitVec.zero_add, BitVec.zero_add] at this

/-! ## The vector NTT: groups of four butterflies -/

/-- After `g` groups of four butterflies of the block from `st` with the
zeta `zeta k` of the layer with `len`, from `Q`. -/
structure FInv (s₀ : State) (m₁ : Mem) (Q : Poly) (B len k st : Nat) (g : Nat) (s : State) : Prop where
  env : VEnv s₀ m₁ s
  r5 : s.gpr .r5 = BitVec.ofNat 64 (4 * (st + 4 * g))
  r6 : s.gpr .r6 = BitVec.ofNat 64 (4 * (st + 4 * g + len))
  r7 : s.gpr .r7 = BitVec.ofNat 64 (8 * (k + 1))
  r9 : s.gpr .r9 = BitVec.ofNat 64 (4 * len)
  r10 : s.gpr .r10 = BitVec.ofNat 64 (len / 4 - g)
  v4 : ∀ i < 4, vword (s.vpr .v4) i = BitVec.ofNat 32 (zeta k).val
  v5 : ∀ i < 4, vword (s.vpr .v5) i = BitVec.ofNat 32 (zetaPrime (zeta k).val)
  poly : PolyLz s.mem (F s₀) (nttBlockN Q len k st (4 * g)) (bndG B (B + 2 * 3329) len st (4 * g))

/-- A lane of a row the step loads: below `B`, as the step has not written it. -/
theorem fin_lane {m : Mem} {F : Addr} {Q : Poly} {B B' len st g : Nat} {j : Nat}
    (h : PolyLz m F Q (bndG B B' len st (4 * g)))
    (hj : st + 4 * g ≤ j ∧ j + 4 ≤ st + len ∨ st + len + 4 * g ≤ j ∧ j + 4 ≤ st + 2 * len) (hs : st + 2 * len ≤ 256)
    {i : Nat} (hi : i < 4) : (vword (swapDwords (m.read (coeffAddr F j) 16)) i).toNat < B := by
  have l := xor1_lt hi
  have := (lz_row h (j := j) (by omega_using [hj, hs]) hi).2
  rwa [bndG, ite_eq_right (by omega_using [hj, l])] at this

theorem fstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {Q : Poly} {B len k st g : Nat} (hB : B ≤ 64 * 3329)
    (hs : st + 2 * len ≤ 256) (hg : g < len / 4) {s : State} (h : FInv s₀ m₁ Q B len k st g s) :
    WP isa (.block vbflyBody) s fun s' =>
      FInv s₀ m₁ Q B len k st (g + 1) s' ∧ (s'.gpr .r10 != 0) = decide (g + 1 ≠ len / 4) := by
  have ht : 4 * g + 4 ≤ len := by omega_using [hg]
  have eA : s.gpr .r3 + s.gpr .r5 = coeffAddr (F s₀) (st + 4 * g) := by rw [h.env.r3, h.r5]
  have eB : s.gpr .r3 + s.gpr .r6 = coeffAddr (F s₀) (st + 4 * g + len) := by rw [h.env.r3, h.r6]
  refine WP.mono_syms (body_ok hB (eA ▸ h.env.rowR hp (by omega_using [hs, hg])) (eB ▸ h.env.rowR hp (by omega_using [hs, hg]))
    (eA ▸ h.env.rowW hp (by omega_using [hs, hg])) (eB ▸ h.env.rowW hp (by omega_using [hs, hg]))
    (fun i hi => by rw [eA]; exact fin_lane h.poly (Or.inl (by omega_using [ht])) hs hi)
    (fun i hi => by rw [eB]; exact fin_lane h.poly (Or.inr (by omega_using [ht])) hs hi)
    (fun i hi => by rw [h.v4 i hi, toNat_val32]; exact val_lt _)
    (fun i hi => by rw [h.v5 i hi, h.v4 i hi, toNat_zp, toNat_val32]) h.env.c.v0 h.env.c.v1 h.env.c.v14 h.env.c.v18)
    fun s' ⟨A, Bv, hA, hBv, m, r5, r6, r10, kp⟩ sy => ⟨⟨⟨?_, ?_, fun r hr => ?_,
      h.env.c.of_kept fun r _ _ n6 n7 n8 n9 n10 _ _ _ => kp.v r n6 n7 n8 n9 n10,
      kp.lr.trans h.env.lr, kp.rd.trans h.env.rd, kp.wr.trans h.env.wr, kp.sp.trans h.env.sp, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩, ?_⟩
  · rw [kp.g _ (by decide) (by decide) (by decide), h.env.r3]
  · rw [kp.g _ (by decide) (by decide) (by decide), h.env.r4, sy]
  · obtain ⟨-, n5, n6, -, -, n10, -⟩ := pres_ne r hr
    rw [kp.g r n5 n6 n10, h.env.kept r hr]
  · rw [m, eA, eB]
    exact (h.env.frame.write (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hs, hg]) (by omega_using [hs, hg]))).write
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hs, hg]) (by omega_using [hs, hg]))
  · rw [r5, h.r5, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat]; exact congrArg _ (by omega_using [])
  · rw [r6, h.r6, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat]; exact congrArg _ (by omega_using [])
  · rw [kp.g _ (by decide) (by decide) (by decide), h.r7]
  · rw [kp.g _ (by decide) (by decide) (by decide), h.r9]
  · rw [r10, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hg]
  · rw [kp.v _ (by decide) (by decide) (by decide) (by decide) (by decide), h.v4 i hi]
  · rw [kp.v _ (by decide) (by decide) (by decide) (by decide) (by decide), h.v5 i hi]
  · rw [m, eA, eB, show 4 * (g + 1) = 4 * g + 4 by omega_using []]
    exact group_lz ht hs (by omega_using [hB]) h.poly (fun p hp => by rw [hA p hp, eA, eB, h.v4 p hp])
      (fun p hp => by rw [hBv p hp, eA, eB, h.v4 p hp])
  · rw [r10, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hg]
    exact count_nz hg (by omega_using [hs])

/-! ## The vector NTT: blocks -/

theorem exec_splat1 (d n : VReg) (s : State) :
    exec (.vop (.splat true d n 1)) s = some (s.writeV d (ofVWords fun _ => vword (s.vpr n) 1)) := rfl

theorem exec_splat0' (d n : VReg) (s : State) :
    exec (.vop (.splat true d n 0)) s = some (s.writeV d (ofVWords fun _ => vword (s.vpr n) 0)) := rfl

theorem lsr4 {len : Nat} (h : 4 * len < 2 ^ 64) : BitVec.ofNat 64 (4 * len) >>> 4 = BitVec.ofNat 64 (len / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega_using [h])]
  omega_using []

/-- After `c` blocks of the layer with `len` and `nb` blocks, from `Q`. -/
structure BInv (s₀ : State) (m₁ : Mem) (Q : Poly) (B len nb : Nat) (c : Nat) (s : State) : Prop where
  env : VEnv s₀ m₁ s
  r5 : s.gpr .r5 = BitVec.ofNat 64 (4 * (2 * len * c))
  r7 : s.gpr .r7 = BitVec.ofNat 64 (8 * (nb + c))
  r9 : s.gpr .r9 = BitVec.ofNat 64 (4 * len)
  poly : PolyLz s.mem (F s₀) (nttLayerN Q len c) (bndP B (B + 2 * 3329) (2 * len * c))

theorem bstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {Q : Poly} {B len nb c : Nat} (hB : B ≤ 64 * 3329)
    (h4 : 4 ≤ len) (hl4 : len % 4 = 0) (hnb : len * nb = 128) (hc : c < nb) {s : State}
    (h : BInv s₀ m₁ Q B len nb c s) :
    WP isa vblockCode s fun s' => BInv s₀ m₁ Q B len nb (c + 1) s' ∧ (s'.gpr .r0 != 0) = decide (c + 1 ≠ nb) := by
  have hl : 0 < len := by omega_using [h4]
  have hdiv : 128 / len = nb := by rw [← hnb, Nat.mul_div_cancel_left _ hl]
  have hlc : len * (c + 1) ≤ len * nb := Nat.mul_le_mul_left _ hc
  rw [Nat.mul_add, Nat.mul_one] at hlc
  have hk : nb + c + 1 < 128 := by
    have : 4 * nb ≤ 128 := hnb ▸ Nat.mul_le_mul_right nb h4
    omega_using [hc, this]
  have hb : 2 * len * (c + 1) ≤ 256 := by
    have := Nat.mul_le_mul_left len (show c + 1 ≤ nb from hc)
    rw [Nat.mul_assoc]; omega_using [hnb, this]
  obtain ⟨z1, z0, -, -⟩ := zv_words hk
  rw [vblockCode, WP.seq_iff]
  refine WP.cons (exec_zload h.env.r4 (by omega_using [hk]) h.r7) ?_
  refine WP.cons (exec_splat1 _ _ _) (WP.cons (exec_splat0' _ _ _) ?_)
  refine WP.cons (exec_addi (by decide) (by decide)) (WP.cons exec_add ?_)
  refine WP.cons (exec_lsr_d (by decide)) (wp_nil ?_)
  rw [WP.seq_iff]
  refine wp_loop_nz (FInv s₀ m₁ (nttLayerN Q len c) B len (nb + c) (2 * len * c)) (N := len / 4) (by omega_using [h4])
    (fun g hg t ht => fstep hp hB (by omega_arith) hg ht) (fun s₂ h₂ => ?_) ?_
  · refine WP.cons (exec_addi (by decide) (by decide)) (WP.cons (exec_subi (by decide) (by decide)) (wp_nil ?_))
    have e5 : BitVec.ofNat 64 (4 * (2 * len * c + 4 * (len / 4) + len)) + BitVec.ofNat 64 0 =
        BitVec.ofNat 64 (4 * (2 * len * (c + 1))) := by
      rw [add_ofNat]; exact congrArg _ (by rw [Nat.mul_succ]; omega_arith)
    refine ⟨⟨⟨?_, ?_, fun r hr => ?_, (h₂.env.c.write _ _).write _ _, h₂.env.lr, h₂.env.rd, h₂.env.wr, h₂.env.sp,
      h₂.env.frame⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.env.r3]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.env.r4, write_syms]
    · obtain ⟨n0, n5, -⟩ := pres_ne r hr
      simp only [RegUpd.gpr_write, n0, n5, ite_false, h₂.env.kept r hr]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, h₂.r6, e5]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.r7]; exact congrArg _ (by omega_using [])
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.r9]
    · have hp2 := h₂.poly
      rw [show 4 * (len / 4) = len by omega_using [hl4]] at hp2
      rw [nttLayerN_succ, hdiv, nttBlock]
      have e2 : 2 * len * (c + 1) = 2 * len * c + len + len := by rw [Nat.mul_succ]; omega_using []
      exact hp2.mono fun i _ => by unfold bndG bndP; split <;> split <;> omega
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, h₂.r6, e5]
      rw [sub_nz (by omega_using [hb]) (by decide)]
      have e8 : 4 * (2 * len * (c + 1)) = 8 * (len * (c + 1)) := by rw [Nat.mul_assoc 2]; omega_using []
      have key : 4 * (2 * len * (c + 1)) = 1024 ↔ c + 1 = nb := by
        rw [e8]
        constructor
        · intro e; exact Nat.eq_of_mul_eq_mul_left hl (by omega_using [h4, hl4, hnb, hc, hl, hdiv, hlc, hk, hb, e5, e8, e])
        · intro e; subst e; omega_using [hnb]
      exact decide_eq_decide.mpr (not_congr key)
  · refine ⟨⟨?_, ?_, fun r hr => ?_, h.env.c.of_kept fun r n4 n5 _ _ _ _ _ n11 _ _ => by
        simp only [vpr_write, vpr_writeV, n4, n5, n11, ite_false], h.env.lr, h.env.rd, h.env.wr, h.env.sp,
      h.env.frame⟩, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simp only [RegUpd.gpr_write, gpr_writeV, reduceCtorEq, ite_false, h.env.r3]
    · simp only [RegUpd.gpr_write, gpr_writeV, reduceCtorEq, ite_false, h.env.r4, write_syms, syms_writeV]
    · obtain ⟨-, -, n6, n7, -, n10, -⟩ := pres_ne r hr
      simp only [RegUpd.gpr_write, gpr_writeV, n6, n7, n10, ite_false, h.env.kept r hr]
    · simp only [RegUpd.gpr_write, gpr_writeV, reduceCtorEq, ite_false, h.r5, Nat.mul_zero, Nat.add_zero]
    · simp only [RegUpd.gpr_write, gpr_writeV, reduceCtorEq, ite_false, ite_true, h.r5, h.r9, add_ofNat]
      exact congrArg _ (by omega_using [])
    · simp only [RegUpd.gpr_write, gpr_writeV, reduceCtorEq, ite_false, ite_true, h.r7]
      rw [add_ofNat]; exact congrArg _ (by omega_using [])
    · simp only [RegUpd.gpr_write, gpr_writeV, reduceCtorEq, ite_false, h.r9]
    · simp only [RegUpd.gpr_write, gpr_writeV, reduceCtorEq, ite_false, ite_true, h.r9, Nat.sub_zero]
      exact lsr4 (by omega_using [hnb, hlc])
    · simp only [vpr_write, vpr_writeV, reduceCtorEq, ite_false, ite_true, vword_ofVWords _ hi, z1]
    · simp only [vpr_write, vpr_writeV, reduceCtorEq, ite_false, ite_true, vword_ofVWords _ hi, z0]
    · rw [Nat.mul_zero, nttBlockN_zero]
      exact h.poly.mono fun i _ => by unfold bndG bndP; split <;> split <;> omega

/-! ## The vector NTT: layers -/

/-- What the layers' loop counters are: layer `ℓ < 6` has `len = 128 >>> ℓ`
and `2^ℓ` blocks. -/
theorem layer_facts : ∀ ℓ < 6, 4 ≤ 128 >>> ℓ ∧ (128 >>> ℓ) % 4 = 0 ∧ (128 >>> ℓ) * 2 ^ ℓ = 128 ∧ 0 < 2 ^ ℓ ∧
    2 ^ ℓ + 2 ^ ℓ = 2 ^ (ℓ + 1) ∧ 128 / (128 >>> ℓ) = 2 ^ ℓ ∧
    BitVec.ofNat 64 (4 * (128 >>> ℓ)) >>> 1 = BitVec.ofNat 64 (4 * (128 >>> (ℓ + 1))) ∧
    (BitVec.ofNat 64 (4 * (128 >>> (ℓ + 1))) - BitVec.ofNat 64 8 != 0) = decide (ℓ + 1 ≠ 6) := by
  decide

/-- After `ℓ` layers. -/
structure LInv (s₀ : State) (m₁ : Mem) (ℓ : Nat) (s : State) : Prop where
  env : VEnv s₀ m₁ s
  r7 : s.gpr .r7 = BitVec.ofNat 64 (8 * 2 ^ ℓ)
  r9 : s.gpr .r9 = BitVec.ofNat 64 (4 * (128 >>> ℓ))
  poly : PolyLz s.mem (F s₀) (nttL ℓ (P s₀)) fun _ => (2 * ℓ + 1) * 3329

theorem lstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {ℓ : Nat} (hℓ : ℓ < 6) {s : State}
    (h : LInv s₀ m₁ ℓ s) :
    WP isa vlayerCode s fun s' => LInv s₀ m₁ (ℓ + 1) s' ∧ (s'.gpr .r0 != 0) = decide (ℓ + 1 ≠ 6) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := layer_facts ℓ hℓ
  rw [vlayerCode, WP.seq_iff]
  refine WP.cons (exec_li (by decide)) (wp_nil ?_)
  rw [WP.seq_iff]
  refine wp_loop_nz (BInv s₀ m₁ (nttL ℓ (P s₀)) ((2 * ℓ + 1) * 3329) (128 >>> ℓ) (2 ^ ℓ)) f4
    (fun c hc t ht => bstep hp (by omega_using [hℓ]) f1 f2 f3 hc ht) (fun s₂ h₂ => ?_) ?_
  · refine WP.cons (exec_lsr_d (by decide)) (WP.cons (exec_subi (by decide) (by decide)) (wp_nil ?_))
    refine ⟨⟨⟨?_, ?_, fun r hr => ?_, (h₂.env.c.write _ _).write _ _, h₂.env.lr, h₂.env.rd, h₂.env.wr, h₂.env.sp,
      h₂.env.frame⟩, ?_, ?_, ?_⟩, ?_⟩
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.env.r3]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.env.r4, write_syms]
    · obtain ⟨n0, -, -, -, n9, -⟩ := pres_ne r hr
      simp only [RegUpd.gpr_write, n0, n9, ite_false, h₂.env.kept r hr]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.r7, f5]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, h₂.r9, f7]
    · rw [nttL_succ _ (by omega_arith), nttLayer, f6]
      exact h₂.poly.mono fun i _ => by unfold bndP; split <;> omega
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, h₂.r9, f7, f8]
  · refine ⟨⟨?_, ?_, fun r hr => ?_, h.env.c.write _ _, h.env.lr, h.env.rd, h.env.wr, h.env.sp, h.env.frame⟩,
      ?_, ?_, ?_, ?_⟩
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h.env.r3]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h.env.r4, write_syms]
    · obtain ⟨-, n5, -⟩ := pres_ne r hr
      simp only [RegUpd.gpr_write, n5, ite_false, h.env.kept r hr]
    · simp only [RegUpd.gpr_write, ite_true, Nat.mul_zero]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h.r7, Nat.add_zero]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h.r9]
    · rw [nttLayerN_zero]; exact h.poly.mono fun i _ => by unfold bndP; split <;> omega

/-! ## The vector NTT: the last layer, two blocks at a time -/

/-- A lane of a row not yet written: below `B`. -/
theorem pin_lane {m : Mem} {F : Addr} {Q : Poly} {B B' e j : Nat} (h : PolyLz m F Q (bndP B B' e))
    (hj : e ≤ j) (hj' : j + 4 ≤ 256) {p : Nat} (hp : p < 4) :
    (vword (swapDwords (m.read (coeffAddr F j) 16)) p).toNat < B := by
  have := (lz_row h hj' hp).2
  rwa [bndP, ite_eq_right (by omega_using [hj])] at this

/-- After `i` steps of the last layer (`len = 2`), from `nttL 6`. -/
structure PInv (s₀ : State) (m₁ : Mem) (i : Nat) (s : State) : Prop where
  env : VEnv s₀ m₁ s
  r5 : s.gpr .r5 = BitVec.ofNat 64 (32 * i)
  r7 : s.gpr .r7 = BitVec.ofNat 64 (8 * (64 + 2 * i))
  r10 : s.gpr .r10 = BitVec.ofNat 64 (32 - i)
  poly : PolyLz s.mem (F s₀) (nttLayerN (nttL 6 (P s₀)) 2 (2 * i)) (bndP (13 * 3329) 3329 (4 * (2 * i)))

theorem pstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {i : Nat} (hi : i < 32) {s : State}
    (h : PInv s₀ m₁ i s) :
    WP isa (.block vbfly2Body) s fun s' => PInv s₀ m₁ (i + 1) s' ∧ (s'.gpr .r10 != 0) = decide (i + 1 ≠ 32) := by
  have eA : s.gpr .r3 + s.gpr .r5 = coeffAddr (F s₀) (4 * (2 * i)) := by
    rw [h.env.r3, h.r5]; exact congrArg (F s₀ + ·) (congrArg _ (by omega_using []))
  have eB : s.gpr .r3 + (s.gpr .r5 + BitVec.ofNat 64 16) = coeffAddr (F s₀) (4 * (2 * i) + 4) := by
    rw [h.env.r3, h.r5, add_ofNat]; exact congrArg (F s₀ + ·) (congrArg _ (by omega_using []))
  obtain ⟨z1, z0, z3, z2⟩ := zv_words (k := 64 + 2 * i) (by omega_using [hi])
  refine WP.mono_syms (body2_ok (exec_zload h.env.r4 (by omega_using [hi]) h.r7) (eA ▸ h.env.rowR hp (by omega_using [hi]))
    (eB ▸ h.env.rowR hp (by omega_using [hi])) (eA ▸ h.env.rowW hp (by omega_using [hi])) (eB ▸ h.env.rowW hp (by omega_using [hi])) rfl rfl
    (fun j hj => by rw [eA]; exact pin_lane h.poly (j := 4 * (2 * i)) (Nat.le_refl _) (by omega_using [hi]) hj)
    (fun j hj => by rw [eB]; exact pin_lane h.poly (j := 4 * (2 * i) + 4) (by omega_using []) (by omega_using [hi]) hj)
    (by rw [z1, toNat_val32]; exact val_lt _) (by rw [z3, toNat_val32]; exact val_lt _)
    (by rw [z0, z1, toNat_zp, toNat_val32]) (by rw [z2, z3, toNat_zp, toNat_val32])
    h.env.c.v0 h.env.c.v1 h.env.c.v2 h.env.c.v3 h.env.c.v12 h.env.c.v13 h.env.c.v14 h.env.c.v16 h.env.c.v17
    h.env.c.v18)
    fun s' ⟨A, B, hA, hB, m, r5, r7, r10, kp⟩ sy => ⟨⟨⟨?_, ?_, fun r hr => ?_,
      h.env.c.of_kept fun r n4 n5 n6 n7 n8 n9 n10 n11 _ _ => kp.v r n4 n5 n6 n7 n8 n9 n10 n11,
      kp.lr.trans h.env.lr, kp.rd.trans h.env.rd, kp.wr.trans h.env.wr, kp.sp.trans h.env.sp, ?_⟩,
      ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [kp.g _ (by decide) (by decide) (by decide) (by decide), h.env.r3]
  · rw [kp.g _ (by decide) (by decide) (by decide) (by decide), h.env.r4, sy]
  · obtain ⟨-, n5, n6, n7, -, n10, -⟩ := pres_ne r hr
    rw [kp.g r n5 n6 n7 n10, h.env.kept r hr]
  · rw [m, eA, eB]
    exact (h.env.frame.write (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))).write
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
  · rw [r5, h.r5, add_ofNat]; exact congrArg _ (by omega_using [])
  · rw [r7, h.r7, add_ofNat]; exact congrArg _ (by omega_using [])
  · rw [r10, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
  · rw [m, eA, eB, show 2 * (i + 1) = 2 * i + 2 by omega_using [], show 4 * (2 * i + 2) = 4 * (2 * i) + 8 by omega_using []]
    exact pair_lz (by omega_using [hi]) h.poly z1 z3 (fun p hp => by rw [hA p hp, eA]) (fun p hp => by rw [hB p hp, eB])
  · rw [r10, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
    exact count_nz hi (by omega_using [])

/-! ## The vector NTT: setup and the end -/

/-- What every loop keeps survives a write of a register no loop keeps. -/
theorem VEnv.write {s₀ : State} {m₁ : Mem} {s : State} (h : VEnv s₀ m₁ s) {r : Reg} (hr : r ∉ preserved)
    (h3 : r ≠ .r3) (h4 : r ≠ .r4) (v : BitVec 64) : VEnv s₀ m₁ (s.write r v) :=
  ⟨by rw [RegUpd.gpr_write_of_ne _ _ (Ne.symm h3)]; exact h.r3,
    by rw [RegUpd.gpr_write_of_ne _ _ (Ne.symm h4), write_syms]; exact h.r4,
    fun r' hr' => by
      rw [RegUpd.gpr_write_of_ne _ _ (fun e : r' = r => hr (e ▸ hr'))]; exact h.kept r' hr',
    h.c.write r v, h.lr, h.rd, h.wr, h.sp, h.frame⟩

/-- The table's address and the constant vectors. -/
theorem vsetup_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (zhead ++ vconsts)) s₀ fun s => VSetup s₀ s.mem ∧ VEnv s₀ s.mem s := by
  rw [WP.block_append_iff]
  refine WP.mono (zhead_ok s₀) fun s₁ hz => ?_
  refine WP.mono_syms vconsts_ok fun s₂ ⟨hc, vc⟩ sy => ?_
  have g : ∀ r, r ≠ .r0 → r ≠ .r4 → r ≠ .r11 → r ≠ .r12 → s₂.gpr r = s₀.gpr r :=
    fun r h0 h4 h11 h12 => by rw [vc.g r h11 h12, hz.gpr r h0 h4]
  refine ⟨⟨by rw [vc.mem, hz.mem]; exact ⟨hp.red, rfl⟩⟩, ⟨g _ (by decide) (by decide) (by decide) (by decide),
    by rw [vc.g _ (by decide) (by decide), hz.r4, sy], fun r hr => ?_, hc,
    vc.lr.trans hz.lr, vc.rd.trans hz.rd, vc.wr.trans hz.wr, vc.sp.trans hz.sp, Frame.refl _ _⟩⟩
  obtain ⟨n0, -, -, -, -, -, n11, n12⟩ := pres_ne r hr
  exact g r n0 (fun e => by subst e; revert hr; decide) n11 n12

theorem setup_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (zhead ++ vconsts ++ ([.li .r7 8, .li .r9 512] : List Instr))) s₀
      fun s => VSetup s₀ s.mem ∧ LInv s₀ s.mem 0 s := by
  rw [WP.block_append_iff]
  refine WP.mono (vsetup_ok hp) fun s₂ ⟨hm, he⟩ => ?_
  refine WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide)) (wp_nil ?_))
  exact ⟨hm, ⟨(he.write (by decide) (by decide) (by decide) _).write (by decide) (by decide) (by decide) _,
    rfl, rfl, (PolyLz.of_polyIs hm.poly).mono fun _ _ => by omega_using []⟩⟩

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa ntt s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr ∧
      PolyIs s.mem (F s₀) (Spec.MlKem.ntt (P s₀)) := by
  rw [Impl.MlKem.PPC64LE.ntt, WP.seq_iff]
  refine WP.mono (setup_ok hp) fun s₁ ⟨_, h₁⟩ => ?_
  rw [WP.seq_iff]
  refine wp_loop_nz (LInv s₀ s₁.mem) (N := 6) (by decide) (fun ℓ hℓ s h => lstep hp hℓ h)
    (fun s₂ h₂ => ?_) h₁
  rw [WP.seq_iff]
  refine WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide)) (wp_nil ?_))
  refine wp_loop_nz (PInv s₀ s₁.mem) (N := 32) (by decide) (fun i hi s h => pstep hp hi h)
    (fun s h => ⟨h.env.kept, h.env.sp, h.env.lr, ?_⟩) ?_
  · refine ⟨⟨?_, ?_, fun r hr => ?_, (h₂.env.c.write _ _).write _ _, h₂.env.lr, h₂.env.rd, h₂.env.wr,
      h₂.env.sp, h₂.env.frame⟩, ?_, ?_, ?_, ?_⟩
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.env.r3]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.env.r4, write_syms]
    · obtain ⟨-, n5, -, -, -, n10, -⟩ := pres_ne r hr
      simp only [RegUpd.gpr_write, n5, n10, ite_false, h₂.env.kept r hr]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true]
    · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, h₂.r7]
    · simp only [RegUpd.gpr_write, ite_true]
    · rw [Nat.mul_zero, nttLayerN_zero]
      exact h₂.poly.mono fun i _ => by unfold bndP; split <;> omega
  · rw [ntt_eq_nttL, nttL_succ _ (by decide), nttLayer]
    exact h.poly.polyIs fun i hi => by unfold bndP; split <;> omega

/-! ## Verified -/

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 1024⟩, ⟨0x2000, 1024⟩]

end VG.Proof.MlKem.PPC64LE.Ntt
