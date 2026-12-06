module

public import VerifiedGarbage.Proof.MlKem.RISCV64.Reduce
public import VerifiedGarbage.Proof.MlKem.RISCV64.Ntt
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.MlKem.RISCV64.Add
import VerifiedGarbage.Proof.Framework.RISCV64.Run
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Reduce
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Ntt
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Add
meta import VerifiedGarbage.Proof.Framework.RISCV64.Run
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import Init.Data.Nat.Bitwise.Basic

/-!
# ML-KEM on RISC-V: `vg_mlkem_multiply_add_ntts`

`h ← h + f ∘ g`. As `vg_mlkem_multiply_ntts` on PPC64LE
(`Proof/MlKem/PPC64LE/Mul.lean`), with no registers to save and the
accumulator added before each reduction: the table of the `γᵢ` stored
(`setup_ok`); then one pair of coefficients per iteration
(`multiplyNTTs_even`, `multiplyNTTs_odd`), whose body is symbolically
executed once for any (aligned) pointers (`body_ok`); the invariant says
which coefficients of `h` are written, and that `h` is the only memory
written since the setup (`Inv`).
-/

@[expose] public section

namespace VG.Proof.MlKem.RISCV64.Mul

open VG VG.RISCV64 VG.Impl.MlKem.RISCV64
open VG.Spec.MlKem
open VG.Proof.MlKem.RISCV64.Lazy (barM barQ redM redM_toNat barM_lt barM_mod)

/-! ## Values -/

/-- A sum `T` of products, with an accumulator `h` added, reduced. -/
theorem red_acc {T : BitVec 64} {v : Zq} (h : Zq) (hT : T.toNat < 2 ^ 32) (hv : T.toNat % q = v.val) :
    (redM (T + BitVec.ofNat 64 h.val)).setWidth 32 = BitVec.ofNat 32 (h + v).val := by
  obtain hh := val_lt h
  refine setWidth32_ofNat ?_ (by have := val_lt (h + v); omega_arith)
  rw [redM_toNat, BitVec.toNat_add, toNat_val64, Nat.mod_eq_of_lt (a := T.toNat + h.val) (by omega_arith),
    val_add', ← hv, Nat.add_mod_mod, Nat.add_comm T.toNat]

theorem red_mac (x y z w h : Zq) :
    (redM (BitVec.ofNat 64 x.val * BitVec.ofNat 64 y.val + BitVec.ofNat 64 z.val * BitVec.ofNat 64 w.val +
      BitVec.ofNat 64 h.val)).setWidth 32 = BitVec.ofNat 32 (h + (x * y + z * w)).val := by
  obtain hx := val_lt x
  obtain hy := val_lt y
  obtain hz := val_lt z
  obtain hw := val_lt w
  obtain p1 := mul_lt_q2 hx hy
  obtain p2 := mul_lt_q2 hz hw
  obtain hs : (BitVec.ofNat 64 x.val * BitVec.ofNat 64 y.val + BitVec.ofNat 64 z.val * BitVec.ofNat 64 w.val).toNat =
      x.val * y.val + z.val * w.val := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, toNat_val64, toNat_val64, toNat_val64, toNat_val64,
      Nat.mod_eq_of_lt (a := x.val * y.val) (by omega_arith), Nat.mod_eq_of_lt (a := z.val * w.val) (by omega_arith)]
    exact Nat.mod_eq_of_lt (by omega_arith)
  exact red_acc h (by rw [hs]; omega_arith) (by rw [hs, val_add', val_mul, val_mul, ← Nat.add_mod])

/-- A residue that is congruent may replace another in a sum of products. -/
theorem mod_lazy {y B x g : Nat} (h : B % q = x % q) : (y + B * g) % q = (y + x * g) % q := by
  rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]

theorem even_eq (a b c d γ h : Zq) :
    (redM (BitVec.ofNat 64 a.val * BitVec.ofNat 64 b.val +
      barM (BitVec.ofNat 64 c.val * BitVec.ofNat 64 d.val) * BitVec.ofNat 64 γ.val + BitVec.ofNat 64 h.val)).setWidth 32 =
      BitVec.ofNat 32 (h + (a * b + c * d * γ)).val := by
  obtain ha := val_lt a
  obtain hb := val_lt b
  obtain hg := val_lt γ
  obtain hcd : (BitVec.ofNat 64 c.val * BitVec.ofNat 64 d.val).toNat = c.val * d.val := by
    rw [BitVec.toNat_mul, toNat_val64, toNat_val64]
    exact Nat.mod_eq_of_lt (by have := mul_lt_q2 (val_lt c) (val_lt d); omega_arith)
  generalize hB : barM (BitVec.ofNat 64 c.val * BitVec.ofNat 64 d.val) = B
  obtain hBl : B.toNat < 2 * q := hB ▸ barM_lt _
  obtain hBm : B.toNat % q = (c * d).val % q := by
    rw [← hB, barM_mod, hcd, val_mul, Nat.mod_mod]
  obtain p1 := mul_lt_q2 ha hb
  obtain hBg : B.toNat * γ.val < 22164482 := by
    obtain e : 2 * q * q = 22164482 := rfl
    exact e ▸ Nat.mul_lt_mul'' hBl hg
  obtain hs : (BitVec.ofNat 64 a.val * BitVec.ofNat 64 b.val + B * BitVec.ofNat 64 γ.val).toNat =
      a.val * b.val + B.toNat * γ.val := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, toNat_val64, toNat_val64, toNat_val64,
      Nat.mod_eq_of_lt (a := a.val * b.val) (by omega_arith),
      Nat.mod_eq_of_lt (a := B.toNat * γ.val) (by omega_using [hBg])]
    exact Nat.mod_eq_of_lt (by omega_using [p1, hBg])
  exact red_acc h (by rw [hs]; omega_using [p1, hBg])
    (by rw [hs, mod_lazy hBm, val_add', val_mul a b, val_mul (c * d) γ, ← Nat.add_mod])

/-! ## The loop body -/

section
variable {s : State} {is : List Instr} {Q : State → Prop}

open Steps (Upd)

private theorem wp_mul {d n m : Reg} (k : ∀ s', Upd s s' d (s.gpr n * s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.mul d n m :: is)) s Q :=
  Steps.WP.cons exec_mul (k _ (Upd.write _ _ _))

private theorem wp_mulhu {d n m : Reg}
    (k : ∀ s', Upd s s' d (BitVec.ofNat 64 ((s.gpr n).toNat * (s.gpr m).toNat / 2 ^ 64)) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.mulhu d n m :: is)) s Q :=
  Steps.WP.cons exec_mulhu (k _ (Upd.write _ _ _))

private theorem wp_srai63 {d n : Reg} (k : ∀ s', Upd s s' d ((s.gpr n).sshiftRight 63) → WP isa (.block is) s' Q) :
    WP isa (.block (.shift .sra .d d n 63 :: is)) s Q :=
  Steps.WP.cons (exec_shift_d (by decide)) (k _ (Upd.write _ _ _))

private theorem wp_and {d n m : Reg} (k : ∀ s', Upd s s' d (s.gpr n &&& s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .and d n m :: is)) s Q :=
  Steps.WP.cons exec_logic (k _ (Upd.write _ _ _))

/-- `barrettM .t0 .a7`: `t0 := barM t0`, through `a7`. -/
private theorem bar_ok (h5 : s.gpr .a5 = 5541226816974932) (h6 : s.gpr .a6 = 3329)
    (k : ∀ s', s'.gpr .t0 = barM (s.gpr .t0) → (∀ r, r ≠ .t0 → r ≠ .a7 → s'.gpr r = s.gpr r) →
      s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → WP isa (.block is) s' Q) :
    WP isa (.block (barrettM .t0 .a7 ++ is)) s Q := by
  simp only [barrettM, List.cons_append, List.nil_append]
  refine wp_mulhu fun s₁ u₁ => wp_mul fun s₂ u₂ => Steps.wp_sub fun s₃ u₃ => k s₃ ?_ (fun r h0 h7 => ?_)
    (by rw [u₃.mem, u₂.mem, u₁.mem]) (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₃.sp, u₂.sp, u₁.sp])
  · rw [u₃.gpr, u₂.other _ (by decide), u₂.gpr, u₁.gpr, u₁.other _ (by decide), u₁.other _ (by decide),
      h5, h6]
    rfl
  · rw [u₃.other r h0, u₂.other r h7, u₁.other r h7]

/-- `reduceM .t0 .a7`: `t0 := redM t0`, through `a7`. -/
private theorem red_ok (h5 : s.gpr .a5 = 5541226816974932) (h6 : s.gpr .a6 = 3329)
    (k : ∀ s', s'.gpr .t0 = redM (s.gpr .t0) → (∀ r, r ≠ .t0 → r ≠ .a7 → s'.gpr r = s.gpr r) →
      s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → WP isa (.block is) s' Q) :
    WP isa (.block (reduceM .t0 .a7 ++ is)) s Q := by
  simp only [reduceM, fixup, List.append_assoc, List.cons_append, List.nil_append]
  refine bar_ok h5 h6 fun s₁ b₁ o₁ m₁ rd₁ wr₁ sp₁ => Steps.wp_sub fun s₂ u₂ => wp_srai63 fun s₃ u₃ =>
    wp_and fun s₄ u₄ => Steps.wp_add fun s₅ u₅ => k s₅ ?_ (fun r h0 h7 => ?_)
    (by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]) (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, rd₁])
    (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, wr₁]) (by rw [u₅.sp, u₄.sp, u₃.sp, u₂.sp, sp₁])
  · have e6 : s₁.gpr .a6 = 3329 := by rw [o₁ _ (by decide) (by decide), h6]
    obtain e2 : s₄.gpr .t0 = barM (s.gpr .t0) - 3329 := by
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, b₁, e6]
    rw [u₅.gpr, e2, u₄.gpr, u₃.gpr, u₃.other _ (by decide), u₂.gpr, u₂.other _ (by decide), b₁, e6]
    rfl
  · rw [u₅.other r h0, u₄.other r h7, u₃.other r h7, u₂.other r h0, o₁ r h0 h7]

end

section
variable {s : State} {x3 x4 x5 x6 c : BitVec 64}

open Steps (Upd)

theorem body_ok (h3 : s.gpr .a0 = x3) (h4 : s.gpr .a1 = x4) (h5 : s.gpr .a2 = x5) (h6 : s.gpr .a3 = x6)
    (h8 : s.gpr .a5 = 5541226816974932) (h9 : s.gpr .a6 = 3329) (h11 : s.gpr .t1 = c)
    (if0 : InRegions (s.rd ++ s.wr) x4 4) (if1 : InRegions (s.rd ++ s.wr) (x4 + BitVec.ofNat 64 4) 4)
    (ig0 : InRegions (s.rd ++ s.wr) x5 4) (ig1 : InRegions (s.rd ++ s.wr) (x5 + BitVec.ofNat 64 4) 4)
    (iγ : InRegions (s.rd ++ s.wr) x6 4)
    (o0 : InRegions s.wr x3 4) (o1 : InRegions s.wr (x3 + BitVec.ofNat 64 4) 4)
    (a3 : x3.toNat % 4 = 0) (a3' : (x3 + BitVec.ofNat 64 4).toNat % 4 = 0) (a4 : x4.toNat % 4 = 0)
    (a4' : (x4 + BitVec.ofNat 64 4).toNat % 4 = 0) (a5 : x5.toNat % 4 = 0)
    (a5' : (x5 + BitVec.ofNat 64 4).toNat % 4 = 0) (a6 : x6.toNat % 4 = 0) :
    WP isa (.block mulBody) s fun s' =>
      s'.gpr .a0 = x3 + 8 ∧ s'.gpr .a1 = x4 + 8 ∧ s'.gpr .a2 = x5 + 8 ∧ s'.gpr .a3 = x6 + 4 ∧
      s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧ s'.gpr .t1 = c - 1 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = (s.mem.writeW x3
          ((redM ((s.mem.readW x4 32).setWidth 64 * (s.mem.readW x5 32).setWidth 64 +
            barM ((s.mem.readW (x4 + BitVec.ofNat 64 4) 32).setWidth 64 *
              (s.mem.readW (x5 + BitVec.ofNat 64 4) 32).setWidth 64) *
            (s.mem.readW x6 32).setWidth 64 + (s.mem.readW x3 32).setWidth 64)).setWidth 32)).writeW
          (x3 + BitVec.ofNat 64 4)
          ((redM ((s.mem.readW x4 32).setWidth 64 * (s.mem.readW (x5 + BitVec.ofNat 64 4) 32).setWidth 64 +
            (s.mem.readW (x4 + BitVec.ofNat 64 4) 32).setWidth 64 * (s.mem.readW x5 32).setWidth 64 +
            (s.mem.readW (x3 + BitVec.ofNat 64 4) 32).setWidth 64)).setWidth 32) := by
  obtain ih0 : InRegions (s.rd ++ s.wr) x3 4 := let ⟨R, hR, hc⟩ := o0; ⟨R, List.mem_append_right _ hR, hc⟩
  obtain ih1 : InRegions (s.rd ++ s.wr) (x3 + BitVec.ofNat 64 4) 4 :=
    let ⟨R, hR, hc⟩ := o1; ⟨R, List.mem_append_right _ hR, hc⟩
  generalize ef0 : (s.mem.readW x4 32).setWidth 64 = f0
  generalize ef1 : (s.mem.readW (x4 + BitVec.ofNat 64 4) 32).setWidth 64 = f1
  generalize eg0 : (s.mem.readW x5 32).setWidth 64 = g0
  generalize eg1 : (s.mem.readW (x5 + BitVec.ofNat 64 4) 32).setWidth 64 = g1
  generalize eγ : (s.mem.readW x6 32).setWidth 64 = γ
  generalize eh0 : (s.mem.readW x3 32).setWidth 64 = h0
  generalize eh1 : (s.mem.readW (x3 + BitVec.ofNat 64 4) 32).setWidth 64 = h1
  simp only [mulBody, List.append_assoc, List.cons_append, List.nil_append]
  -- the loads
  refine Steps.wp_lwu (a := x4) (by decide) (by rw [h4]; simp) a4 if0 fun s₁ u₁ => ?_
  refine Steps.wp_lwu (a := x4 + BitVec.ofNat 64 4) (by decide)
    (by rw [u₁.other _ (by decide), h4]) a4' (by rw [u₁.rd, u₁.wr]; exact if1) fun s₂ u₂ => ?_
  refine Steps.wp_lwu (a := x5) (by decide) (by rw [u₂.other _ (by decide), u₁.other _ (by decide), h5]; simp) a5
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact ig0) fun s₃ u₃ => ?_
  refine Steps.wp_lwu (a := x5 + BitVec.ofNat 64 4) (by decide)
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h5]) a5'
    (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact ig1) fun s₄ u₄ => ?_
  obtain g4 : ∀ r, r ≠ .a4 → r ≠ .t2 → r ≠ .t3 → r ≠ .t4 → s₄.gpr r = s.gpr r := fun r h1 h2 h3 h4 => by
    rw [u₄.other r h4, u₃.other r h3, u₂.other r h2, u₁.other r h1]
  obtain rd4 : s₄.rd = s.rd := by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  obtain wr4 : s₄.wr = s.wr := by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  refine Steps.wp_lwu (a := x3) (by decide)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide), h3]; simp) a3
    (by rw [rd4, wr4]; exact ih0) fun s₅ u₅ => ?_
  refine Steps.wp_lwu (a := x3 + BitVec.ofNat 64 4) (by decide)
    (by rw [u₅.other _ (by decide), g4 _ (by decide) (by decide) (by decide) (by decide), h3]) a3'
    (by rw [u₅.rd, u₅.wr, rd4, wr4]; exact ih1) fun s₆ u₆ => ?_
  obtain m6 : s₆.mem = s.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain v4 : s₆.gpr .a4 = f0 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, ef0]
  obtain v2 : s₆.gpr .t2 = f1 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.mem, ef1]
  obtain v3 : s₆.gpr .t3 = g0 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.mem, u₁.mem, eg0]
  obtain v5 : s₆.gpr .t4 = g1 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.mem, u₂.mem, u₁.mem, eg1]
  obtain vh0 : s₆.gpr .t5 = h0 := by
    rw [u₆.other _ (by decide), u₅.gpr, u₄.mem, u₃.mem, u₂.mem, u₁.mem, eh0]
  obtain vh1 : s₆.gpr .t6 = h1 := by
    rw [u₆.gpr, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, eh1]
  obtain rd6 : s₆.rd = s.rd := by rw [u₆.rd, u₅.rd, rd4]
  obtain wr6 : s₆.wr = s.wr := by rw [u₆.wr, u₅.wr, wr4]
  obtain sp6 : s₆.sp = s.sp := by rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]
  -- the first product, reduced
  refine wp_mul fun s₇ u₇ => ?_
  obtain k7 : ∀ r, r ∉ ([.t0, .a4, .t2, .t3, .t4, .t5, .t6] : List Reg) → s₇.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₇.other r hr.1, u₆.other r hr.2.2.2.2.2.2, u₅.other r hr.2.2.2.2.2.1,
      g4 r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1]
  refine bar_ok (by rw [k7 _ (by decide), h8]) (by rw [k7 _ (by decide), h9]) fun s₈ b₈ o₈ m₈ rd₈ wr₈ sp₈ => ?_
  obtain e8 : s₈.gpr .t0 = barM (f1 * g1) := by rw [b₈, u₇.gpr, v2, v5]
  -- γ, its product, the accumulator and the even coefficient
  refine Steps.wp_lwu (a := x6) (by decide)
    (by rw [o₈ _ (by decide) (by decide), k7 _ (by decide), h6]; simp)
    a6 (by rw [rd₈, wr₈, u₇.rd, u₇.wr, rd6, wr6]; exact iγ) fun s₉ u₉ => ?_
  obtain v9 : s₉.gpr .a7 = γ := by rw [u₉.gpr, m₈, u₇.mem, m6, eγ]
  refine wp_mul fun s₁₀ u₁₀ => wp_mul fun s₁₁ u₁₁ => Steps.wp_add fun s₁₂ u₁₂ => Steps.wp_add fun s₁₃ u₁₃ => ?_
  obtain e13 : s₁₃.gpr .t0 = f0 * g0 + barM (f1 * g1) * γ + h0 := by
    rw [u₁₃.gpr, u₁₂.gpr, u₁₂.other .t5 (by decide), u₁₁.gpr, u₁₁.other .t0 (by decide),
      u₁₁.other .t5 (by decide), u₁₀.gpr, u₁₀.other .a4 (by decide), u₁₀.other .t3 (by decide),
      u₁₀.other .t5 (by decide), v9, u₉.other .a4 (by decide), u₉.other .t3 (by decide),
      u₉.other .t0 (by decide), u₉.other .t5 (by decide), e8, o₈ .a4 (by decide) (by decide),
      o₈ .t3 (by decide) (by decide), o₈ .t5 (by decide) (by decide), u₇.other .a4 (by decide),
      u₇.other .t3 (by decide), u₇.other .t5 (by decide), v4, v3, vh0]
  obtain k13 : ∀ r, r ≠ .t0 → r ≠ .a7 → s₁₃.gpr r = s₇.gpr r := fun r h0 h7 => by
    rw [u₁₃.other r h0, u₁₂.other r h0, u₁₁.other r h7, u₁₀.other r h0, u₉.other r h7, o₈ r h0 h7]
  refine red_ok (by rw [k13 _ (by decide) (by decide), k7 _ (by decide), h8])
    (by rw [k13 _ (by decide) (by decide), k7 _ (by decide), h9])
    fun s₁₄ r₁₄ o₁₄ m₁₄ rd₁₄ wr₁₄ sp₁₄ => ?_
  obtain k14 : ∀ r, r ≠ .t0 → r ≠ .a7 → s₁₄.gpr r = s₇.gpr r := fun r h0 h7 => by rw [o₁₄ r h0 h7, k13 r h0 h7]
  obtain hm14 : s₁₄.mem = s.mem := by
    rw [m₁₄, u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, m₈, u₇.mem, m6]
  obtain hw14 : s₁₄.wr = s.wr := by
    rw [wr₁₄, u₁₃.wr, u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, wr₈, u₇.wr, wr6]
  obtain hr14 : s₁₄.rd = s.rd := by
    rw [rd₁₄, u₁₃.rd, u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, rd₈, u₇.rd, rd6]
  obtain hs14 : s₁₄.sp = s.sp := by
    rw [sp₁₄, u₁₃.sp, u₁₂.sp, u₁₁.sp, u₁₀.sp, u₉.sp, sp₈, u₇.sp, sp6]
  refine Steps.wp_sw (a := x3) (by decide)
    (by rw [k14 _ (by decide) (by decide), k7 _ (by decide), h3]; simp)
    a3 (by rw [hw14]; exact o0) fun s₁₅ g₁₅ => ?_
  -- the odd coefficient
  obtain q15 : ∀ r, r ≠ .t0 → r ≠ .a7 → s₁₅.gpr r = s₆.gpr r := fun r h0 h7 => by
    rw [g₁₅.gpr, k14 r h0 h7, u₇.other r h0]
  refine wp_mul fun s₁₆ u₁₆ => wp_mul fun s₁₇ u₁₇ => Steps.wp_add fun s₁₈ u₁₈ => Steps.wp_add fun s₁₉ u₁₉ => ?_
  obtain e19 : s₁₉.gpr .t0 = f0 * g1 + f1 * g0 + h1 := by
    rw [u₁₉.gpr, u₁₈.gpr, u₁₈.other .t6 (by decide), u₁₇.gpr, u₁₇.other .t0 (by decide),
      u₁₇.other .t6 (by decide), u₁₆.gpr, u₁₆.other .t2 (by decide), u₁₆.other .t3 (by decide),
      u₁₆.other .t6 (by decide), q15 .a4 (by decide) (by decide), q15 .t4 (by decide) (by decide),
      q15 .t2 (by decide) (by decide), q15 .t3 (by decide) (by decide), q15 .t6 (by decide) (by decide),
      v4, v5, v2, v3, vh1]
  obtain k19 : ∀ r, r ≠ .t0 → r ≠ .a7 → s₁₉.gpr r = s₇.gpr r := fun r h0 h7 => by
    rw [u₁₉.other r h0, u₁₈.other r h0, u₁₇.other r h7, u₁₆.other r h0, g₁₅.gpr, k14 r h0 h7]
  refine red_ok (by rw [k19 _ (by decide) (by decide), k7 _ (by decide), h8])
    (by rw [k19 _ (by decide) (by decide), k7 _ (by decide), h9])
    fun s₂₀ r₂₀ o₂₀ m₂₀ rd₂₀ wr₂₀ sp₂₀ => ?_
  obtain k20 : ∀ r, r ≠ .t0 → r ≠ .a7 → s₂₀.gpr r = s₇.gpr r := fun r h0 h7 => by rw [o₂₀ r h0 h7, k19 r h0 h7]
  refine Steps.wp_sw (a := x3 + BitVec.ofNat 64 4) (by decide)
    (by rw [k20 _ (by decide) (by decide), k7 _ (by decide), h3])
    a3' (by rw [wr₂₀, u₁₉.wr, u₁₈.wr, u₁₇.wr, u₁₆.wr, g₁₅.wr, hw14]; exact o1) fun s₂₁ g₂₁ => ?_
  refine Steps.wp_addi (by decide) fun s₂₂ u₂₂ => Steps.wp_addi (by decide) fun s₂₃ u₂₃ =>
    Steps.wp_addi (by decide) fun s₂₄ u₂₄ => Steps.wp_addi (by decide) fun s₂₅ u₂₅ =>
    Steps.wp_subi (imm := 1) (by decide) fun s₂₆ u₂₆ => WP.block_nil ?_
  obtain kk : ∀ r, r ∉ ([.t0, .a7, .a4, .t2, .t3, .t4, .t5, .t6] : List Reg) → s₂₁.gpr r = s.gpr r :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [g₂₁.gpr, k20 r hr.1 hr.2.1]
      exact k7 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₂₆.other _ (by decide), u₂₅.other _ (by decide), u₂₄.other _ (by decide), u₂₃.other _ (by decide),
      u₂₂.gpr, kk _ (by decide), h3]; rfl
  · rw [u₂₆.other _ (by decide), u₂₅.other _ (by decide), u₂₄.other _ (by decide), u₂₃.gpr,
      u₂₂.other _ (by decide), kk _ (by decide), h4]; rfl
  · rw [u₂₆.other _ (by decide), u₂₅.other _ (by decide), u₂₄.gpr, u₂₃.other _ (by decide),
      u₂₂.other _ (by decide), kk _ (by decide), h5]; rfl
  · rw [u₂₆.other _ (by decide), u₂₅.gpr, u₂₄.other _ (by decide), u₂₃.other _ (by decide),
      u₂₂.other _ (by decide), kk _ (by decide), h6]; rfl
  · rw [u₂₆.other _ (by decide), u₂₅.other _ (by decide), u₂₄.other _ (by decide), u₂₃.other _ (by decide),
      u₂₂.other _ (by decide), kk _ (by decide), h8]
  · rw [u₂₆.other _ (by decide), u₂₅.other _ (by decide), u₂₄.other _ (by decide), u₂₃.other _ (by decide),
      u₂₂.other _ (by decide), kk _ (by decide), h9]
  · rw [u₂₆.gpr, u₂₅.other _ (by decide), u₂₄.other _ (by decide), u₂₃.other _ (by decide),
      u₂₂.other _ (by decide), kk _ (by decide), h11]; rfl
  · have : r ≠ .a0 ∧ r ≠ .a1 ∧ r ≠ .a2 ∧ r ≠ .a3 ∧ r ≠ .t1 ∧
        r ∉ ([.t0, .a7, .a4, .t2, .t3, .t4, .t5, .t6] : List Reg) := by revert r; decide
    rw [u₂₆.other r this.2.2.2.2.1, u₂₅.other r this.2.2.2.1, u₂₄.other r this.2.2.1, u₂₃.other r this.2.1,
      u₂₂.other r this.1, kk r this.2.2.2.2.2]
  · rw [u₂₆.rd, u₂₅.rd, u₂₄.rd, u₂₃.rd, u₂₂.rd, g₂₁.rd, rd₂₀, u₁₉.rd, u₁₈.rd, u₁₇.rd, u₁₆.rd, g₁₅.rd, hr14]
  · rw [u₂₆.wr, u₂₅.wr, u₂₄.wr, u₂₃.wr, u₂₂.wr, g₂₁.wr, wr₂₀, u₁₉.wr, u₁₈.wr, u₁₇.wr, u₁₆.wr, g₁₅.wr, hw14]
  · rw [u₂₆.sp, u₂₅.sp, u₂₄.sp, u₂₃.sp, u₂₂.sp, g₂₁.sp, sp₂₀, u₁₉.sp, u₁₈.sp, u₁₇.sp, u₁₆.sp, g₁₅.sp, hs14]
  · rw [u₂₆.mem, u₂₅.mem, u₂₄.mem, u₂₃.mem, u₂₂.mem, g₂₁.mem, m₂₀, u₁₉.mem, u₁₈.mem, u₁₇.mem, u₁₆.mem,
      g₁₅.mem, hm14, r₂₀, e19, r₁₄, e13]

end

/-! ## The loop -/

section
variable (s₀ : State)

abbrev H : Addr := s₀.gpr .a0
abbrev F : Addr := s₀.gpr .a1
abbrev G : Addr := s₀.gpr .a2
abbrev S : Addr := s₀.gpr .a3
abbrev fp : Poly := polyAt s₀.mem (F s₀)
abbrev gp : Poly := polyAt s₀.mem (G s₀)
abbrev ap : Poly := polyAt s₀.mem (H s₀)

/-- Coefficient `j` of the output. -/
def out (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((Spec.MlKem.add (ap s₀) (multiplyNTTs (fp s₀) (gp s₀)))[j]!).val

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [polyRegion (F s₀), polyRegion (G s₀)]
  wr : s₀.wr = [polyRegion (H s₀), polyRegion (S s₀)]
  hf : (polyRegion (H s₀)).Disjoint (polyRegion (F s₀))
  hg : (polyRegion (H s₀)).Disjoint (polyRegion (G s₀))
  hs : (polyRegion (H s₀)).Disjoint (polyRegion (S s₀))
  fs : (polyRegion (F s₀)).Disjoint (polyRegion (S s₀))
  gs : (polyRegion (G s₀)).Disjoint (polyRegion (S s₀))
  fitH : (H s₀).toNat + 1024 ≤ 2 ^ 64
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitG : (G s₀).toNat + 1024 ≤ 2 ^ 64
  fitS : (S s₀).toNat + 1024 ≤ 2 ^ 64
  redF : Reduced s₀.mem (F s₀)
  redG : Reduced s₀.mem (G s₀)
  redH : Reduced s₀.mem (H s₀)
  alH : (H s₀).toNat % 4 = 0
  alF : (F s₀).toNat % 4 = 0
  alG : (G s₀).toNat % 4 = 0
  alS : (S s₀).toNat % 8 = 0

/-- What the setup leaves in memory `m₁`. -/
structure Setup (s₀ : State) (m₁ : Mem) : Prop where
  tab : ∀ j < 128, m₁.readW (S s₀ + BitVec.ofNat 64 (4 * j)) 32 = BitVec.ofNat 32 (gammaTable.getD j 0)
  f : ∀ j < 256, coeffAt m₁ (F s₀) j = coeffAt s₀.mem (F s₀) j
  g : ∀ j < 256, coeffAt m₁ (G s₀) j = coeffAt s₀.mem (G s₀) j
  h : ∀ j < 256, coeffAt m₁ (H s₀) j = coeffAt s₀.mem (H s₀) j

/-- After `i` pairs, from the memory `m₁` the setup left. -/
structure Inv (s₀ : State) (m₁ : Mem) (i : Nat) (s : State) : Prop where
  a0 : s.gpr .a0 = H s₀ + BitVec.ofNat 64 (8 * i)
  a1 : s.gpr .a1 = F s₀ + BitVec.ofNat 64 (8 * i)
  a2 : s.gpr .a2 = G s₀ + BitVec.ofNat 64 (8 * i)
  a3 : s.gpr .a3 = S s₀ + BitVec.ofNat 64 (4 * i)
  a5 : s.gpr .a5 = 5541226816974932
  a6 : s.gpr .a6 = 3329
  t1 : s.gpr .t1 = BitVec.ofNat 64 (128 - i)
  kept : ∀ r ∈ kept, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [polyRegion (H s₀)] m₁ s.mem
  coeff : ∀ j < 256, coeffAt s.mem (H s₀) j = if j < 2 * i then out s₀ j else coeffAt m₁ (H s₀) j

theorem out_even (s₀ : State) {i : Nat} (hi : i < 128) :
    out s₀ (2 * i) = BitVec.ofNat 32 ((ap s₀)[2 * i]! + ((fp s₀)[2 * i]! * (gp s₀)[2 * i]! +
      (fp s₀)[2 * i + 1]! * (gp s₀)[2 * i + 1]! * gamma i)).val := by
  rw [out, add_get _ _ (by rw [n_eq]; omega_arith), multiplyNTTs_even _ _ hi]

theorem out_odd (s₀ : State) {i : Nat} (hi : i < 128) :
    out s₀ (2 * i + 1) = BitVec.ofNat 32 ((ap s₀)[2 * i + 1]! + ((fp s₀)[2 * i]! * (gp s₀)[2 * i + 1]! +
      (fp s₀)[2 * i + 1]! * (gp s₀)[2 * i]!)).val := by
  rw [out, add_get _ _ (by rw [n_eq]; omega_arith), multiplyNTTs_odd _ _ hi]

/-- A coefficient, zero-extended, is the element of `ℤ_q` it represents. -/
theorem wide {m : Mem} {p : Addr} {f : Poly} {j : Nat}
    (h : coeffAt m p j = BitVec.ofNat 32 (f[j]!).val) :
    (coeffAt m p j).setWidth 64 = BitVec.ofNat 64 (f[j]!).val := by
  rw [h, setWidth64_ofNat (by have := val_lt f[j]!; omega_arith)]

theorem step {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {i : Nat} (hi : i < 128) {s : State}
    (h : Inv s₀ m₁ i s) :
    WP isa (.block mulBody) s fun s' => Inv s₀ m₁ (i + 1) s' ∧ (s'.gpr .t1 != 0) = decide (i + 1 ≠ 128) := by
  obtain e0 : ∀ p : Addr, p + BitVec.ofNat 64 (8 * i) = coeffAddr p (2 * i) := fun p => by
    rw [show 8 * i = 4 * (2 * i) by omega_arith]
  obtain e1 : ∀ p : Addr, p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4 = coeffAddr p (2 * i + 1) := fun p => by
    rw [ptr_add, show 8 * i + 4 = 4 * (2 * i + 1) by omega_arith]
  have fS := hp.fitS
  obtain cF0 := coeff_contains (F s₀) (i := 2 * i) (by rw [n_eq]; omega_arith)
  obtain cF1 := coeff_contains (F s₀) (i := 2 * i + 1) (by rw [n_eq]; omega_arith)
  obtain cG0 := coeff_contains (G s₀) (i := 2 * i) (by rw [n_eq]; omega_arith)
  obtain cG1 := coeff_contains (G s₀) (i := 2 * i + 1) (by rw [n_eq]; omega_arith)
  obtain cH0 := coeff_contains (H s₀) (i := 2 * i) (by rw [n_eq]; omega_arith)
  obtain cH1 := coeff_contains (H s₀) (i := 2 * i + 1) (by rw [n_eq]; omega_arith)
  obtain cS : (polyRegion (S s₀)).Contains (S s₀ + BitVec.ofNat 64 (4 * i)) 4 :=
    Offset.contains_base _ (by omega_arith) (by omega_arith)
  obtain iR : ∀ {R : Region} {a : Addr} {n : Nat}, R ∈ s₀.rd ++ s₀.wr → R.Contains a n →
      InRegions (s.rd ++ s.wr) a n := fun hR hc => by rw [h.rd, h.wr]; exact ⟨_, hR, hc⟩
  obtain iW : ∀ {R : Region} {a : Addr} {n : Nat}, R ∈ s₀.wr → R.Contains a n → InRegions s.wr a n :=
    fun hR hc => by rw [h.wr]; exact ⟨_, hR, hc⟩
  -- The values read.
  obtain vF : ∀ j < 256, coeffAt s.mem (F s₀) j = BitVec.ofNat 32 ((fp s₀)[j]!).val := fun j hj => by
    rw [coeffAt_congr (bytes_frame h.frame (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.hf.symm) (by decide)) (by rw [n_eq]; exact hj), hm.f j hj]
    exact ofNat_val_eq (polyAt_val hp.redF (by rw [n_eq]; exact hj)).symm
  obtain vG : ∀ j < 256, coeffAt s.mem (G s₀) j = BitVec.ofNat 32 ((gp s₀)[j]!).val := fun j hj => by
    rw [coeffAt_congr (bytes_frame h.frame (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.hg.symm) (by decide)) (by rw [n_eq]; exact hj), hm.g j hj]
    exact ofNat_val_eq (polyAt_val hp.redG (by rw [n_eq]; exact hj)).symm
  obtain vH : ∀ j, 2 * i ≤ j → j < 256 → coeffAt s.mem (H s₀) j = BitVec.ofNat 32 ((ap s₀)[j]!).val :=
    fun j hl hj => by
      rw [h.coeff j hj, ite_eq_right (by omega_arith), hm.h j hj]
      exact ofNat_val_eq (polyAt_val hp.redH (by rw [n_eq]; exact hj)).symm
  obtain vS : (s.mem.readW (S s₀ + BitVec.ofNat 64 (4 * i)) 32).setWidth 64 = BitVec.ofNat 64 (gamma i).val := by
    rw [h.frame.readW cS (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.hs.symm)
      (by decide), hm.tab i hi, gammaTable_eq, gammas_getD hi,
      setWidth64_ofNat (by have := val_lt (gamma i); omega_arith)]
  refine WP.mono (body_ok h.a0 h.a1 h.a2 h.a3 h.a5 h.a6 h.t1
    (by rw [e0]; exact iR (by simp [hp.rd]) cF0) (by rw [e1]; exact iR (by simp [hp.rd]) cF1)
    (by rw [e0]; exact iR (by simp [hp.rd]) cG0) (by rw [e1]; exact iR (by simp [hp.rd]) cG1)
    (iR (by simp [hp.wr]) cS) (by rw [e0]; exact iW (by simp [hp.wr]) cH0)
    (by rw [e1]; exact iW (by simp [hp.wr]) cH1)
    (by rw [e0]; exact align4_add hp.alH _) (by rw [e1]; exact align4_add hp.alH _)
    (by rw [e0]; exact align4_add hp.alF _) (by rw [e1]; exact align4_add hp.alF _)
    (by rw [e0]; exact align4_add hp.alG _) (by rw [e1]; exact align4_add hp.alG _)
    (align4_add (by have := hp.alS; omega_using [this]) _))
    fun s' ⟨r3, r4, r5, r6, r8, r9, r11, kp, rd, wr, sp, m⟩ => ⟨⟨?_, ?_, ?_, ?_, r8, r9, ?_,
      fun r hr => (kp r hr).trans (h.kept r hr), rd.trans h.rd, wr.trans h.wr, sp.trans h.sp,
      ?_, ?_⟩, ?_⟩
  · rw [r3]; exact ptr_succ _ 8 i
  · rw [r4]; exact ptr_succ _ 8 i
  · rw [r5]; exact ptr_succ _ 8 i
  · rw [r6]; exact ptr_succ _ 4 i
  · rw [r11]; exact count_sub hi
  · rw [m, e1 (H s₀), e0 (H s₀)]
    exact (h.frame.writeW (List.mem_singleton_self _) _ cH0).writeW (List.mem_singleton_self _) _ cH1
  · rw [m, e1, e1, e1, e0, e0, e0, vS]
    show ∀ j < 256, coeffAt ((s.mem.writeW (coeffAddr (H s₀) (2 * i)) _).writeW _ _) _ j = _
    rw [← coeffAt_eq, ← coeffAt_eq, ← coeffAt_eq, ← coeffAt_eq, ← coeffAt_eq, ← coeffAt_eq,
      wide (vF _ (by omega_arith)), wide (vF _ (by omega_arith)),
      wide (vG _ (by omega_arith)), wide (vG _ (by omega_arith)),
      wide (vH _ (by omega_arith) (by omega_arith)), wide (vH _ (by omega_arith) (by omega_arith)), even_eq, red_mac, ← out_even s₀ hi, ← out_odd s₀ hi,
      show 2 * (i + 1) = 2 * i + 1 + 1 by omega_arith]
    exact coeff_one (a := 2 * i + 1) (by omega_arith) (coeff_one (a := 2 * i) (by omega_arith) h.coeff rfl) rfl
  · rw [r11, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
    exact count_nz hi (by decide)

/-! ## Setup and the end -/

/-- The table stored in `scratch`. -/
theorem setup_base {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table gammaTable .a3)) s₀ fun s =>
      Setup s₀ s.mem ∧ (∀ r, r ≠ .t0 → r ≠ .t2 → s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧
        s.sp = s₀.sp := by
  have fS := hp.fitS
  obtain wS : ∀ {o k : Nat}, o + k ≤ 1024 → InRegions s₀.wr (S s₀ + BitVec.ofNat 64 o) k := fun h => by
    rw [hp.wr]; exact ⟨_, by simp, Offset.contains_base _ h (by omega_arith)⟩
  have a8 : (s₀.gpr .a3).toNat % 8 = 0 := hp.alS
  refine WP.mono (table_ok gammaTable (by decide) (b := .a3) (by decide) (by decide) rfl (by omega_using [a8])
    fun k hk => wS (by omega_arith)) fun s₂ h₂ => ?_
  obtain fr : Frame [polyRegion (S s₀)] s₀.mem s₂.mem := by
    refine h₂.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    rw [List.mem_singleton] at hr; subst hr
    exact Ntt.sub_low _ (by omega_arith)
  refine ⟨⟨fun j hj => h₂.tab j hj, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, h₂.gpr, h₂.rd, h₂.wr,
    h₂.sp⟩
  · exact coeffAt_congr (bytes_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.fs) (by decide)) (by rw [n_eq]; exact hj)
  · exact coeffAt_congr (bytes_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.gs) (by decide)) (by rw [n_eq]; exact hj)
  · exact coeffAt_congr (bytes_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.hs) (by decide)) (by rw [n_eq]; exact hj)

theorem tail_ok {s : State} :
    WP isa (.block (constsM ++ ([.li .t1 128] : List Instr))) s
      fun s' => s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a1 = s.gpr .a1 ∧ s'.gpr .a2 = s.gpr .a2 ∧
        s'.gpr .a3 = s.gpr .a3 ∧ s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧ s'.gpr .t1 = 128 ∧
        (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
        s'.sp = s.sp := by
  simp only [constsM, loadM, liq, Nat.reduceLT, ite_false, List.cons_append, List.nil_append,
    Int.reduceSub, Int.reduceNeg, Int.cast_ofNat_Int]
  crun [kept, List.forall_mem_cons, List.not_mem_nil, false_imp_iff]
  all_goals decide

theorem setup_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table gammaTable .a3 ++ constsM ++ ([.li .t1 128] : List Instr))) s₀
      fun s => Setup s₀ s.mem ∧ Inv s₀ s.mem 0 s := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (setup_base hp) fun s₂ ⟨hm, e, rd, wr, sp⟩ => ?_
  refine WP.mono tail_ok fun s ⟨r3, r4, r5, r6, r8, r9, r11, kp, m, rd', wr', sp'⟩ => ?_
  rw [m]
  refine ⟨hm, ⟨by rw [r3, e .a0 (by decide) (by decide)]; simp, by rw [r4, e .a1 (by decide) (by decide)]; simp,
    by rw [r5, e .a2 (by decide) (by decide)]; simp, by rw [r6, e .a3 (by decide) (by decide)]; simp, r8, r9, r11,
    fun r hr => ?_, rd'.trans rd, wr'.trans wr, sp'.trans sp, by rw [m]; exact Frame.refl _ _,
    fun j _ => by rw [m]; rfl⟩⟩
  rw [kp r hr, e r (by revert r hr; decide) (by revert r hr; decide)]

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa multiplyAddNTTs s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧
      s.gpr .ra = s₀.gpr .ra ∧
      PolyIs s.mem (H s₀) (Spec.MlKem.add (ap s₀) (Spec.MlKem.multiplyNTTs (fp s₀) (gp s₀))) := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₁ ⟨hm, h₁⟩ => ?_)
  exact wp_loop_nz (Inv s₀ s₁.mem) (N := 128) (by decide) (fun i hi s h => step hp hm hi h)
    (fun s h => ⟨fun r hr => h.kept r (preserved_sub r hr), h.sp, h.kept .ra (by decide),
      polyIs_of_coeffAt fun j hj => by
        rw [h.coeff j (by rw [n_eq] at hj; exact hj), ite_eq_left (by rw [n_eq] at hj; omega_arith)]; rfl⟩) h₁

end VG.Proof.MlKem.RISCV64.Mul
