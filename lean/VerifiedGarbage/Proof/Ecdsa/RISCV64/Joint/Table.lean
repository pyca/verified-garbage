module

-- separate module: P-256's and P-384's joint ladders share it

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Verify
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.Comb.Main
public import VerifiedGarbage.Proof.Weierstrass.Joint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder

/-!
# ECDSA verification on RISC-V: the joint ladder's table and window

What the joint ladder (`Impl/Ecdsa/RISCV64/Verify.lean`) does for any curve
of `n` words:

* `copyTo_ok`, `storePt_ok`: a point's slots to an entry of the table, through
  `a6 = s0 + c.jt` (`wp_addAt`);
* `entPtr_ok`, `storeAt_ok`: the same for the windows' table loops
  (`Window.Cfg.entPtr`), `a6` at the entry the counter gives;
* `jstep`, `jp_zero`, `jp_top`: the points of the steps, `[u >>> 2 j]G +
  [v >>> 2 j]Q`;
* `window_ok`: the window's entry number `4 u_j + v_j`;
* `treeAt_ok`, `scanStep_ok`, `scansJ_ok`, `masks4_ok`: the entry to `E`, by
  the comb's tree of masks with its loads by `ldAt`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.Joint

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.Mont VG.Impl.Ecdsa.RISCV64 VG.Impl.Ecdsa.RISCV64.Verify
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdh.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Point mul onCurve)

/-! ## The table's stores -/

/-- `rd = base + v` (`addAt`). -/
theorem wp_addAt {s : State} {is : List Instr} {Q : State → Prop} {rd base : Reg} {v : Nat} (hv : v < 6141)
    (k : ∀ s', Upd s s' rd (s.gpr base + BitVec.ofNat 64 v) → WP isa (.block is) s' Q) :
    WP isa (.block (addAt rd base v ++ is)) s Q := by
  unfold addAt
  split
  · exact wp_addi (by omega_arith) k
  · split
    · rw [List.cons_append, List.singleton_append]
      refine wp_addi (imm := 2047) (by decide) fun s₁ u₁ => wp_addi (by omega_arith) fun s₂ u₂ => k s₂ ?_
      obtain u := u₁.twice u₂
      rwa [u₁.gpr, add_2047_add _ (by omega_arith)] at u
    · rw [List.cons_append, List.cons_append, List.singleton_append]
      refine wp_addi (imm := 2047) (by decide) fun s₁ u₁ => wp_addi (imm := 2047) (by decide) fun s₂ u₂ =>
        wp_addi (by omega_using [hv]) fun s₃ u₃ => k s₃ ?_
      obtain u := (u₁.twice u₂).twice u₃
      rwa [u₂.gpr, u₁.gpr, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
        show 2047 + (2047 + (v - 4094)) = v by omega_arith] at u

/-- `[a6 + o] = [s0 + a]`, through `t0`, for `a6 = s0 + J`. -/
theorem copyTo_ok : ∀ (k : Nat) {s : State} {base : Addr} {J o a : Nat},
    WsReg s base → s.gpr .a6 = base + BitVec.ofNat 64 J → o % 8 = 0 → a % 8 = 0 → J % 8 = 0 →
    J + o + 8 * k ≤ 8192 → o + 8 * k ≤ 4095 → a + 8 * k ≤ 4095 → a + 8 * k ≤ J →
    WP isa (.block (Window.Cfg.copyTo k o a)) s fun s' =>
      wordsVal s'.mem base (J + o) k = wordsVal s.mem base a k ∧ Rest [.t0] s s' ∧
      Outside base (J + o) (8 * k) s.mem s'.mem
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨rfl, Rest.refl _ _, Outside.refl _ _ _ _⟩
  | k + 1, s, base, J, o, a, hw, h6, ho8, ha8, hJ8, hJ, ho, ha, haJ => by
    have hn := hw.nowrap
    have hal := hw.al
    rw [Window.Cfg.copyTo, List.append_assoc]
    refine ldAt_ws hw (by omega_using [ha]) ha8 fun s₁ u₁ => ?_
    obtain K₁ := u₁.rest (ws := [.t0]) (by decide)
    obtain hw₁ := hw.of_rest K₁
    refine wp_sdAt (a := off base (J + o)) (by omega_using [ho]) (by decide)
      (by rw [u₁.other _ (by decide), h6, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
      (by simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [ho8, hJ8, hal])
      ⟨_, hw₁.wr, Offset.contains_base base (by omega_using [hJ]) (by omega_using [hJ])⟩ fun s₂ u₂ => ?_
    obtain K₂ : Rest [.t0] s s₂ := K₁.trans ((u₂.rest []).mono (by simp))
    obtain O₂ : Outside base (J + o) 8 s.mem s₂.mem := by
      rw [u₂.mem, u₁.mem]; exact writeW_outside _ _ _ (by omega_using [hJ])
    refine WP.mono (copyTo_ok k (hw.of_rest K₂) (J := J) (o := o + 8) (a := a + 8)
      (by rw [K₂.gpr _ (by decide), h6]) (by omega_using [ho8]) (by omega_using [ha8]) hJ8 (by omega_using [hJ]) (by omega_using [ho]) (by omega_using [ha]) (by omega_using [haJ]))
      fun s₃ ⟨e₃, K₃, O₃⟩ => ⟨?_, K₂.trans K₃,
        (O₂.mono (Nat.le_refl _) (by omega_using [])).trans (O₃.mono (by omega_using []) (by omega_using []))⟩
    rw [show J + (o + 8) = J + o + 8 by omega_using []] at e₃ O₃
    rw [wordsVal, wordsVal, O₃.word (by omega_using []) (by omega_using [hJ]), e₃, u₂.mem, u₁.mem, u₁.gpr,
      word_writeW_self]
    rw [(writeW_outside s.mem base (d := J + o) (word s.mem base a) (by omega_using [hJ])).wordsVal (d := a + 8) (k := k)
      (by omega_using [haJ]) (by omega_using [ha])]

/-- Entry `e` of the table from the point `p` in slots below byte 4095. -/
theorem storePt_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) {e : Nat} {p : Pt}
    (hJ : c.jt % 8 = 0 ∧ c.jt < 6141) (he : c.jt + Cfg.jb c * e + 24 * c.n ≤ 8192)
    (ho : Cfg.jb c * e + 24 * c.n ≤ 4095)
    (hx : p.x % 8 = 0 ∧ p.x + 8 * c.n ≤ 4095 ∧ p.x + 8 * c.n ≤ c.jt)
    (hy : p.y % 8 = 0 ∧ p.y + 8 * c.n ≤ 4095 ∧ p.y + 8 * c.n ≤ c.jt)
    (hz : p.z % 8 = 0 ∧ p.z + 8 * c.n ≤ 4095 ∧ p.z + 8 * c.n ≤ c.jt) :
    WP isa (.block (Cfg.storePt c e p)) s fun s' =>
      wordsVal s'.mem base (c.jt + Cfg.jb c * e) c.n = wordsVal s.mem base p.x c.n ∧
      wordsVal s'.mem base (c.jt + Cfg.jb c * e + 8 * c.n) c.n = wordsVal s.mem base p.y c.n ∧
      wordsVal s'.mem base (c.jt + Cfg.jb c * e + 16 * c.n) c.n = wordsVal s.mem base p.z c.n ∧
      Rest [.t0, .a6] s s' ∧ Outside base (c.jt + Cfg.jb c * e) (Cfg.jb c) s.mem s'.mem := by
  have hn := hw.nowrap
  have hjb : Cfg.jb c = 24 * c.n := rfl
  rw [Cfg.storePt]
  simp only [List.append_assoc]
  refine wp_addAt hJ.2 fun s₂ u₂ => ?_
  obtain r₂ : Rest [.t0, .a6] s s₂ := u₂.rest (by decide)
  obtain hw₂ := hw.of_rest r₂
  obtain h6 : s₂.gpr .a6 = base + BitVec.ofNat 64 c.jt := by rw [u₂.gpr, hw.s0]
  have m₂ : s₂.mem = s.mem := u₂.mem
  rw [hjb] at he ho ⊢
  obtain hE8 : 24 * c.n * e % 8 = 0 := by
    rw [show 24 = 8 * 3 from rfl, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod_right]
  refine WP.block_append (WP.mono (copyTo_ok c.n hw₂ (J := c.jt) (o := 24 * c.n * e) (a := p.x) h6 (by omega_using [hE8])
    hx.1 hJ.1 (by omega_using [he]) (by omega_using [ho]) (by omega_using [hx]) (by omega_using [hx])) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rest r₃
  refine WP.block_append (WP.mono (copyTo_ok c.n hw₃ (J := c.jt) (o := 24 * c.n * e + 8 * c.n) (a := p.y)
    (by rw [r₃.gpr _ (by decide), h6]) (by omega_using [hE8]) hy.1 hJ.1 (by omega_using [he]) (by omega_using [ho]) (by omega_using [hy]) (by omega_using [hy]))
    fun s₄ ⟨e₄, r₄, O₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  refine WP.mono (copyTo_ok c.n hw₄ (J := c.jt) (o := 24 * c.n * e + 16 * c.n) (a := p.z)
    (by rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), h6]) (by omega_using [hE8]) hz.1 hJ.1 (by omega_using [he]) (by omega_using [ho])
      (by omega_using [hz]) (by omega_using [hz]))
    fun s₅ ⟨e₅, r₅, O₅⟩ => ⟨?_, ?_, ?_, r₂.trans ((r₃.trans (r₄.trans r₅)).mono (by simp)), ?_⟩
  · rw [O₅.wordsVal (by omega_using []) (by omega_using [he]), O₄.wordsVal (by omega_using []) (by omega_using [he]), e₃, m₂]
  · rw [show c.jt + 24 * c.n * e + 8 * c.n = c.jt + (24 * c.n * e + 8 * c.n) by omega_using [],
      O₅.wordsVal (by omega_using []) (by omega_using [he]), e₄, O₃.wordsVal (by omega_using [hy]) (by omega_using [hy]), m₂]
  · rw [show c.jt + 24 * c.n * e + 16 * c.n = c.jt + (24 * c.n * e + 16 * c.n) by omega_using [], e₅,
      O₄.wordsVal (by omega_using [hz]) (by omega_using [hz]), O₃.wordsVal (by omega_using [hz]) (by omega_using [hz]), m₂]
  · rw [← m₂]
    exact ((O₃.mono (by omega_using []) (by omega_using [])).trans (O₄.mono (by omega_using []) (by omega_using []))).trans
      (O₅.mono (by omega_using []) (by omega_using []))

private theorem ofNat_sub64 {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [h, ha]

private theorem wp_mulW {is : List Instr} {s : State} {Q : State → Prop} {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n * s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.mul d n m :: is)) s Q :=
  WP.cons exec_mul (k _ (Upd.write _ _ _))

/-- `a6` at entry `e` of the table at `c.jt`, for `s1 = 15 - e` (the windows' table loops). -/
theorem entPtr_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) (hn : 24 * c.n < 2048) (hJ : c.jt < 6141)
    {e : Nat} (he : e ≤ 15) (h1 : s.gpr .s1 = BitVec.ofNat 64 (15 - e)) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Rest [.t0, .t1, .a6] s s' → s'.gpr .a6 = base + BitVec.ofNat 64 (c.jt + 24 * c.n * e) →
      s'.mem = s.mem → WP isa (.block is) s' Q) :
    WP isa (.block (Window.Cfg.entPtr c ++ is)) s Q := by
  simp only [Window.Cfg.entPtr, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_li (by decide) fun s₁ u₁ => wp_sub fun s₂ u₂ => wp_li (imm := Window.Cfg.eb c) hn fun s₃ u₃ =>
    wp_mulW fun s₄ u₄ => wp_addAt hJ fun s₅ u₅ => wp_add fun s₆ u₆ => k s₆ ?_ ?_ ?_
  · exact (u₁.rest (ws := [.t0, .t1, .a6]) (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans (u₆.rest (by decide))))))
  · rw [u₆.gpr, u₅.gpr, u₅.other .t0 (by decide), u₄.gpr, u₄.other .s5 (by decide), u₃.gpr, u₃.other .t1 (by decide),
      u₃.other .s5 (by decide), u₂.gpr, u₂.other .s5 (by decide), u₁.gpr, u₁.other .s1 (by decide), u₁.other .s5 (by decide),
      h1, hw.s0, ofNat_sub64 (by omega_using [he]) (by decide), Nat.sub_sub_self he, ← BitVec.ofNat_mul,
      show Window.Cfg.eb c = 24 * c.n from rfl, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- The point `p` in slots below the entry at `a6 = s0 + J` to it. -/
theorem storeAt_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) {J : Nat}
    (h6 : s.gpr .a6 = base + BitVec.ofNat 64 J) (hJ8 : J % 8 = 0) (hJ : J + 24 * c.n ≤ 8192) (hn : 24 * c.n ≤ 4095)
    {p : Pt} (hx : p.x % 8 = 0 ∧ p.x + 8 * c.n ≤ 4095 ∧ p.x + 8 * c.n ≤ J)
    (hy : p.y % 8 = 0 ∧ p.y + 8 * c.n ≤ 4095 ∧ p.y + 8 * c.n ≤ J)
    (hz : p.z % 8 = 0 ∧ p.z + 8 * c.n ≤ 4095 ∧ p.z + 8 * c.n ≤ J) :
    WP isa (.block (Window.Cfg.storeAt c p)) s fun s' =>
      wordsVal s'.mem base J c.n = wordsVal s.mem base p.x c.n ∧
      wordsVal s'.mem base (J + 8 * c.n) c.n = wordsVal s.mem base p.y c.n ∧
      wordsVal s'.mem base (J + 16 * c.n) c.n = wordsVal s.mem base p.z c.n ∧
      Rest [.t0] s s' ∧ Outside base J (24 * c.n) s.mem s'.mem := by
  have hn' := hw.nowrap
  rw [Window.Cfg.storeAt, List.append_assoc]
  refine WP.block_append (WP.mono (copyTo_ok c.n hw (J := J) (o := 0) (a := p.x) h6 (by decide) hx.1 hJ8
    (by omega_using [hJ]) (by omega_using [hn]) (by omega_using [hx]) (by omega_using [hx])) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
  rw [Nat.add_zero] at e₃ O₃
  obtain hw₃ := hw.of_rest r₃
  refine WP.block_append (WP.mono (copyTo_ok c.n hw₃ (J := J) (o := 8 * c.n) (a := p.y)
    (by rw [r₃.gpr _ (by decide), h6]) (by omega_using []) hy.1 hJ8 (by omega_using [hJ]) (by omega_using [hn])
    (by omega_using [hy]) (by omega_using [hy])) fun s₄ ⟨e₄, r₄, O₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  refine WP.mono (copyTo_ok c.n hw₄ (J := J) (o := 16 * c.n) (a := p.z)
    (by rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), h6]) (by omega_using []) hz.1 hJ8 (by omega_using [hJ])
    (by omega_using [hn]) (by omega_using [hz]) (by omega_using [hz]))
    fun s₅ ⟨e₅, r₅, O₅⟩ => ⟨?_, ?_, ?_, r₃.trans (r₄.trans r₅), ?_⟩
  · rw [O₅.wordsVal (by omega_using []) (by omega_using [hJ]), O₄.wordsVal (by omega_using []) (by omega_using [hJ]), e₃]
  · rw [O₅.wordsVal (by omega_using []) (by omega_using [hJ]), e₄, O₃.wordsVal (by omega_using [hy]) (by omega_using [hy])]
  · rw [e₅, O₄.wordsVal (by omega_using [hz]) (by omega_using [hz]), O₃.wordsVal (by omega_using [hz]) (by omega_using [hz])]
  · exact ((O₃.mono (by omega_using []) (by omega_using [])).trans (O₄.mono (by omega_using []) (by omega_using []))).trans
      (O₅.mono (by omega_using []) (by omega_using []))

/-- `[s0 + a] = [a6 + o]`, through `t0`, for `a6 = s0 + J`: the entry's words below it. -/
theorem copyFrom_ok : ∀ (k : Nat) {s : State} {base : Addr} {J o a : Nat},
    WsReg s base → s.gpr .a6 = base + BitVec.ofNat 64 J → o % 8 = 0 → a % 8 = 0 → J % 8 = 0 →
    J + o + 8 * k ≤ 8192 → o + 8 * k ≤ 4095 → a + 8 * k ≤ 4095 → a + 8 * k ≤ J →
    WP isa (.block (Verify.Cfg.copyFrom k o a)) s fun s' =>
      wordsVal s'.mem base a k = wordsVal s.mem base (J + o) k ∧ Rest [.t0] s s' ∧
      Outside base a (8 * k) s.mem s'.mem
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨rfl, Rest.refl _ _, Outside.refl _ _ _ _⟩
  | k + 1, s, base, J, o, a, hw, h6, ho8, ha8, hJ8, hJ, ho, ha, haJ => by
    have hn := hw.nowrap
    have hal := hw.al
    rw [Verify.Cfg.copyFrom, List.append_assoc]
    refine wp_ldAt (a := off base (J + o)) (by omega_using [ho])
      (by rw [h6, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
      (by simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [ho8, hJ8, hal])
      ⟨_, List.mem_append_right _ hw.wr, Offset.contains_base base (by omega_using [hJ]) (by omega_using [hJ])⟩
      fun s₁ u₁ => ?_
    obtain K₁ := u₁.rest (ws := [.t0]) (by decide)
    obtain hw₁ := hw.of_rest K₁
    refine sdAt_ws hw₁ (by decide) (by omega_using [ha]) ha8 fun s₂ u₂ => ?_
    obtain K₂ : Rest [.t0] s s₂ := K₁.trans ((u₂.rest []).mono (by simp))
    obtain O₂ : Outside base a 8 s.mem s₂.mem := by
      rw [u₂.mem, u₁.mem]; exact writeW_outside _ _ _ (by omega_using [ha])
    refine WP.mono (copyFrom_ok k (hw.of_rest K₂) (J := J) (o := o + 8) (a := a + 8)
      (by rw [K₂.gpr _ (by decide), h6]) (by omega_using [ho8]) (by omega_using [ha8]) hJ8 (by omega_using [hJ])
      (by omega_using [ho]) (by omega_using [ha]) (by omega_using [haJ]))
      fun s₃ ⟨e₃, K₃, O₃⟩ => ⟨?_, K₂.trans K₃,
        (O₂.mono (Nat.le_refl _) (by omega_using [])).trans (O₃.mono (by omega_using []) (by omega_using []))⟩
    rw [show J + (o + 8) = J + o + 8 by omega_using []] at e₃
    rw [wordsVal, wordsVal, O₃.word (by omega_using []) (by omega_using [ha]), e₃, u₂.mem, u₁.mem, u₁.gpr,
      word_writeW_self, ← word]
    rw [(writeW_outside s.mem base (d := a) (word s.mem base (J + o)) (by omega_using [ha])).wordsVal (d := J + o + 8) (k := k)
      (by omega_using [haJ]) (by omega_using [hJ])]

/-- `a6` at entry `e` of the table at `c.jt`, for the register `r` holding `e`. -/
theorem entAt_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) (hn : 24 * c.n < 2048) (hJ : c.jt < 6141)
    {r : Reg} (hr : r ≠ .t1) {e : Nat} (h1 : s.gpr r = BitVec.ofNat 64 e) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Rest [.t1, .a6] s s' → s'.gpr .a6 = base + BitVec.ofNat 64 (c.jt + 24 * c.n * e) →
      s'.mem = s.mem → WP isa (.block is) s' Q) :
    WP isa (.block (Verify.Cfg.entAt c r ++ is)) s Q := by
  simp only [Verify.Cfg.entAt, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_li (imm := Verify.Cfg.jb c) hn fun s₁ u₁ =>
    wp_mulW fun s₂ u₂ => wp_addAt hJ fun s₃ u₃ => wp_add fun s₄ u₄ => k s₄ ?_ ?_ ?_
  · exact (u₁.rest (ws := [.t1, .a6]) (by decide)).trans ((u₂.rest (by decide)).trans
      ((u₃.rest (by decide)).trans (u₄.rest (by decide))))
  · rw [u₄.gpr, u₃.gpr, u₃.other .t1 (by decide), u₂.gpr, u₂.other .s5 (by decide), u₁.gpr, u₁.other r hr,
      u₁.other .s5 (by decide), h1, hw.s0, ← BitVec.ofNat_mul,
      show Verify.Cfg.jb c = 24 * c.n from rfl, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- The entry at `a6 = s0 + J` to the point `p` in slots below it. -/
theorem loadAt_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) {J : Nat}
    (h6 : s.gpr .a6 = base + BitVec.ofNat 64 J) (hJ8 : J % 8 = 0) (hJ : J + 24 * c.n ≤ 8192) (hn : 24 * c.n ≤ 4095)
    {p : Pt} (hx : p.x % 8 = 0 ∧ p.x + 8 * c.n ≤ 4095 ∧ p.x + 8 * c.n ≤ J)
    (hy : p.y % 8 = 0 ∧ p.y + 8 * c.n ≤ 4095 ∧ p.y + 8 * c.n ≤ J)
    (hz : p.z % 8 = 0 ∧ p.z + 8 * c.n ≤ 4095 ∧ p.z + 8 * c.n ≤ J)
    (hxy : p.x + 8 * c.n ≤ p.y ∨ p.y + 8 * c.n ≤ p.x) (hxz : p.x + 8 * c.n ≤ p.z ∨ p.z + 8 * c.n ≤ p.x)
    (hyz : p.y + 8 * c.n ≤ p.z ∨ p.z + 8 * c.n ≤ p.y) :
    WP isa (.block (Verify.Cfg.loadAt c p)) s fun s' =>
      wordsVal s'.mem base p.x c.n = wordsVal s.mem base J c.n ∧
      wordsVal s'.mem base p.y c.n = wordsVal s.mem base (J + 8 * c.n) c.n ∧
      wordsVal s'.mem base p.z c.n = wordsVal s.mem base (J + 16 * c.n) c.n ∧
      Rest [.t0] s s' ∧ Unch base [(p.x, 8 * c.n), (p.y, 8 * c.n), (p.z, 8 * c.n)] s.mem s'.mem := by
  have hn' := hw.nowrap
  rw [Verify.Cfg.loadAt, List.append_assoc]
  refine WP.block_append (WP.mono (copyFrom_ok c.n hw (J := J) (o := 0) (a := p.x) h6 (by decide) hx.1 hJ8
    (by omega_using [hJ]) (by omega_using [hn]) (by omega_using [hx]) (by omega_using [hx])) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
  rw [Nat.add_zero] at e₃
  obtain hw₃ := hw.of_rest r₃
  refine WP.block_append (WP.mono (copyFrom_ok c.n hw₃ (J := J) (o := 8 * c.n) (a := p.y)
    (by rw [r₃.gpr _ (by decide), h6]) (by omega_using []) hy.1 hJ8 (by omega_using [hJ]) (by omega_using [hn])
    (by omega_using [hy]) (by omega_using [hy])) fun s₄ ⟨e₄, r₄, O₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  refine WP.mono (copyFrom_ok c.n hw₄ (J := J) (o := 16 * c.n) (a := p.z)
    (by rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), h6]) (by omega_using []) hz.1 hJ8 (by omega_using [hJ])
    (by omega_using [hn]) (by omega_using [hz]) (by omega_using [hz]))
    fun s₅ ⟨e₅, r₅, O₅⟩ => ⟨?_, ?_, ?_, r₃.trans (r₄.trans r₅), ?_⟩
  · rw [O₅.wordsVal (by omega_using [hxz]) (by omega_using [hx]), O₄.wordsVal (by omega_using [hxy]) (by omega_using [hx]), e₃]
  · rw [O₅.wordsVal (by omega_using [hyz]) (by omega_using [hy]), e₄, O₃.wordsVal (d := J + 8 * c.n) (by omega_using [hx]) (by omega_using [hJ])]
  · rw [e₅, O₄.wordsVal (d := J + 16 * c.n) (by omega_using [hy]) (by omega_using [hJ]),
      O₃.wordsVal (d := J + 16 * c.n) (by omega_using [hx]) (by omega_using [hJ])]
  · exact (O₃.unch.trans O₄.unch).trans O₅.unch

/-! ## The points -/

section
variable {C : Spec.Weierstrass.Curve}

/-- Entry `4 a + b`: `[a]G + [b]Q`. -/
def ent (G Q : Point C) (a b : Nat) : Point C := Spec.Weierstrass.add (mul a G) (mul b Q)

/-- `R` before window `j - 1`: `[u >>> 2 j]G + [v >>> 2 j]Q`. -/
def jp (G Q : Point C) (u v j : Nat) : Point C := ent G Q (u >>> (2 * j)) (v >>> (2 * j))

theorem ent_curve (hL : Law C) {G Q : Point C} (hG : onCurve C G = true) (hQ : onCurve C Q = true)
    (a b : Nat) : onCurve C (ent G Q a b) = true :=
  hL.onCurve_add (hL.onCurve_mul hG _) (hL.onCurve_mul hQ _)

theorem shr_two (u j : Nat) : u >>> (2 * j) = 4 * (u >>> (2 * (j + 1))) + (u >>> (2 * j)) % 4 := by
  rw [show 2 * (j + 1) = 2 * j + 2 by omega_using [], Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (u >>> (2 * j)) 2]
  omega_using []

/-- A step: `4 R + E`, for `R` before the window and `E` its entry, is `R`
after it. -/
theorem jstep (hL : Law C) {G Q : Point C} (hG : onCurve C G = true) (hQ : onCurve C Q = true) (u v j : Nat) :
    Spec.Weierstrass.add
      (Spec.Weierstrass.add (Spec.Weierstrass.add (jp G Q u v (j + 1)) (jp G Q u v (j + 1)))
        (Spec.Weierstrass.add (jp G Q u v (j + 1)) (jp G Q u v (j + 1))))
      (ent G Q ((u >>> (2 * j)) % 4) ((v >>> (2 * j)) % 4)) = jp G Q u v j := by
  obtain eu := shr_two u j
  obtain ev := shr_two v j
  generalize (u >>> (2 * j)) % 4 = a at eu ⊢
  generalize (v >>> (2 * j)) % 4 = b at ev ⊢
  rw [show jp G Q u v j = ent G Q (u >>> (2 * j)) (v >>> (2 * j)) from rfl, eu, ev]
  simp only [jp]
  generalize u >>> (2 * (j + 1)) = m
  generalize v >>> (2 * (j + 1)) = n
  obtain hX := ent_curve hL hG hQ m n
  obtain hE := ent_curve hL hG hQ a b
  obtain h2 := hL.onCurve_add hX hX
  obtain h4 := hL.onCurve_add h2 h2
  obtain ⟨M, _, f, hf⟩ := hL.group
  apply hf.inj (hL.onCurve_add h4 hE) (ent_curve hL hG hQ _ _)
  simp only [ent] at *
  rw [hf.add h4 hE, hf.add h2 h2, hf.add hX hX, hf.add (hL.onCurve_mul hG _) (hL.onCurve_mul hQ _),
    hf.add (hL.onCurve_mul hG _) (hL.onCurve_mul hQ _), hf.add (hL.onCurve_mul hG _) (hL.onCurve_mul hQ _),
    hf.mul hG, hf.mul hQ, hf.mul hG, hf.mul hQ, hf.mul hG, hf.mul hQ]
  obtain hu : ((4 * m + a : Nat) : Int) = m + m + m + m + a := by omega_using []
  obtain hv : ((4 * n + b : Nat) : Int) = n + n + n + n + b := by omega_using []
  rw [hu, hv]
  simp only [Lean.Grind.IntModule.add_zsmul]
  grind

/-- After the last window: `[u]G + [v]Q`. -/
theorem jp_zero (G Q : Point C) (u v : Nat) : jp G Q u v 0 = Spec.Weierstrass.add (mul u G) (mul v Q) := by
  simp only [jp, ent, Nat.mul_zero, Nat.shiftRight_zero]

/-- Before the first: `O`. -/
theorem jp_top (G Q : Point C) {n u v : Nat} (hu : u < 2 ^ (64 * n)) (hv : v < 2 ^ (64 * n)) :
    jp G Q u v (32 * n) = .infinity := by
  obtain h0 : ∀ (k : Nat) (X : Point C), k < 2 ^ (64 * n) → mul (k >>> (2 * (32 * n))) X = .infinity := fun k X hk => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by rw [show 2 * (32 * n) = 64 * n by omega_using []]; exact hk),
      Spec.Weierstrass.mul]; rfl
  simp only [jp, ent, h0 u G hu, h0 v Q hv]
  rfl

end

/-! ## The window -/

/-- Two bits of `u` at `r = 2 j mod 64` in `x`: `(u >>> 2 j) mod 4`. -/
theorem two_bits (x : BitVec 64) (u : Nat) {j : Nat} (h0 : x.getLsbD (2 * j % 64) = u.testBit (2 * j))
    (h1 : x.getLsbD (2 * j % 64 + 1) = u.testBit (2 * j + 1)) :
    (x >>> (2 * j % 64)) &&& BitVec.ofInt 64 3 = BitVec.ofNat 64 ((u >>> (2 * j)) % 4) := by
  rw [show (u >>> (2 * j)) % 4 = (u >>> (2 * j)) % 2 ^ 2 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, show (BitVec.ofInt 64 3) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  have : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega_using []
  rcases this with rfl | rfl | h
  · simp only [Nat.add_zero, h0]; simp
  · simp only [h1]; simp [Nat.add_comm]
  · simp [show ¬ i < 2 by omega_using [h]]

theorem combine4 : ∀ a < 4, ∀ b < 4, (BitVec.ofNat 64 a <<< 2) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (4 * a + b) := by
  decide

/-- The window's entry number, `4 u_j + v_j`, into `t2`, for `j` in `s1`. -/
theorem window_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) {j : Nat} (hj : j < 32 * c.n)
    (hU : c.sl UU + 8 * c.n ≤ 4096) (hV : c.sl VV + 8 * c.n ≤ 4096)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 j) :
    WP isa (.block (Cfg.window c)) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (4 * ((wordsVal s.mem base (c.sl UU) c.n >>> (2 * j)) % 4) +
        (wordsVal s.mem base (c.sl VV) c.n >>> (2 * j)) % 4) ∧
      Rest [.t0, .t1, .t2, .t3] s s' ∧ s'.mem = s.mem := by
  have hn := hw.nowrap
  have hal := hw.al
  obtain hq : j / 32 < c.n := by omega_using [hj]
  obtain hU8 : c.sl UU % 8 = 0 := by simp only [Cfg.sl, slot, UU]; omega_using []
  obtain hV8 : c.sl VV % 8 = 0 := by simp only [Cfg.sl, slot, VV]; omega_using []
  rw [Cfg.window]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_srl (by decide) fun s₁ u₁ => wp_sll (by decide) fun s₂ u₂ => wp_add fun s₃ u₃ => ?_
  obtain e₃' : s₃.gpr .t1 = base + BitVec.ofNat 64 (8 * (j / 32)) := by
    rw [u₃.gpr, u₂.gpr, u₂.other .s5 (by decide), u₁.gpr, u₁.other .s5 (by decide), hw.s0, h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by omega_using [hj, hU] : j < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega_using [hj, hU] : j / 32 * 8 < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega_using [hj, hU] : 8 * (j / 32) < 18446744073709551616)]
    omega_using []
  obtain e₃ : ∀ d, s₃.gpr .t1 + BitVec.ofNat 64 d = off base (d + 8 * (j / 32)) := by
    intro d
    rw [e₃', BitVec.add_assoc, BitVec.ofNat_add_ofNat, off, Nat.add_comm]
  obtain r₃ : Rest [.t1] s s₃ := (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans (u₃.rest (by decide)))
  obtain m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  obtain inr : ∀ d, d + 8 ≤ 8192 → InRegions (s₃.rd ++ s₃.wr) (off base d) 8 := fun d hd =>
    ⟨_, List.mem_append_right _ (r₃.wr ▸ hw.wr), Offset.contains_base base hd (by omega_using [hd])⟩
  obtain alg : ∀ d, d % 8 = 0 → d < 8192 → (off base d).toNat % 8 = 0 := fun d h8 hd => by
    simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hal, h8]
  refine wp_ldAt (by omega_using [hj, hU]) (e₃ (c.sl UU)) (alg _ (by omega_using [hU8]) (by omega_using [hj, hU]))
    (inr _ (by omega_using [hj, hU])) fun s₄ u₄ => ?_
  refine wp_ldAt (by omega_using [hj, hV]) (by rw [u₄.other .t1 (by decide)]; exact e₃ (c.sl VV))
    (alg _ (by omega_using [hV8]) (by omega_using [hj, hV])) (by rw [u₄.rd, u₄.wr]; exact inr _ (by omega_using [hj, hV]))
    fun s₅ u₅ => ?_
  refine wp_sll (by decide) fun s₆ u₆ => wp_srlReg fun s₇ u₇ => wp_srlReg fun s₈ u₈ => ?_
  refine wp_andi (by decide) fun s₉ u₉ => wp_andi (by decide) fun s₁₀ u₁₀ => wp_sll (by decide) fun s₁₁ u₁₁ => ?_
  refine wp_or fun s₁₂ u₁₂ => WP.block_nil ⟨?_, ?_, ?_⟩
  · have t0₆ : (s₆.gpr .t0).toNat % 64 = 2 * j % 64 := by
      rw [u₆.gpr, u₅.other .s1 (by decide), u₄.other .s1 (by decide), r₃.gpr .s1 (by decide), h1,
        BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      simp only [Nat.shiftLeft_eq, Nat.reducePow]
      omega_using []
    obtain t0₇ : (s₇.gpr .t0).toNat % 64 = 2 * j % 64 := by rw [u₇.other .t0 (by decide)]; exact t0₆
    obtain hu := two_bits (s₄.gpr .t2) (wordsVal s.mem base (c.sl UU) c.n) (j := j)
      (by
        rw [u₄.gpr, m₃, BitVec.getLsbD, ← testBit_wordsVal s.mem base c.n (c.sl UU) (2 * j) (by omega_using [hj]),
          show 2 * j / 64 = j / 32 by omega_using [], Nat.add_comm])
      (by
        rw [u₄.gpr, m₃, BitVec.getLsbD, show 2 * j % 64 + 1 = (2 * j + 1) % 64 by omega_using [],
          ← testBit_wordsVal s.mem base c.n (c.sl UU) (2 * j + 1) (by omega_using [hj]),
          show (2 * j + 1) / 64 = j / 32 by omega_using [], Nat.add_comm])
    obtain hv := two_bits (s₅.gpr .t3) (wordsVal s.mem base (c.sl VV) c.n) (j := j)
      (by
        rw [u₅.gpr, u₄.mem, m₃, BitVec.getLsbD, ← testBit_wordsVal s.mem base c.n (c.sl VV) (2 * j) (by omega_using [hj]),
          show 2 * j / 64 = j / 32 by omega_using [], Nat.add_comm])
      (by
        rw [u₅.gpr, u₄.mem, m₃, BitVec.getLsbD, show 2 * j % 64 + 1 = (2 * j + 1) % 64 by omega_using [],
          ← testBit_wordsVal s.mem base c.n (c.sl VV) (2 * j + 1) (by omega_using [hj]),
          show (2 * j + 1) / 64 = j / 32 by omega_using [], Nat.add_comm])
    obtain a₁₀ : s₁₀.gpr .t2 = BitVec.ofNat 64 ((wordsVal s.mem base (c.sl UU) c.n >>> (2 * j)) % 4) := by
      rw [u₁₀.other .t2 (by decide), u₉.gpr, u₈.other .t2 (by decide), u₇.gpr, t0₆, u₆.other .t2 (by decide),
        u₅.other .t2 (by decide), hu]
    obtain b₁₀ : s₁₀.gpr .t3 = BitVec.ofNat 64 ((wordsVal s.mem base (c.sl VV) c.n >>> (2 * j)) % 4) := by
      rw [u₁₀.gpr, u₉.other .t3 (by decide), u₈.gpr, t0₇, u₇.other .t3 (by decide), u₆.other .t3 (by decide), hv]
    rw [u₁₂.gpr, u₁₁.gpr, u₁₁.other .t3 (by decide), a₁₀, b₁₀]
    exact combine4 _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
  · exact (r₃.mono (by decide)).trans ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans
      ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans ((u₈.rest (by decide)).trans
        ((u₉.rest (by decide)).trans ((u₁₀.rest (by decide)).trans ((u₁₁.rest (by decide)).trans
          (u₁₂.rest (by decide))))))))))
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, m₃]

/-! ## The entry -/

open VG.Proof.Ecdsa.RISCV64.Comb (wp_pick mod_two_pow_succ' maskOfBit_ok upd_keep)
open VG.Impl.Ecdsa.RISCV64.Comb (maskReg treeRegs treeAt scanStep scans)

/-- `tree_ok` for `treeAt`, whose loads reach offsets up to 4094. -/
theorem treeAt_ok (base : Reg) (stride : Nat) (t : Nat) (L : Nat) :
    ∀ (o : Nat) (a : Reg) (rs : List Reg) (s : State),
    L ≤ rs.length → (a :: rs).Nodup → (∀ r ∈ a :: rs, r ≠ base ∧ ∀ c < L, r ≠ maskReg c) →
    (∀ c < L, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    o + stride * (2 ^ L - 1) < 4095 →
    (∀ e < 2 ^ L, (s.gpr base + BitVec.ofNat 64 (o + stride * e)).toNat % 8 = 0 ∧
      InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (o + stride * e)) 8) →
    WP isa (.block (treeAt base stride L o (a :: rs))) s fun s' =>
      s'.gpr a = s.mem.readW (s.gpr base + BitVec.ofNat 64 (o + stride * (t % 2 ^ L))) 64 ∧
      Keep (a :: rs) s s' ∧ s'.mem = s.mem := by
  induction L with
  | zero =>
    intro o a rs s _ _ hne _ ho hal
    obtain h0 := hal 0 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    unfold treeAt
    rw [← List.append_nil (ldAt a base o)]
    refine wp_ldAt (by omega_using [ho]) rfl h0.1 h0.2 fun s' u => WP.block_nil ⟨?_, (upd_keep u).mono (by simp), u.mem⟩
    rw [u.gpr, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero]
  | succ L ih =>
    intro o a rs s hlen hnd hne hm ho hal
    obtain ⟨b, rs, rfl⟩ : ∃ b rs', rs = b :: rs' := by
      cases rs with
      | nil => simp at hlen
      | cons b rs' => exact ⟨b, rs', rfl⟩
    simp only [List.length_cons] at hlen
    obtain hab : a ≠ b := fun e => by subst e; simp at hnd
    obtain hb := hne b (by simp)
    obtain hp : stride * 2 ^ L ≤ stride * (2 ^ (L + 1) - 1) := by
      apply Nat.mul_le_mul_left; rw [Nat.pow_succ]; have := Nat.two_pow_pos L; omega_using []
    obtain hp' : stride * (2 ^ L - 1) ≤ stride * 2 ^ L := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    unfold treeAt
    rw [WP.block_append_iff, WP.block_append_iff]
    -- The low half, into `a`.
    refine WP.mono (ih o a (b :: rs) s (by simp; omega_using [hlen]) hnd
      (fun r hr => ⟨(hne r hr).1, fun c hc => (hne r hr).2 c (by omega_using [hc])⟩)
      (fun c hc => hm c (by omega_using [hc])) (by omega_using [ho, hp, hp'])
      (fun e he => hal e (by rw [Nat.pow_succ]; omega_using [he]))) fun s₁ ⟨ta, tk, tm⟩ => ?_
    obtain tep : s₁.gpr base = s.gpr base := tk.gpr (by simpa using fun h => (hne base h).1 rfl)
    have tmk (c : Nat) (hc : c < L + 1) : s₁.gpr (maskReg c) = s.gpr (maskReg c) :=
      tk.gpr fun h => (hne _ h).2 c hc rfl
    -- The high half, into `b`.
    obtain hp2 : stride * 2 ^ L + stride * (2 ^ L - 1) = stride * (2 ^ (L + 1) - 1) := by
      rw [← Nat.mul_add, Nat.pow_succ]; congr 1; have := Nat.two_pow_pos L; omega_using []
    refine WP.mono (ih (o + stride * 2 ^ L) b rs s₁ (by omega_using [hlen]) (List.nodup_cons.mp hnd).2
      (fun r hr => ⟨(hne r (by simp [hr])).1, fun c hc => (hne r (by simp [hr])).2 c (by omega_using [hc])⟩)
      (fun c hc => by rw [tmk c (by omega_using [hc])]; exact hm c (by omega_using [hc])) (by omega_using [ho, hp2])
      (fun e he => by
        rw [tep, tk.2.1, tk.2.2, show o + stride * 2 ^ L + stride * e = o + stride * (2 ^ L + e) by
          rw [Nat.mul_add, Nat.add_assoc]]
        exact hal _ (by rw [Nat.pow_succ]; omega_using [he]))) fun s₂ ⟨ub, uk, um⟩ => ?_
    obtain ua : s₂.gpr a = s₁.gpr a := uk.gpr (List.nodup_cons.mp hnd).1
    obtain umk : s₂.gpr (maskReg L) = maskOf (t.testBit L) := by
      rw [uk.gpr fun h => (hne _ (by simp [h])).2 L (by omega_using []) rfl, tmk L (by omega_using []), hm L (by omega_using [])]
    obtain hbm : b ≠ maskReg L := hb.2 L (by omega_using [])
    -- The selection by bit `L`.
    refine wp_pick hab hbm umk fun s₃ va vk vm => WP.block_nil ⟨?_, ?_, by rw [vm, um, tm]⟩
    · rw [va, ub, ua, ta, tep, tm, mod_two_pow_succ']
      split
      · rw [Nat.mul_add, Nat.add_assoc]
      · rw [Nat.zero_add]
    · exact ((tk.trans uk).trans vk).mono (fun r hr => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with ((h | h | h) | h | h) | h | h <;> simp only [h, true_or, or_true])

/-- The registers `scans` writes. -/
abbrev scanRegs : List Reg := treeRegs ++ [.a0, .a6, .a7]

/-- What `scans` needs of the `2 ^ L` entries at `A`: the quadwords aligned
and readable, and past the `k` it writes at `base + o`. -/
structure ScanTab (base A : Addr) (L stride k o : Nat) (s : State) : Prop where
  al : ∀ q < k, ∀ e < 2 ^ L, (A + BitVec.ofNat 64 (8 * q + stride * e)).toNat % 8 = 0
  rd : ∀ q < k, ∀ e < 2 ^ L, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (8 * q + stride * e)) 8
  far : ∀ q < k, ∀ e < 2 ^ L, ∀ b < 8,
    o + 8 * k ≤ ofs base (A + BitVec.ofNat 64 (8 * q + stride * e) + BitVec.ofNat 64 b)

/-- While the entry's quadwords are selected, `j` of the `k` left. -/
structure ScanInv (base A : Addr) (L stride k o t : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  le : j ≤ k
  a0 : s.gpr .a0 = A + BitVec.ofNat 64 (8 * (k - j))
  a7 : s.gpr .a7 = base + BitVec.ofNat 64 (o + 8 * (k - j))
  a6 : s.gpr .a6 = BitVec.ofNat 64 j
  val : ∀ q < k - j,
    word s.mem base (o + 8 * q) = s₀.mem.readW (A + BitVec.ofNat 64 (8 * q + stride * (t % 2 ^ L))) 64
  out : Outside base o (8 * (k - j)) s₀.mem s.mem
  rest : Rest scanRegs s₀ s

theorem scanReg_ne : ∀ r ∈ treeRegs, r ≠ .a0 ∧ ∀ c < 5, r ≠ maskReg c := by decide

theorem scanMask_ne : ∀ c < 5, maskReg c ∉ scanRegs := by decide

/-- One quadword of entry `t % 2 ^ L`. -/
theorem scanStep_ok {base A : Addr} {L stride k o t : Nat} (hL : L ≤ 5) (hS : stride * (2 ^ L - 1) < 4095)
    (ho8 : o % 8 = 0) (ho : o + 8 * k ≤ 8192) {s₀ : State} (hw : WsReg s₀ base)
    (hT : ScanTab base A L stride k o s₀)
    (hm : ∀ c < L, s₀.gpr (maskReg c) = maskOf (t.testBit c)) {j : Nat} (h1 : 1 ≤ j) {s : State}
    (hI : ScanInv base A L stride k o t s₀ j s) :
    WP isa (.block (scanStep L stride)) s (ScanInv base A L stride k o t s₀ (j - 1)) := by
  have hn := hw.nowrap
  have hal := hw.al
  have hle := hI.le
  generalize hq : k - j = q at hI
  obtain ⟨-, ha0, ha7, ha6, hv, hO, hR⟩ := hI
  rw [hq] at ha0 ha7 hv hO
  obtain hqn : q < k := by omega_using [hq, h1, hle]
  obtain hq' : k - (j - 1) = q + 1 := by omega_using [hq, h1, hle]
  obtain hwr : (⟨base, 8192⟩ : Region) ∈ s.wr := by rw [hR.wr]; exact hw.wr
  obtain hm' : ∀ c < L, s.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
    rw [hR.gpr _ (scanMask_ne c (by omega_using [hc, hL]))]
    exact hm c hc
  obtain ea : ∀ e, s.gpr .a0 + BitVec.ofNat 64 (0 + stride * e) = A + BitVec.ofNat 64 (8 * q + stride * e) := by
    intro e; rw [ha0, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.zero_add]
  unfold scanStep
  refine WP.block_append (WP.mono (WP.rdwr (treeAt_ok .a0 stride t L 0 .t0 [.t1, .t2, .t3, .t4, .t5, .t6] s
    (by simp only [List.length_cons, List.length_nil]; omega_using [hL]) (by decide)
    (fun r hr => ⟨(scanReg_ne r hr).1, fun c hc => (scanReg_ne r hr).2 c (by omega_using [hc, hL])⟩)
    hm' (by omega_using [hS])
    (fun e he => by rw [ea, hR.rd, hR.wr]; exact ⟨hT.al q hqn e he, hT.rd q hqn e he⟩)))
    fun s₁ ⟨⟨v₁, k₁, m₁⟩, rd₁, wr₁, sp₁⟩ => ?_)
  refine wp_sd (a := off base (o + 8 * q)) (by decide)
    (by rw [k₁.gpr (by decide), ha7, off]; exact BitVec.add_zero _)
    (by simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hal, ho8])
    ⟨_, by rw [wr₁]; exact hwr, Offset.contains_base base (by omega_using [ho, hqn])
      (by omega_using [ho, hqn])⟩ fun s₂ u₂ => ?_
  refine wp_addi (imm := 8) (by decide) fun s₃ u₃ => wp_addi (imm := 8) (by decide) fun s₄ u₄ => ?_
  refine WP.cons (exec_addi (by decide)) (WP.block_nil ?_)
  obtain u₅ := Upd.write s₄ .a6 (s₄.gpr .a6 + BitVec.ofInt 64 (-1))
  generalize s₄.write .a6 (s₄.gpr .a6 + BitVec.ofInt 64 (-1)) = s₅ at u₅ ⊢
  obtain m₅ : s₅.mem = s.mem.writeW (off base (o + 8 * q))
      (s.mem.readW (A + BitVec.ofNat 64 (8 * q + stride * (t % 2 ^ L))) 64) := by
    rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁, v₁, ea]
  obtain O₅ : Outside base (o + 8 * q) 8 s.mem s₅.mem := by
    rw [m₅]; exact writeW_outside _ _ _ (by omega_using [ho, hqn])
  obtain g : ∀ r, r ∉ treeRegs → s₂.gpr r = s.gpr r := fun r hr => by
    rw [u₂.gpr, k₁.gpr (by simpa only [treeRegs] using hr)]
  refine ⟨by omega_using [hle], ?_, ?_, ?_, ?_, ?_, hR.trans ?_⟩
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, g _ (by decide), ha0, hq', BitVec.add_assoc,
      BitVec.ofNat_add_ofNat]
    rfl
  · rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), g _ (by decide), ha7, hq', BitVec.add_assoc,
      BitVec.ofNat_add_ofNat]
    rfl
  · rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), g _ (by decide), ha6, ofNat_pred64 h1]
  · rw [hq']
    intro i hi
    by_cases hin : i < q
    · rw [O₅.word (by omega_using [hin]) (by omega_using [ho, hqn, hin]), hv i hin]
    · obtain rfl : i = q := by omega_using [hi, hin]
      rw [m₅, word_writeW_self]
      exact (Mem.readW_congr fun b hb => (hO _ (.inr (Nat.le_trans (by omega_using [hqn])
        (hT.far i hqn _ (Nat.mod_lt _ (Nat.two_pow_pos L)) b hb)))).symm).symm
  · rw [hq']
    exact (hO.mono (Nat.le_refl _) (by omega_using [])).trans (O₅.mono (by omega_using []) (by omega_using []))
  · refine Rest.trans (s₂ := s₂) ⟨fun r hr => g r fun h => hr (List.mem_append_left _ h), ?_, ?_, ?_⟩
      ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans (u₅.rest (by decide))))
    · rw [u₂.rd, rd₁]
    · rw [u₂.wr, wr₁]
    · rw [u₂.sp, sp₁]

/-- The `k` quadwords of entry `t % 2 ^ L` to `o`. -/
theorem scans_ok {base A : Addr} {L stride k o t : Nat} (hL : L ≤ 5) (hS : stride * (2 ^ L - 1) < 4095)
    (ho8 : o % 8 = 0) (ho : o + 8 * k ≤ 8192) (ho' : o < 6141) (hk : 1 ≤ k) (hk' : k < 2048)
    {s : State} (hw : WsReg s base) (hT : ScanTab base A L stride k o s) (h0 : s.gpr .a0 = A)
    (hm : ∀ c < L, s.gpr (maskReg c) = maskOf (t.testBit c)) :
    WP isa (scans L stride k o) s fun s' =>
      (∀ q < k, word s'.mem base (o + 8 * q) =
        s.mem.readW (A + BitVec.ofNat 64 (8 * q + stride * (t % 2 ^ L))) 64) ∧
      Outside base o (8 * k) s.mem s'.mem ∧ Rest scanRegs s s' := by
  unfold scans
  refine WP.seq (wp_addAt ho' fun s₁ u₁ => wp_li hk' fun s₂ u₂ => WP.block_nil ?_)
  obtain r₂ : Rest scanRegs s s₂ := (u₁.rest (by decide)).trans (u₂.rest (by decide))
  obtain m₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  obtain hI : ScanInv base A L stride k o t s k s₂ := by
    refine ⟨Nat.le_refl _, ?_, ?_, u₂.gpr, fun q hq => absurd hq (by omega_using []), ?_, r₂⟩
    · rw [u₂.other _ (by decide), u₁.other _ (by decide), h0, Nat.sub_self]; exact (BitVec.add_zero _).symm
    · rw [u₂.other _ (by decide), u₁.gpr, hw.s0, Nat.sub_self]; rfl
    · rw [m₂]; exact Outside.refl _ _ _ _
  refine WP.loop (M := isa) (fun j s' => 1 ≤ j ∧ ScanInv base A L stride k o t s j s') (fun j s' ⟨h1, hi⟩ => ?_) k s₂
    ⟨hk, hI⟩
  refine WP.mono (scanStep_ok hL hS ho8 ho hw hT hm h1 hi) fun s₃ hi' => ?_
  obtain he := eval_nonzero_ofNat s₃ .a6 (k := j - 1) (by have := hi'.le; omega_using [this, hk']) hi'.a6
  by_cases hj : j - 1 = 0
  · rw [hj] at hi'
    exact .inl ⟨by rw [he]; simp [hj], hi'.val, hi'.out, hi'.rest⟩
  · exact .inr ⟨by rw [he]; simp [hj], j - 1, by omega_using [h1], by omega_using [hj], hi'⟩

/-- The entry `t % 16` of the joint table to `E`. -/
theorem scansJ_ok (c : Cfg) {base : Addr} {t : Nat} (hJ : c.jt % 8 = 0) (hJ8 : c.jt + 24 * c.n * 16 ≤ 8192)
    (hT : 24 * c.n * 15 < 4095) (hE : c.sl c.EX < 6141)
    (hEJ : c.sl c.EX + 8 * (3 * c.n) ≤ c.jt) (hn0 : 1 ≤ c.n) {s : State} (hw : WsReg s base)
    (h0 : s.gpr .a0 = base + BitVec.ofNat 64 c.jt) (hm : ∀ c < 4, s.gpr (maskReg c) = maskOf (t.testBit c)) :
    WP isa (scans 4 (24 * c.n) (3 * c.n) (c.sl c.EX)) s fun s' =>
      (∀ q < 3 * c.n, word s'.mem base (c.sl c.EX + 8 * q) = word s.mem base (c.jt + 8 * q + 24 * c.n * (t % 16))) ∧
      Outside base (c.sl c.EX) (8 * (3 * c.n)) s.mem s'.mem ∧ Rest scanRegs s s' := by
  have hn := hw.nowrap
  have hal := hw.al
  obtain hEX8 : c.sl c.EX % 8 = 0 := by simp only [Cfg.sl, slot]; rw [Nat.mul_assoc]; omega_using []
  obtain ea : ∀ q e, base + BitVec.ofNat 64 c.jt + BitVec.ofNat 64 (8 * q + 24 * c.n * e) =
      off base (c.jt + 8 * q + 24 * c.n * e) := fun q e => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Nat.add_assoc]
  obtain hb : ∀ q < 3 * c.n, ∀ e < 2 ^ 4, c.jt + 8 * q + 24 * c.n * e + 8 ≤ 8192 := fun q hq e he => by
    have : 24 * c.n * e ≤ 24 * c.n * 15 := Nat.mul_le_mul_left _ (by omega_using [he])
    omega_using [this, hq, hJ8]
  obtain hS : ScanTab base (base + BitVec.ofNat 64 c.jt) 4 (24 * c.n) (3 * c.n) (c.sl c.EX) s := by
    refine ⟨fun q hq e he => ?_, fun q hq e he => ?_, fun q hq e he b hb' => ?_⟩
    · rw [ea]
      have : 24 * c.n * e % 8 = 0 := by
        rw [show 24 = 8 * 3 from rfl, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod_right]
      simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hJ, hal, this]
    · rw [ea]
      have := hb q hq e he
      exact ⟨_, List.mem_append_right _ hw.wr, Offset.contains_base base this (by omega_using [this])⟩
    · have := hb q hq e he
      rw [ea, ofs_off base (by omega_using [this, hb'])]
      omega_using [hEJ]
  refine WP.mono (scans_ok (t := t) (by decide) (by omega_using [hT]) hEX8 (by omega_using [hEJ, hJ8]) hE (by omega_using [hn0])
    (by omega_using [hT]) hw hS h0 hm) fun s' ⟨v, O, r⟩ => ⟨fun q hq => ?_, O, r⟩
  rw [v q hq, ea]

/-- Numbers of words equal word by word. -/
theorem wordsVal_of_words {m m' : Mem} {base : Addr} : ∀ (k : Nat) {d d' : Nat},
    (∀ q < k, word m' base (d' + 8 * q) = word m base (d + 8 * q)) → wordsVal m' base d' k = wordsVal m base d k
  | 0, _, _, _ => rfl
  | k + 1, d, d', h => by
    rw [wordsVal, wordsVal, show d' = d' + 8 * 0 from rfl, show d = d + 8 * 0 from rfl, h 0 (by omega_using []),
      wordsVal_of_words k (d := d + 8 * 0 + 8) (d' := d' + 8 * 0 + 8) fun q hq => by
        rw [show d' + 8 * 0 + 8 + 8 * q = d' + 8 * (q + 1) by omega_using [], show d + 8 * 0 + 8 + 8 * q = d + 8 * (q + 1) by omega_using []]
        exact h (q + 1) (by omega_using [hq])]

/-- The masks of the four bits of `t2`. -/
theorem masks4_ok {s : State} :
    WP isa (.block ((List.range 4).flatMap Impl.Ecdsa.RISCV64.Comb.Cfg.maskOfBit)) s fun s' =>
      (∀ c < 4, s'.gpr (maskReg c) = maskOf ((s.gpr .t2).getLsbD c)) ∧
        Rest [.a1, .a2, .a3, .a4] s s' ∧ s'.mem = s.mem := by
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine maskOfBit_ok (b := 0) (by decide) fun s₁ v₁ r₁ m₁ => ?_
  refine maskOfBit_ok (b := 1) (by decide) fun s₂ v₂ r₂ m₂ => ?_
  refine maskOfBit_ok (b := 2) (by decide) fun s₃ v₃ r₃ m₃ => ?_
  refine maskOfBit_ok (b := 3) (by decide) fun s₄ v₄ r₄ m₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · simp only [maskReg] at v₁ v₂ v₃ v₄ r₁ r₂ r₃ r₄
    obtain t1 : s₁.gpr .t2 = s.gpr .t2 := r₁.gpr .t2 (by decide)
    obtain t2 : s₂.gpr .t2 = s.gpr .t2 := (r₂.gpr .t2 (by decide)).trans t1
    obtain t3 : s₃.gpr .t2 = s.gpr .t2 := (r₃.gpr .t2 (by decide)).trans t2
    intro c hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_using [hc]
    rcases this with rfl | rfl | rfl | rfl <;> simp only [maskReg]
    · rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), v₁]
    · rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), v₂, t1]
    · rw [r₄.gpr _ (by decide), v₃, t2]
    · rw [v₄, t3]
  · simp only [maskReg] at r₁ r₂ r₃ r₄
    exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans (r₄.mono (by decide))))
  · rw [m₄, m₃, m₂, m₁]

end VG.Proof.Ecdsa.RISCV64.Joint
