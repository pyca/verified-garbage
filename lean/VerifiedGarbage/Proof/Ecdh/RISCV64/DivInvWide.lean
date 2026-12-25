module

public import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInv
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Inversion by divsteps of wider numbers on RISC-V: the proof

`divInvWideCall_ok`: `Impl/Ecdh/RISCV64.lean`'s `divInvWideFn`, for numbers of
9 words with `ra` kept at slot 45 (byte 3304), as a call, meets what
`chainCall_ok` (`Proof/Weierstrass/RISCV64/Ladder.lean`) says of the chain:
the result `acc` below `m`, in Montgomery's form the base's power `m - 2`, the
registers but `s1` and the caller-saved ones kept, and the working space
changed only in slot 45 (`ra`'s word and array 0), `acc`, and from the
chain's table (byte 3376) to the end of the field functions' own space (byte
8192), as `DivInv.lean`'s `divInvCall_ok` does for 6 words.

The key operations' working space is at `B = base + 3056`
(`Proof/Rsa/RISCV64/KeyLayout.lean`'s `Ws`, with `w = 9`, arrays of 88 bytes
from `B + 256 = base + 3312`, 15 of them): the setup (`setup_ok`) gives
their context (`Ctx`), `x` in array 0 and `m` in array 8, and keeps `s7`–`s11`
in `a0`–`a3` and `a6`; the divsteps (`InvLaw.callDivsteps_ok`) leave `a` in
array 6 with `a 2^145 x ≡ gcd(m, x)` and keep those registers and array 0;
and the end multiplies `a` by `2^145 R³ mod m` (or `0` for `x = 0`), set in
array 1 from array 0, which `InvToM` reads as the inverse.
-/

@[expose] public section

namespace VG.Proof.Ecdh.RISCV64.DivInvWide

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdh.RISCV64
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Rsa.RISCV64 (InvLaw)
open VG.Proof.Rsa.RISCV64.InvBatch (Ctx DivstepsOut invArrs invRegs)
open VG.Proof.Ecdh.RISCV64.DivInv (WP.with_sp toM_end dvC_lt_of dvR_lt_of DivOk)

/-! ## Offsets from the key operations' base -/

/-- The key operations' base, `base + 3056`. -/
def bOf (base : Addr) : Addr := base + BitVec.ofNat 64 3056

theorem off_bOf (base : Addr) (b : Nat) : off (bOf base) b = off base (3056 + b) := by
  simp only [bOf, off, BitVec.add_assoc, BitVec.ofNat_add]

theorem word_bOf (m : Mem) (base : Addr) (d : Nat) : word m (bOf base) d = word m base (3056 + d) :=
  congrArg (fun a => m.readW a 64) (off_bOf base d)

theorem wordsVal_bOf (m : Mem) (base : Addr) (d k : Nat) :
    wordsVal m (bOf base) d k = wordsVal m base (3056 + d) k := by
  induction k generalizing d with
  | zero => simp only [wordsVal]
  | succ k ih =>
    rw [wordsVal, wordsVal, word_bOf, ih, show 3056 + (d + 8) = 3056 + d + 8 by omega_using []]

theorem ofs_bOf (base x : Addr) (hb : base.toNat + 8192 ≤ 2 ^ 64) :
    (3056 ≤ ofs base x → ofs (bOf base) x = ofs base x - 3056) ∧
      (ofs base x < 3056 → 2 ^ 64 - 3056 ≤ ofs (bOf base) x) := by
  have hx := x.isLt
  have hbl := base.isLt
  simp only [ofs, bOf, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  constructor
  · intro h; omega_using [h, hx, hbl, hb]
  · intro h; omega_using [h, hx, hbl, hb]

/-- What the key operations' frame keeps, from the working space's base. -/
theorem unch_of_outs {base : Addr} (hb : base.toNat + 8192 ≤ 2 ^ 64) {rs : List (Nat × Nat)} {m m' : Mem}
    (h : Outs (bOf base) rs m m') (hr : ∀ r ∈ rs, r.1 + r.2 ≤ 5136) :
    Unch base (rs.map fun r => (3056 + r.1, r.2)) m m' := by
  intro x hx
  refine h x fun r hr' => ?_
  obtain hx' := hx _ (List.mem_map_of_mem (f := fun r : Nat × Nat => (3056 + r.1, r.2)) hr')
  obtain ⟨e1, e2⟩ := ofs_bOf base x hb
  obtain h6 := hr r hr'
  by_cases hlo : 3056 ≤ ofs base x
  · rw [e1 hlo]; simp only at hx'; omega_using [hx', hlo]
  · have := e2 (by omega_using [hlo]); right; omega_using [this, h6]

/-! ## The setup -/

/-- The registers the setup changes. -/
abbrev setupRegs : List Reg := [.ra, .t0, .t1, .a0, .a1, .a2, .a3, .a6, .s8, .s9, .s10, .s11]

/-- The setup's code, for 9 words and `ra` at 3304, as its pieces. -/
theorem dwSetup_eq (m : Nat) : dwSetup 9 m 3304 =
    ldAt .ra wb 3304 ++ (dwSave ++ (setConst 9 4016 m ++
      ([.addi .s11 wb ((2047 : Nat) : Int), .addi .s11 .s11 ((1009 : Nat) : Int), .li .s9 ((9 : Nat) : Int),
        .li .s10 ((88 : Nat) : Int), .li .s8 ((18 : Nat) : Int)] : List Instr))) := by
  simp only [dwSetup, List.append_assoc]; rfl

/-- What the setup leaves. -/
structure SetupOut (base : Addr) (m : Nat) (s s' : State) : Prop where
  rest : Rest setupRegs s s'
  ra : s'.gpr .ra = word s.mem base 3304
  s11 : s'.gpr .s11 = bOf base
  s9 : s'.gpr .s9 = 9
  s10 : s'.gpr .s10 = 88
  s8 : s'.gpr .s8 = 18
  a0 : s'.gpr .a0 = s.gpr .s7
  a1 : s'.gpr .a1 = s.gpr .s8
  a2 : s'.gpr .a2 = s.gpr .s9
  a3 : s'.gpr .a3 = s.gpr .s10
  a6 : s'.gpr .a6 = s.gpr .s11
  unch : Unch base [(4016, 72)] s.mem s'.mem
  mv : wordsVal s'.mem base 4016 9 = m % 2 ^ (64 * 9)

theorem setup_ok {s : State} {base : Addr} (hw : WsReg s base) {m : Nat} :
    WP isa (.block (dwSetup 9 m 3304)) s (SetupOut base m s) := by
  rw [dwSetup_eq]
  -- `ra` back.
  refine ldAt_ws hw (by decide) (by decide) fun s₀ u₀ => ?_
  obtain hw₀ := hw.of_upd u₀ (by decide)
  -- The registers kept, in `a0`–`a3` and `a6`.
  rw [dwSave, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append]
  refine wp_mv fun s₁ u₁ => wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => wp_mv fun s₅ u₅ => ?_
  obtain hw₅ := ((((hw₀.of_upd u₁ (by decide)).of_upd u₂ (by decide)).of_upd u₃ (by decide)).of_upd u₄
    (by decide)).of_upd u₅ (by decide)
  obtain R₅ : Rest setupRegs s s₅ :=
    (u₀.rest (by decide)).trans ((((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans
      ((u₃.rest (by decide)).trans (u₄.rest (by decide)))).trans (u₅.rest (by decide)))
  obtain M₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₀.mem]
  -- `m`.
  refine WP.block_append (WP.mono (setConst_ok 9 hw₅ (o := 4016) (x := m) (by decide) (by decide))
    fun s₇ ⟨r₇, O₇, e₇⟩ => ?_)
  obtain hw₇ := hw₅.of_rest r₇
  -- The key operations' registers.
  refine wp_addi (by decide) fun s₈ u₈ => wp_addi (by decide) fun s₉ u₉ => wp_li (by decide) fun s₁₀ u₁₀ =>
    wp_li (by decide) fun s₁₁ u₁₁ => wp_li (by decide) fun s₁₂ u₁₂ => WP.block_nil ?_
  obtain M : s₁₂.mem = s₇.mem := by rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem]
  obtain R : Rest setupRegs s s₁₂ :=
    (R₅.trans (r₇.mono (by decide))).trans ((((u₈.rest (by decide)).trans (u₉.rest (by decide))).trans
      ((u₁₀.rest (by decide)).trans (u₁₁.rest (by decide)))).trans (u₁₂.rest (by decide)))
  obtain g : ∀ r, r ∈ [Reg.s7, .s8, .s9, .s10, .s11] → s₅.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
        u₁.other _ (by decide), u₀.other _ (by decide)]
  obtain ga : ∀ r, r ∈ [Reg.a0, .a1, .a2, .a3, .a6] → s₁₂.gpr r = s₅.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
        u₈.other _ (by decide), r₇.gpr _ (by decide)]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
      u₈.other _ (by decide), r₇.gpr _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), u₀.gpr]
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, u₈.gpr, hw₇.s0,
      BitVec.add_assoc]; rfl
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr]; rfl
  · rw [u₁₂.other _ (by decide), u₁₁.gpr]; rfl
  · rw [u₁₂.gpr]; rfl
  · rw [ga _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, u₀.other _ (by decide)]
  · rw [ga _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.other _ (by decide), u₀.other _ (by decide)]
  · rw [ga _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), u₀.other _ (by decide)]
  · rw [ga _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), u₀.other _ (by decide)]
  · rw [ga _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), u₀.other _ (by decide)]
  · rw [M, ← M₅]; exact O₇.unch
  · rw [M]; exact e₇

/-! ## The divsteps -/

theorem bOf_toNat {base : Addr} (hb : base.toNat + 8192 ≤ 2 ^ 64) : (bOf base).toNat = base.toNat + 3056 := by
  simp only [bOf, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hb]

/-- The key operations' context, from the setup's. -/
theorem ctx_of {s s' : State} {base : Addr} {m : Nat} (hw : WsReg s base) (h : SetupOut base m s s') :
    Ctx s' (bOf base) 1576 9 15 18 := by
  have hn := hw.nowrap
  have hal := hw.al
  refine ⟨⟨⟨⟨base, 3056, 8192, ?_, rfl, by decide, by decide⟩, ?_, ?_⟩, by decide, by decide, by decide, h.s9, h.s10,
    h.s11⟩, h.s8, by decide, by decide, by decide, by decide⟩
  · rw [h.rest.wr]; exact hw.wr
  · rw [bOf_toNat hn]; omega_using [hn]
  · rw [bOf_toNat hn]; omega_using [hal]

theorem lt576 {x : Nat} (h : x < 2 ^ (64 * 9)) : x < 2 ^ (32 * 18) := by
  have e : 64 * 9 = 32 * 18 := rfl
  exact e ▸ h

/-- The divsteps from the setup: `DivstepsOut`, with the stack pointer. -/
theorem steps_ok [InvLaw] {s s' : State} {base : Addr} {m : Nat} (hw : WsReg s base) (h : SetupOut base m s s')
    (hm : m < 2 ^ (64 * 9)) (hodd : m % 2 = 1) :
    WP isa (Impl.Rsa.RISCV64.InvBatch.callDivsteps 248) s' fun t =>
      DivstepsOut (bOf base) 1576 9 15 18 (wordsVal s'.mem base 3312 9) m s' t [248] ∧ t.sp = s'.sp := by
  have hx := lt576 (wordsVal_lt s'.mem base 3312 9)
  have hm' := lt576 hm
  have hc := ctx_of hw h
  refine WP.with_sp (InvLaw.callDivsteps_ok (d := 248) (x := wordsVal s'.mem base 3312 9) (m := m) hc (by decide)
    (by decide) (by decide) ?_ hx ?_ hm' hodd)
  · show wordsVal s'.mem (bOf base) 256 9 = _
    rw [wordsVal_bOf]
  · show wordsVal s'.mem (bOf base) 960 9 = _
    rw [wordsVal_bOf]; exact h.mv.trans (Nat.mod_eq_of_lt hm)

/-! ## The end -/

/-- A number of 10 words below `2^(64 · 9)` is its low 9 words'. -/
theorem wordsVal_ten {m : Mem} {b : Addr} {d : Nat} (h : wordsVal m b d 10 < 2 ^ (64 * 9)) :
    wordsVal m b d 10 = wordsVal m b d 9 := by
  have e := wordsVal_succ_top m b d 9
  generalize 2 ^ (64 * 9) = P at e h
  generalize (word m b (d + 8 * 9)).toNat = w at e
  by_cases h0 : w = 0
  · rw [e, h0, Nat.mul_zero, Nat.add_zero]
  · exfalso
    have h1 := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero h0)
    have h2 : P ≤ wordsVal m b d 10 := by rw [e]; exact Nat.le_add_left_of_le h1
    exact absurd h (Nat.not_lt.mpr h2)

/-- The end's code, for 9 words and `ra` at 3304, as its pieces. -/
theorem dwEnd_eq (m : Nat) : dwEnd 9 m 3304 ++ sdAt .ra wb 3304 =
    .addi wb .s11 (-((2048 : Nat) : Int)) :: .addi wb wb (-((1008 : Nat) : Int)) ::
      (dwRestore ++ (setConst 9 3400 (dvC 9 m) ++ (setConst 9 3488 0 ++ (zeroMask 9 3312 ++
        (sel 9 3400 3400 3488 ++ sdAt .ra wb 3304))))) := by
  simp only [dwEnd, List.append_assoc]; rfl

/-- What the inversion writes: `ra`'s word, the result, and from the next word (array 0) to the end of
the field functions' own space. -/
abbrev divW (acc : Nat) : List (Nat × Nat) := [(3304, 8), (acc, 72), (3312, 4304), (7616, 576)]

/-- A range within `ra`'s word, from the next word to the field functions' own space, or that space, is
within what the inversion writes. -/
theorem cover_fixed (acc : Nat) {w : Nat × Nat}
    (h : (3304 ≤ w.1 ∧ w.1 + w.2 ≤ 3312) ∨ (3312 ≤ w.1 ∧ w.1 + w.2 ≤ 7616) ∨ (7616 ≤ w.1 ∧ w.1 + w.2 ≤ 8192)) :
    ∃ w' ∈ divW acc, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨(3304, 8), by simp, a, b⟩
  · exact ⟨(3312, 4304), by simp, a, b⟩
  · exact ⟨(7616, 576), by simp, a, b⟩

/-- The inversion's code from `x mod m` in array 0 (byte 3312), for 9 words with `ra` at 3304:
`[acc]`, in Montgomery's form, is the power `m - 2` of `x mod m`, below `m`. -/
theorem divInvTail_ok [InvLaw] {P : ChainCfg} {F : Field} (hF : FieldOk F) (hk : F.S.k = 9)
    {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * 9)) (hodd : m % 2 = 1)
    (hU : UnitMod m (2 ^ (64 * 9))) (hI : InvToM m) (hg : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1)
    (hacc : P.acc + 72 ≤ 3304) {s : State} {base : Addr} (hw : WsReg s base) (hx : wordsVal s.mem base 3312 9 < m) :
    WP isa (.seq (.block (dwSetup 9 m 3304)) <|
      .seq (Impl.Rsa.RISCV64.InvBatch.callDivsteps 248) <|
      .seq (.block (dwEnd 9 m 3304 ++ sdAt .ra wb 3304)) <|
      .seq (mulCall F P.acc (dwArr 9 3304 6) (dwArr 9 3304 1)) (.block (ldAt .ra wb 3304))) s fun s' =>
      Kc s s' ∧ s'.gpr .ra = word s.mem base 3304 ∧
      Unch base (divW P.acc) s.mem s'.mem ∧ wordsVal s'.mem base P.acc 9 < m ∧
      toM m (2 ^ (64 * 9)) (wordsVal s'.mem base P.acc 9) =
        toM m (2 ^ (64 * 9)) (wordsVal s.mem base 3312 9) ^ (m - 2) := by
  have hnw := hw.nowrap
  -- The setup.
  refine WP.seq (WP.mono (setup_ok (m := m) hw) fun s₁ h₁ => ?_)
  obtain x₁ : wordsVal s₁.mem base 3312 9 = wordsVal s.mem base 3312 9 :=
    h₁.unch.wordsVal (by decide) (by decide)
  -- The divsteps.
  refine WP.seq (WP.mono (steps_ok hw h₁ hmR hodd) fun t ⟨D, tsp⟩ => ?_)
  rw [x₁] at D
  -- What the divsteps write, from the working space's base.
  obtain Uf := unch_of_outs hnw D.frame (by decide)
  simp only [VG.Proof.Rsa.RISCV64.Keys.ranges, invArrs, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, VG.Proof.Rsa.RISCV64.Keys.arr, VG.Proof.Rsa.RISCV64.Keys.S, VG.Impl.Rsa.RISCV64.Keys.hdr]
    at Uf
  obtain t11 : t.gpr .s11 = bOf base := D.ctx.ws.s11
  -- `s0`, the registers back, `C` or `0`, and `ra` stored.
  rw [dwEnd_eq]
  refine WP.seq ?_
  refine wp_subi (imm := 2048) (by decide) fun t₀ u₀ => wp_subi (imm := 1008) (by decide) fun t₀' u₀' => ?_
  obtain hw₀ : WsReg t₀' base := ⟨by
      rw [u₀'.gpr, u₀.gpr, t11, bOf, BitVec.sub_sub, show BitVec.ofNat 64 2048 + BitVec.ofNat 64 1008 =
        BitVec.ofNat 64 3056 from rfl, BitVec.add_sub_cancel], by
    rw [u₀'.wr, u₀.wr, D.keep.2.2, h₁.rest.wr]; exact hw.wr, hnw, hw.al⟩
  rw [dwRestore, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append]
  refine wp_mv fun t₁ u₁ => wp_mv fun t₂ u₂ => wp_mv fun t₃ u₃ => wp_mv fun t₄ u₄ => wp_mv fun t₅ u₅ => ?_
  obtain hw₅ := ((((hw₀.of_upd u₁ (by decide)).of_upd u₂ (by decide)).of_upd u₃ (by decide)).of_upd u₄
    (by decide)).of_upd u₅ (by decide)
  obtain M₅ : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₀'.mem, u₀.mem]
  -- `C` and `0`, the mask of `x = 0`, and `C` or `0`.
  refine WP.block_append (WP.mono (setConst_ok 9 hw₅ (o := 3400) (x := dvC 9 m) (by decide) (by decide))
    fun t₆ ⟨r₆, O₆, e₆⟩ => ?_)
  obtain hw₆ := hw₅.of_rest r₆
  refine WP.block_append (WP.mono (setConst_ok 9 hw₆ (o := 3488) (x := 0) (by decide) (by decide))
    fun t₇ ⟨r₇, O₇, e₇⟩ => ?_)
  obtain hw₇ := hw₆.of_rest r₇
  refine WP.block_append (WP.mono (zeroMask_ok (n := 9) hw₇ (a := 3312) (by decide) (by decide))
    fun t₈ ⟨r₈, m₈, a₈⟩ => ?_)
  obtain hw₈ := hw₇.of_rest r₈
  obtain xt : wordsVal t₇.mem base 3312 9 = wordsVal s.mem base 3312 9 := by
    rw [O₇.wordsVal (by decide) (by decide), O₆.wordsVal (by decide) (by decide), M₅,
      Uf.wordsVal (by decide) (by decide), x₁]
  refine WP.block_append (WP.mono (sel_ok (decide (wordsVal s.mem base 3312 9 = 0)) 9 hw₈ (o := 3400) (a := 3400)
    (b := 3488) (by rw [a₈, xt]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun t₉ ⟨e₉, r₉, O₉⟩ => ?_)
  obtain hw₉ := hw₈.of_rest r₉
  rw [← List.append_nil (sdAt .ra wb 3304)]
  refine sdAt_ws hw₉ (by decide) (by decide) (by decide) fun t₁₀ m₁₀ => WP.block_nil ?_
  obtain hw₁₀ := hw₉.of_kp (Kp.of_mupd m₁₀)
  obtain O₁₀ : Outside base 3304 8 t₉.mem t₁₀.mem := by
    rw [m₁₀.mem]; exact writeW_outside _ _ _ (by omega_using [hnw])
  -- `a`, and `C` (or `0`), read back.
  obtain A₁₀ : wordsVal t.mem base 3840 10 < m := by
    have h : wordsVal t.mem (bOf base) 784 10 < m := D.scaled_lt
    rw [wordsVal_bOf] at h
    exact h
  obtain A₉ : wordsVal t.mem base 3840 10 = wordsVal t.mem base 3840 9 := wordsVal_ten (Nat.lt_trans A₁₀ hmR)
  obtain U₉₁₀ : Unch base [(3400, 72), (3488, 72), (3304, 8)] t₅.mem t₁₀.mem :=
    (((O₆.unch.trans O₇.unch).trans ((show Unch base [] t₇.mem t₈.mem from fun x _ => by rw [m₈]).trans
      O₉.unch)).trans O₁₀.unch).mono (by decide)
  obtain av : wordsVal t₁₀.mem base 3840 9 = wordsVal t.mem base 3840 9 := by
    rw [U₉₁₀.wordsVal (by decide) (by decide), M₅]
  obtain cv : wordsVal t₁₀.mem base 3400 9 =
      if wordsVal s.mem base 3312 9 = 0 then 0 else dvC 9 m % 2 ^ (64 * 9) := by
    rw [O₁₀.wordsVal (by decide) (by decide), e₉, m₈, e₇, O₇.wordsVal (by decide) (by decide), e₆]
    by_cases h0 : wordsVal s.mem base 3312 9 = 0
    · simp only [h0, decide_true, ite_true, Nat.zero_mod]
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  obtain dvC_lt : dvC 9 m < m := dvC_lt_of (by omega_using [hm2])
  obtain cv_lt : wordsVal t₁₀.mem base 3400 9 < m := by
    rw [cv]; split
    · omega_using [hm2]
    · rw [Nat.mod_eq_of_lt (Nat.lt_trans dvC_lt hmR)]; exact dvC_lt
  -- `acc = a C / R`.
  have k8 : ∀ x, x + 72 ≤ 7616 → x + 8 * F.S.k ≤ own F.S.k := fun x hx => by
    rw [hk, show own 9 = 7616 from rfl]; omega_using [hx]
  refine WP.seq (WP.mono (mulCall_ok hF hw₁₀ (o := P.acc) (a := 3840) (b := 3400) (k8 _ (by omega_using [hacc]))
    (k8 _ (by decide)) (k8 _ (by decide)) (by omega_using [hacc]) (by decide) (by decide) (by rw [hk, hm]; exact cv_lt))
    fun t₁₁ ⟨C₁₁, lt₁₁, e₁₁⟩ => ?_)
  rw [hk, hm] at lt₁₁ e₁₁
  obtain hw₁₁ := hw₁₀.of_kp C₁₁.kp
  have U₁₁ : Unch base [(P.acc, 72), (7616, 576)] t₁₀.mem t₁₁.mem := by
    have u : Unch base [(P.acc, 8 * F.S.k), (own F.S.k, 64 * F.S.k)] t₁₀.mem t₁₁.mem := C₁₁.mem
    rw [hk, show own 9 = 7616 from rfl] at u; exact u
  -- `ra` back.
  rw [← List.append_nil (ldAt .ra wb 3304)]
  refine ldAt_ws hw₁₁ (by decide) (by decide) fun t₁₂ u₁₂ => WP.block_nil ?_
  -- The registers.
  obtain g₅ : ∀ r, r ∉ [Reg.s11, .s10, .s9, .s8, .s7, .s0] → t₅.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₅.other _ hr.1, u₄.other _ hr.2.1, u₃.other _ hr.2.2.1, u₂.other _ hr.2.2.2.1, u₁.other _ hr.2.2.2.2.1,
      u₀'.other _ hr.2.2.2.2.2, u₀.other _ hr.2.2.2.2.2]
  obtain ka : ∀ r, r ∈ [Reg.a0, .a1, .a2, .a3, .a6] → t.gpr r = s₁.gpr r := fun r hr => by
    refine D.keep.gpr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain g₀ : ∀ r, r ∈ [Reg.a0, .a1, .a2, .a3, .a6] → t₀'.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rw [u₀'.other _ (by decide), u₀.other _ (by decide)]
  obtain e7 : t₅.gpr .s7 = s.gpr .s7 := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr,
      g₀ _ (by decide), ka _ (by decide), h₁.a0]
  obtain e8 : t₅.gpr .s8 = s.gpr .s8 := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide),
      g₀ _ (by decide), ka _ (by decide), h₁.a1]
  obtain e9 : t₅.gpr .s9 = s.gpr .s9 := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide),
      g₀ _ (by decide), ka _ (by decide), h₁.a2]
  obtain e10 : t₅.gpr .s10 = s.gpr .s10 := by
    rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      g₀ _ (by decide), ka _ (by decide), h₁.a3]
  obtain e11 : t₅.gpr .s11 = s.gpr .s11 := by
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      g₀ _ (by decide), ka _ (by decide), h₁.a6]
  obtain eo : ∀ r, r ∉ [Reg.s11, .s10, .s9, .s8, .s7, .s0] → r ∉ invRegs → r ∉ setupRegs →
      t₅.gpr r = s.gpr r := fun r h1 h2 h3 => by
    rw [g₅ r h1, D.keep.gpr h2, h₁.rest.gpr r h3]
  obtain R69 : Rest [.t0, .t1, .t3, .t4, .a7] t₅ t₉ :=
    (((r₆.mono (by decide)).trans (r₇.mono (by decide))).trans (r₈.mono (by decide))).trans (r₉.mono (by decide))
  obtain e105 : ∀ r, r ∈ preserved → t₁₀.gpr r = t₅.gpr r := fun r hr => by
    rw [m₁₀.gpr, R69.gpr _ (fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact absurd hr (by decide))]
  obtain e1210 : ∀ r, r ∈ preserved → t₁₂.gpr r = t₁₀.gpr r := fun r hr => by
    rw [u₁₂.other _ (fun e => by subst e; exact absurd hr (by decide)), C₁₁.kp.gpr r hr]
  obtain sep : ∀ w ∈ [(P.acc, 72), (7616, 576)], 3304 + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 3304 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr hacc, .inl (by decide)⟩
  obtain ra₁₂ : t₁₂.gpr .ra = word s.mem base 3304 := by
    rw [u₁₂.gpr, U₁₁.word sep (by omega_using []), m₁₀.mem, word_writeW_self, r₉.gpr _ (by decide),
      r₈.gpr _ (by decide), r₇.gpr _ (by decide), r₆.gpr _ (by decide), g₅ _ (by decide), D.keep.gpr (by decide),
      h₁.ra]
  refine ⟨⟨fun r hr hr1 => ?_, ?_, ?_, ?_⟩, ra₁₂, ?_, ?_, ?_⟩
  · rw [e1210 r hr, e105 r hr]
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw₅.s0, hw.s0]
    · exact absurd rfl hr1
    all_goals first | exact e7 | exact e8 | exact e9 | exact e10 | exact e11 |
      exact eo _ (by decide) (by decide) (by decide)
  · rw [u₁₂.rd, C₁₁.kp.rd, m₁₀.rd, r₉.rd, r₈.rd, r₇.rd, r₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, u₀'.rd, u₀.rd,
      D.keep.2.1, h₁.rest.rd]
  · rw [u₁₂.wr, C₁₁.kp.wr, m₁₀.wr, r₉.wr, r₈.wr, r₇.wr, r₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, u₀'.wr, u₀.wr,
      D.keep.2.2, h₁.rest.wr]
  · rw [u₁₂.sp, C₁₁.kp.sp, m₁₀.sp, r₉.sp, r₈.sp, r₇.sp, r₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, u₀'.sp, u₀.sp, tsp,
      h₁.rest.sp]
  · -- The memory.
    have U := ((h₁.unch.trans Uf).trans ((show Unch base [] t.mem t₅.mem from fun x _ => by rw [M₅]).trans
      U₉₁₀)).trans U₁₁
    rw [← u₁₂.mem] at U
    refine U.cover fun w hw' => ?_
    rcases List.mem_append.mp hw' with h | h
    · exact cover_fixed _ (by clear hw'; revert w h; decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨(P.acc, 72), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact cover_fixed _ (by decide)
  · rw [u₁₂.mem]; exact lt₁₁
  · obtain hcong := D.congruence
    rw [show VG.Proof.Rsa.RISCV64.Keys.arr 9 VG.Impl.Rsa.RISCV64.InvBatch.aA = 784 from rfl,
      show VG.Proof.Rsa.RISCV64.InvBatch.nu 18 + 1 = 10 from rfl, wordsVal_bOf,
      show (3056 + 784 : Nat) = 3840 from rfl, A₉] at hcong
    refine toM_end (A := wordsVal t.mem base 3840 9) (Cv := wordsVal t₁₀.mem base 3400 9)
      (K := 2 ^ (5 * (3 * 9 + 2))) hI hm2 hU hx (fun h => hg _ h hx) ?_ ?_ ?_
    · rw [Int.natCast_pow]; exact hcong
    · rw [cv]; split
      · rfl
      · rw [Nat.mod_eq_of_lt (Nat.lt_trans dvC_lt hmR), dvC]
    · rw [u₁₂.mem, e₁₁, av]

/-- The inversion's code, for 9 words with `ra` at 3304: `[acc]`, in Montgomery's form, is the power
`m - 2` of `[base]`, below `m`. -/
theorem divInvWideFn_ok [InvLaw] {P : ChainCfg} {F : Field} (hF : FieldOk F) (hk : F.S.k = 9) (hn : P.M.n = 9)
    {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * 9)) (hodd : m % 2 = 1)
    (hU : UnitMod m (2 ^ (64 * 9))) (hI : InvToM m) (hg : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1)
    (hacc : P.acc + 72 ≤ 3304) (hxb : P.base + 72 ≤ 3304) {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (divInvWideFn P F m 3304) s fun s' => Kc s s' ∧ s'.gpr .ra = s.gpr .ra ∧
      Unch base (divW P.acc) s.mem s'.mem ∧ wordsVal s'.mem base P.acc 9 < m ∧
      toM m (2 ^ (64 * 9)) (wordsVal s'.mem base P.acc 9) =
        toM m (2 ^ (64 * 9)) (wordsVal s.mem base P.base 9) ^ (m - 2) := by
  have hnw := hw.nowrap
  rw [divInvWideFn, hn, show dwArr 9 3304 1 = 3400 from rfl, show dwArr 9 3304 0 = 3312 from rfl]
  -- `ra` kept, and `R mod m` in array 1.
  refine WP.seq (sdAt_ws hw (by decide) (by decide) (by decide) fun s₀ m₀ => ?_)
  obtain hw₀ := hw.of_kp (Kp.of_mupd m₀)
  obtain O₀ : Outside base 3304 8 s.mem s₀.mem := by rw [m₀.mem]; exact writeW_outside _ _ _ (by omega_using [])
  refine WP.mono (setConst_ok 9 hw₀ (o := 3400) (x := dvR 9 m) (by decide) (by decide))
    fun s₀' ⟨r₀, O₀', e₀⟩ => ?_
  obtain hw₀' := hw₀.of_rest r₀
  -- `x mod m`.
  have k8 : ∀ x, x + 72 ≤ 7616 → x + 8 * F.S.k ≤ own F.S.k := fun x hx => by
    rw [hk, show own 9 = 7616 from rfl]; omega_using [hx]
  obtain mlt : dvR 9 m < m := dvR_lt_of (by omega_using [hm2])
  obtain one₀ : wordsVal s₀'.mem base 3400 9 = dvR 9 m := by
    rw [e₀]; exact Nat.mod_eq_of_lt (Nat.lt_trans mlt hmR)
  obtain one_lt : wordsVal s₀'.mem base 3400 9 < m := by rw [one₀]; exact mlt
  refine WP.seq (WP.mono (mulCall_ok hF hw₀' (o := 3312) (a := P.base) (b := 3400) (k8 _ (by decide))
    (k8 _ (by omega_using [hxb])) (k8 _ (by decide)) (by decide) (by omega_using [hxb])
    (by decide) (by rw [hk, hm]; exact one_lt))
    fun s₁ ⟨C₁, lt₁, e₁⟩ => ?_)
  rw [hk, hm] at lt₁ e₁
  obtain hw₁ := hw₀'.of_kp C₁.kp
  have U₁ : Unch base [(3312, 72), (7616, 576)] s₀'.mem s₁.mem := by
    have u : Unch base [(3312, 8 * F.S.k), (own F.S.k, 64 * F.S.k)] s₀'.mem s₁.mem := C₁.mem
    rw [hk, show own 9 = 7616 from rfl] at u; exact u
  -- The rest.
  refine WP.mono (divInvTail_ok hF hk hm hm2 hmR hodd hU hI hg hacc hw₁ lt₁) fun s' ⟨K', ra', U', lt', v'⟩ =>
    ⟨(Kp.of_mupd m₀).kc.trans ((Kc.of_rest r₀).trans (C₁.kp.kc.trans K')), ?_, ?_, lt', ?_⟩
  · rw [ra', U₁.word (by decide) (by omega_using []), O₀'.word (by decide) (by omega_using []), m₀.mem,
      word_writeW_self]
  · refine (((O₀.unch.trans O₀'.unch).trans U₁).trans U').cover fun w hw' => ?_
    rcases List.mem_append.mp hw' with h | h
    · exact cover_fixed _ (by clear hw'; revert w h; decide)
    · exact ⟨w, h, Nat.le_refl _, Nat.le_refl _⟩
  · rw [v', toM_mul hU (A := wordsVal s₀'.mem base P.base 9) (B := wordsVal s₀'.mem base 3400 9)
      e₁, one₀, dvR, toM_one hU, Fin.mul_one, O₀'.wordsVal (by omega_using [hxb]) (by omega_using [hxb]),
      O₀.wordsVal (by omega_using [hxb]) (by omega_using [hxb])]

/-- `divInvWideFn` called as a function of its own: what `chainCall_ok` says of the chain, but for the
working space it writes (`divW`). -/
theorem divInvWideCall_ok {P : ChainCfg} {F : Field} (hF : FieldOk F) (hk : F.S.k = 9) (hn : P.M.n = 9)
    {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * 9)) (hodd : m % 2 = 1)
    (hU : UnitMod m (2 ^ (64 * 9))) (hD : DivOk m)
    (hacc : P.acc + 72 ≤ 3304) (hxb : P.base + 72 ≤ 3304) {name : String}
    {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.call name (divInvWideFn P F m 3304)) s fun s' => Kc s s' ∧ Unch base (divW P.acc) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc 9 < m ∧
      toM m (2 ^ (64 * 9)) (wordsVal s'.mem base P.acc 9) =
        toM m (2 ^ (64 * 9)) (wordsVal s.mem base P.base 9) ^ (m - 2) := by
  haveI := hD.law
  obtain hu : WsReg s.callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hw.s0, by rw [State.callEntry_wr]; exact hw.wr, hw.nowrap,
      hw.al⟩
  refine callBody_wp ?_
  refine WP.mono (divInvWideFn_ok hF hk hn hm hm2 hmR hodd hU hD.toM hD.gcd hacc hxb hu)
    fun s' ⟨K, ra, U, lt, v⟩ => ⟨ra, ⟨fun r hr h1 => ?_, ?_, ?_, ?_⟩, by rw [← State.callEntry_mem s]; exact U, lt,
      by rw [v, State.callEntry_mem]⟩
  · rw [K.gpr r hr h1, State.callEntry_gpr _ (fun h => preserved_not_link r hr h)]
  · rw [K.rd]; rfl
  · rw [K.wr]; rfl
  · rw [K.sp]; rfl

end VG.Proof.Ecdh.RISCV64.DivInvWide
