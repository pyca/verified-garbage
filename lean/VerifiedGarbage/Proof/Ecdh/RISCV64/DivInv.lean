module

public import VerifiedGarbage.Impl.Ecdh.RISCV64
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.Copy
public import VerifiedGarbage.Proof.Weierstrass.InvToM
public import VerifiedGarbage.Proof.Rsa.RISCV64.InvLaw
public import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
public import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Inversion by divsteps on RISC-V: the proof

`divInvCall_ok`: `Impl/Ecdh/RISCV64.lean`'s `divInvFn`, for numbers of `n`
words (4 to 9) with `ra` kept at slot 45 (`slot n 45`), as a call, meets what
`chainCall_ok` (`Proof/Weierstrass/RISCV64/Ladder.lean`) says of the chain:
the result `acc` below `m`, in Montgomery's form the base's power `m - 2`, the
registers but `s1` and the caller-saved ones kept, and the working space
changed only at `ra`'s word, `acc`, and from the next word to the end of the
field functions' own space (`divW`).

The key operations' working space is at `B = base + slot n 45 + 8 - 256`
(`Proof/Rsa/RISCV64/KeyLayout.lean`'s `Ws`, with `w = n`, 15 arrays of
`8 (n + 2)` bytes from `B + 256`, the word after `ra`'s): before it, `x mod m`
goes to array 0, by a multiplication by `R mod m` in array 1; the setup
(`setup_ok`) gives their context (`Ctx`) and `m` in array 8, and keeps
`s7`–`s11` in `a0`–`a3` and `a6`; the divsteps (`InvLaw.callDivsteps_ok`)
leave `a` in array 6 with `a 2^(5 (3 n + 2)) x ≡ gcd(m, x)` and keep those
registers and array 0; and the end multiplies `a` by `2^(5 (3 n + 2)) R³ mod m`
(or `0` for `x = 0`), set in array 1 from array 0, which `InvToM` reads as the
inverse. What the proof needs beyond the code (`DivOk`: the divsteps' law, and
`m` prime) its callers take as a hypothesis, as they take the group law.
-/

@[expose] public section

namespace VG.Proof.Ecdh.RISCV64.DivInv

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdh.RISCV64
open VG.Impl.Ecdsa.RISCV64 (slot)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Rsa.RISCV64 (InvLaw)
open VG.Proof.Rsa.RISCV64.InvBatch (Ctx DivstepsOut invArrs invRegs)

/-! ## The layout -/

/-- The layout's numbers, for `n` from 4 to 9 words. -/
structure Lay (n : Nat) : Prop where
  n4 : 4 ≤ n
  n9 : n ≤ 9
  sv : slot n 45 = 64 + 360 * n
  b : dvB (slot n 45) + 184 = 360 * n
  arr : ∀ j, dvArr n (slot n 45) j = 72 + 360 * n + 8 * (n + 2) * j
  ow : 296 + 472 * n ≤ own n
  ow' : own n + 64 * n ≤ 8192

theorem lay {n : Nat} (h4 : 4 ≤ n) (h9 : n ≤ 9) : Lay n := by
  obtain h := rvOwn_cases n
  obtain e : slot n 45 = 64 + 360 * n := by
    rw [slot, Nat.mul_assoc, show n * 45 = 45 * n from Nat.mul_comm _ _, ← Nat.mul_assoc]
  refine ⟨h4, h9, e, by unfold dvB; omega_using [e, h4], fun j => by unfold dvArr; omega_using [e], ?_, ?_⟩ <;>
    rw [own] <;> omega_using [h, h4, h9]

/-! ## Offsets from the key operations' base -/

/-- The key operations' base, `base + slot n 45 + 8 - 256`. -/
def bOf (n : Nat) (base : Addr) : Addr := base + BitVec.ofNat 64 (dvB (slot n 45))

theorem off_bOf (n : Nat) (base : Addr) (b : Nat) : off (bOf n base) b = off base (dvB (slot n 45) + b) := by
  simp only [bOf, off, BitVec.add_assoc, BitVec.ofNat_add]

theorem word_bOf (n : Nat) (m : Mem) (base : Addr) (d : Nat) :
    word m (bOf n base) d = word m base (dvB (slot n 45) + d) :=
  congrArg (fun a => m.readW a 64) (off_bOf n base d)

theorem wordsVal_bOf (n : Nat) (m : Mem) (base : Addr) (d k : Nat) :
    wordsVal m (bOf n base) d k = wordsVal m base (dvB (slot n 45) + d) k := by
  induction k generalizing d with
  | zero => simp only [wordsVal]
  | succ k ih =>
    rw [wordsVal, wordsVal, word_bOf, ih, show dvB (slot n 45) + (d + 8) = dvB (slot n 45) + d + 8 by omega_using []]

theorem ofs_bOf {n : Nat} (L : Lay n) (base x : Addr) (hb : base.toNat + 8192 ≤ 2 ^ 64) :
    (dvB (slot n 45) ≤ ofs base x → ofs (bOf n base) x = ofs base x - dvB (slot n 45)) ∧
      (ofs base x < dvB (slot n 45) → 2 ^ 64 - dvB (slot n 45) ≤ ofs (bOf n base) x) := by
  have hx := x.isLt
  have hbl := base.isLt
  obtain hB : dvB (slot n 45) < 8192 := by omega_using [L.b, L.n9]
  simp only [ofs, bOf, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show dvB (slot n 45) < 2 ^ 64 by omega_using [hB])]
  generalize dvB (slot n 45) = v at hB ⊢
  constructor
  · intro h; omega_using [h, hx, hbl, hb, hB]
  · intro h; omega_using [h, hx, hbl, hb, hB]

/-- What the key operations' frame keeps, from the working space's base. -/
theorem unch_of_outs {n : Nat} (L : Lay n) {base : Addr} (hb : base.toNat + 8192 ≤ 2 ^ 64)
    {rs : List (Nat × Nat)} {m m' : Mem} (h : Outs (bOf n base) rs m m')
    (hr : ∀ r ∈ rs, dvB (slot n 45) + r.1 + r.2 ≤ 8192) :
    Unch base (rs.map fun r => (dvB (slot n 45) + r.1, r.2)) m m' := by
  intro x hx
  refine h x fun r hr' => ?_
  obtain hx' := hx _ (List.mem_map_of_mem (f := fun r : Nat × Nat => (dvB (slot n 45) + r.1, r.2)) hr')
  obtain ⟨e1, e2⟩ := ofs_bOf L base x hb
  obtain h6 := hr r hr'
  by_cases hlo : dvB (slot n 45) ≤ ofs base x
  · rw [e1 hlo]; simp only at hx'; omega_using [hx', hlo]
  · have := e2 (by omega_using [hlo]); right; omega_using [this, h6]

theorem _root_.VG.Proof.Weierstrass.RISCV64.WsReg.of_upd {s s' : State} {base : Addr} (h : WsReg s base) {r : Reg} {v : BitVec 64}
    (u : Upd s s' r v) (hr : r ≠ .s5) : WsReg s' base :=
  ⟨(u.other _ (Ne.symm hr)).trans h.s0, u.wr ▸ h.wr, h.nowrap, h.al⟩

/-! ## Immediates past 2047 -/

theorem addImm_ok {is : List Instr} {s : State} {Q : State → Prop} {rd rs : Reg} {v : Nat} (hv : v < 4095)
    (k : ∀ s', Upd s s' rd (s.gpr rs + BitVec.ofNat 64 v) → WP isa (.block is) s' Q) :
    WP isa (.block (addImm rd rs v ++ is)) s Q := by
  unfold addImm
  split
  · rename_i h; rw [List.singleton_append]; exact wp_addi h k
  · rename_i h
    rw [List.cons_append, List.singleton_append, show (2047 : Int) = ((2047 : Nat) : Int) from rfl]
    refine wp_addi (imm := 2047) (by decide) fun s₁ u₁ => wp_addi (by omega_using [hv, h]) fun s₂ u₂ =>
      k s₂ ⟨?_, fun r hr => (u₂.other r hr).trans (u₁.other r hr), u₂.mem.trans u₁.mem, u₂.rd.trans u₁.rd,
        u₂.wr.trans u₁.wr, u₂.sp.trans u₁.sp⟩
    rw [u₂.gpr, u₁.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, show 2047 + (v - 2047) = v by omega_using [h]]

theorem subImm_ok {is : List Instr} {s : State} {Q : State → Prop} {rd rs : Reg} {v : Nat} (hv : v ≤ 4096)
    (k : ∀ s', Upd s s' rd (s.gpr rs - BitVec.ofNat 64 v) → WP isa (.block is) s' Q) :
    WP isa (.block (subImm rd rs v ++ is)) s Q := by
  unfold subImm
  split
  · rename_i h; rw [List.singleton_append]; exact wp_subi h k
  · rename_i h
    rw [List.cons_append, List.singleton_append]
    refine wp_subi (imm := 2048) (by decide) fun s₁ u₁ => wp_subi (by omega_using [hv, h]) fun s₂ u₂ =>
      k s₂ ⟨?_, fun r hr => (u₂.other r hr).trans (u₁.other r hr), u₂.mem.trans u₁.mem, u₂.rd.trans u₁.rd,
        u₂.wr.trans u₁.wr, u₂.sp.trans u₁.sp⟩
    rw [u₂.gpr, u₁.gpr, BitVec.sub_sub, ← BitVec.ofNat_add, show 2048 + (v - 2048) = v by omega_using [h]]

/-! ## The setup -/

/-- The registers the setup changes. -/
abbrev setupRegs : List Reg := [.ra, .t0, .t1, .a0, .a1, .a2, .a3, .a6, .s8, .s9, .s10, .s11]

/-- The setup's code, as its pieces. -/
theorem dvSetup_eq (n m : Nat) : dvSetup n m (slot n 45) =
    ldAt .ra wb (slot n 45) ++ (dvSave ++ (setConst n (dvArr n (slot n 45) 8) m ++
      (addImm .s11 wb (dvB (slot n 45)) ++ ([.li .s9 ((n : Nat) : Int), .li .s10 ((8 * (n + 2) : Nat) : Int),
        .li .s8 ((2 * n : Nat) : Int)] : List Instr)))) := by
  simp only [dvSetup, List.append_assoc]; push_cast; rfl

/-- What the setup leaves. -/
structure SetupOut (n : Nat) (base : Addr) (m : Nat) (s s' : State) : Prop where
  rest : Rest setupRegs s s'
  ra : s'.gpr .ra = word s.mem base (slot n 45)
  s11 : s'.gpr .s11 = bOf n base
  s9 : s'.gpr .s9 = BitVec.ofNat 64 n
  s10 : s'.gpr .s10 = BitVec.ofNat 64 (8 * (n + 2))
  s8 : s'.gpr .s8 = BitVec.ofNat 64 (2 * n)
  a0 : s'.gpr .a0 = s.gpr .s7
  a1 : s'.gpr .a1 = s.gpr .s8
  a2 : s'.gpr .a2 = s.gpr .s9
  a3 : s'.gpr .a3 = s.gpr .s10
  a6 : s'.gpr .a6 = s.gpr .s11
  unch : Unch base [(dvArr n (slot n 45) 8, 8 * n)] s.mem s'.mem
  mv : wordsVal s'.mem base (dvArr n (slot n 45) 8) n = m % 2 ^ (64 * n)

theorem setup_ok {n : Nat} (L : Lay n) {s : State} {base : Addr} (hw : WsReg s base) {m : Nat} :
    WP isa (.block (dvSetup n m (slot n 45))) s (SetupOut n base m s) := by
  obtain a8 := L.arr 8
  rw [dvSetup_eq]
  -- `ra` back.
  refine ldAt_ws hw (by omega_using [L.sv, L.n9]) (by omega_using [L.sv]) fun s₀ u₀ => ?_
  obtain hw₀ := hw.of_upd u₀ (by decide)
  -- The registers kept, in `a0`–`a3` and `a6`.
  rw [dvSave, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append]
  refine wp_mv fun s₁ u₁ => wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => wp_mv fun s₅ u₅ => ?_
  obtain hw₅ := ((((hw₀.of_upd u₁ (by decide)).of_upd u₂ (by decide)).of_upd u₃ (by decide)).of_upd u₄
    (by decide)).of_upd u₅ (by decide)
  obtain R₅ : Rest setupRegs s s₅ :=
    (u₀.rest (by decide)).trans ((((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans
      ((u₃.rest (by decide)).trans (u₄.rest (by decide)))).trans (u₅.rest (by decide)))
  obtain M₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₀.mem]
  -- `m`.
  refine WP.block_append (WP.mono (setConst_ok n hw₅ (o := dvArr n (slot n 45) 8) (x := m) (by omega_using [a8])
    (by omega_using [a8, L.n9])) fun s₇ ⟨r₇, O₇, e₇⟩ => ?_)
  obtain hw₇ := hw₅.of_rest r₇
  -- The key operations' registers.
  refine addImm_ok (by omega_using [L.b, L.n9]) fun s₈ u₈ => wp_li (by omega_using [L.n9]) fun s₁₀ u₁₀ =>
    wp_li (by omega_using [L.n9]) fun s₁₁ u₁₁ => wp_li (by omega_using [L.n9]) fun s₁₂ u₁₂ => WP.block_nil ?_
  obtain M : s₁₂.mem = s₇.mem := by rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₈.mem]
  obtain R : Rest setupRegs s s₁₂ :=
    (R₅.trans (r₇.mono (by decide))).trans (((u₈.rest (by decide)).trans
      ((u₁₀.rest (by decide)).trans (u₁₁.rest (by decide)))).trans (u₁₂.rest (by decide)))
  obtain ga : ∀ r, r ∈ [Reg.a0, .a1, .a2, .a3, .a6] → s₁₂.gpr r = s₅.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
        u₈.other _ (by decide), r₇.gpr _ (by decide)]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
      u₈.other _ (by decide), r₇.gpr _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), u₀.gpr]
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₈.gpr, hw₇.s0]; rfl
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr]
  · rw [u₁₂.other _ (by decide), u₁₁.gpr]
  · rw [u₁₂.gpr]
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

/-- A postcondition with the stack pointer kept, which every execution does. -/
theorem WP.with_sp {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ s'.sp = s.sp := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.sp he⟩

theorem bOf_toNat {n : Nat} (L : Lay n) {base : Addr} (hb : base.toNat + 8192 ≤ 2 ^ 64) :
    (bOf n base).toNat = base.toNat + dvB (slot n 45) := by
  obtain hB : dvB (slot n 45) < 8192 := by omega_using [L.b, L.n9]
  simp only [bOf, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show dvB (slot n 45) < 2 ^ 64 by omega_using [hB])]
  omega_using [hb, hB]

/-- The arrays' places, from the key operations' base and from the working space's. -/
theorem arr_eq {n : Nat} (L : Lay n) (j : Nat) :
    dvB (slot n 45) + VG.Proof.Rsa.RISCV64.Keys.arr n j = dvArr n (slot n 45) j := by
  obtain e := L.arr j
  simp only [VG.Proof.Rsa.RISCV64.Keys.arr, VG.Proof.Rsa.RISCV64.Keys.S, VG.Impl.Rsa.RISCV64.Keys.hdr]
  rw [e, Nat.mul_comm j]; omega_using [L.b, L.n4]

/-- The key operations' context, from the setup's. -/
theorem ctx_of {n : Nat} (L : Lay n) {s s' : State} {base : Addr} {m : Nat} (hw : WsReg s base)
    (h : SetupOut n base m s s') : Ctx s' (bOf n base) (VG.Proof.Rsa.RISCV64.Keys.arr n 15) n 15 (2 * n) := by
  have hn := hw.nowrap
  have hal := hw.al
  obtain e15 := arr_eq L 15
  obtain a15 := L.arr 15
  refine ⟨⟨⟨⟨base, dvB (slot n 45), 8192, ?_, rfl, by omega_using [e15, a15, L.n9], by decide⟩, ?_, ?_⟩,
    Nat.le_refl _, by omega_using [L.n4], by omega_using [L.n9], h.s9, h.s10, h.s11⟩, h.s8,
    by omega_using [L.n4], Nat.le_refl _, Nat.le_refl _, L.n4⟩
  · rw [h.rest.wr]; exact hw.wr
  · rw [bOf_toNat L hn]; omega_using [hn, e15, a15, L.n9]
  · rw [bOf_toNat L hn]; omega_using [hal, L.b]

theorem lt2 {n x : Nat} (h : x < 2 ^ (64 * n)) : x < 2 ^ (32 * (2 * n)) := by
  rwa [show 32 * (2 * n) = 64 * n by omega_using []]

/-- The divsteps from the setup: `DivstepsOut`, with the stack pointer. -/
theorem steps_ok [InvLaw] {n : Nat} (L : Lay n) {s s' : State} {base : Addr} {m : Nat} (hw : WsReg s base)
    (h : SetupOut n base m s s') (hm : m < 2 ^ (64 * n)) (hodd : m % 2 = 1) :
    WP isa (Impl.Rsa.RISCV64.InvBatch.callDivsteps 248) s' fun t =>
      DivstepsOut (bOf n base) (VG.Proof.Rsa.RISCV64.Keys.arr n 15) n 15 (2 * n)
        (wordsVal s'.mem base (dvArr n (slot n 45) 0) n) m s' t [248] ∧ t.sp = s'.sp := by
  have hx := lt2 (wordsVal_lt s'.mem base (dvArr n (slot n 45) 0) n)
  have hm' := lt2 hm
  have hc := ctx_of L hw h
  refine WP.with_sp (InvLaw.callDivsteps_ok (d := 248) (x := wordsVal s'.mem base (dvArr n (slot n 45) 0) n)
    (m := m) hc (by decide) (by decide) (by decide) ?_ hx ?_ hm' hodd)
  · show wordsVal s'.mem (bOf n base) (VG.Proof.Rsa.RISCV64.Keys.arr n 0) n = _
    rw [wordsVal_bOf, arr_eq L]
  · show wordsVal s'.mem (bOf n base) (VG.Proof.Rsa.RISCV64.Keys.arr n 8) n = _
    rw [wordsVal_bOf, arr_eq L]; exact h.mv.trans (Nat.mod_eq_of_lt hm)

/-! ## The end -/

/-- A number of `n + 1` words below `2^(64 n)` is its low `n` words'. -/
theorem wordsVal_succ {m : Mem} {b : Addr} {d n : Nat} (h : wordsVal m b d (n + 1) < 2 ^ (64 * n)) :
    wordsVal m b d (n + 1) = wordsVal m b d n := by
  have e := wordsVal_succ_top m b d n
  generalize 2 ^ (64 * n) = P at e h
  generalize (word m b (d + 8 * n)).toNat = w at e
  by_cases h0 : w = 0
  · rw [e, h0, Nat.mul_zero, Nat.add_zero]
  · exfalso
    have h1 := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero h0)
    have h2 : P ≤ wordsVal m b d (n + 1) := by rw [e]; exact Nat.le_add_left_of_le h1
    exact absurd h (Nat.not_lt.mpr h2)

/-- The end's code, as its pieces. -/
theorem dvEnd_eq (n m : Nat) : dvEnd n m (slot n 45) ++ sdAt .ra wb (slot n 45) =
    subImm wb .s11 (dvB (slot n 45)) ++ (dvRestore ++ (setConst n (dvArr n (slot n 45) 1) (dvC n m) ++
      (setConst n (dvArr n (slot n 45) 2) 0 ++ (zeroMask n (dvArr n (slot n 45) 0) ++
        (sel n (dvArr n (slot n 45) 1) (dvArr n (slot n 45) 1) (dvArr n (slot n 45) 2) ++
          sdAt .ra wb (slot n 45)))))) := by
  simp only [dvEnd, List.append_assoc]

/-- The end's arithmetic: from `a K x ≡ gcd(m, x)` and `acc R ≡ a C` with `C = K R³ mod m`, or `0` for
`x = 0`, `acc` is in Montgomery's form the power `m - 2` of `x` (`InvToM`). -/
theorem toM_end {m R X A Cv acc K : Nat} [NeZero m] (hI : InvToM m) (hm2 : 2 < m) (hU : UnitMod m R) (hX : X < m)
    (hg : X ≠ 0 → Nat.gcd m X = 1) (hcong : ((A : Int) * (K : Int) * X) % m = (Nat.gcd m X : Int) % m)
    (hC : Cv = if X = 0 then 0 else K * R ^ 3 % m) (hacc : acc * R % m = A * Cv % m) :
    toM m R acc = toM m R X ^ (m - 2) := by
  by_cases hX0 : X = 0
  · refine hI (a := Cv) (Cs := A) (K := K) (f := 1) hm2 hU hX (fun _ => by rw [hC]; simp only [hX0, ↓reduceIte])
      (fun h => absurd hX0 h) (fun h => absurd hX0 h) (by rw [hacc, Nat.mul_comm])
  · simp only [hX0, ↓reduceIte] at hC
    refine hI (a := A) (Cs := Cv) (K := K) (f := 1) hm2 hU hX (fun h => absurd h hX0) (fun _ => ?_) (fun _ => ?_) hacc
    · rw [hg hX0] at hcong
      rw [Int.one_mul, Int.mul_comm (X : Int), Int.mul_assoc, Int.mul_comm (X : Int), ← Int.mul_assoc]
      exact_mod_cast hcong
    · rw [hC, Int.natCast_emod, Int.one_mul]
      push_cast
      exact Int.emod_emod _ _

theorem dvC_lt_of {n m : Nat} (h : 0 < m) : dvC n m < m := Nat.mod_lt _ h

theorem dvR_lt_of {n m : Nat} (h : 0 < m) : dvR n m < m := Nat.mod_lt _ h

/-- What the inversion writes: `ra`'s word, the result, from the next word (array 0) to the field
functions' own space, and that space. -/
abbrev divW (n acc : Nat) : List (Nat × Nat) :=
  [(slot n 45, 8), (acc, 8 * n), (slot n 45 + 8, own n - (slot n 45 + 8)), (own n, 64 * n)]

/-- A range within `ra`'s word, from the next word to the field functions' own space, or that space, is
within what the inversion writes. -/
theorem cover_fixed {n : Nat} (L : Lay n) (acc : Nat) {w : Nat × Nat}
    (h : (slot n 45 ≤ w.1 ∧ w.1 + w.2 ≤ slot n 45 + 8) ∨ (slot n 45 + 8 ≤ w.1 ∧ w.1 + w.2 ≤ own n) ∨
      (own n ≤ w.1 ∧ w.1 + w.2 ≤ own n + 64 * n)) :
    ∃ w' ∈ divW n acc, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨(slot n 45, 8), by simp, a, b⟩
  · exact ⟨(slot n 45 + 8, own n - (slot n 45 + 8)), by simp, a, by omega_using [b, L.sv, L.ow]⟩
  · exact ⟨(own n, 64 * n), by simp, a, b⟩

theorem nu2 (n : Nat) : VG.Proof.Rsa.RISCV64.InvBatch.nu (2 * n) = n := by
  simp only [VG.Proof.Rsa.RISCV64.InvBatch.nu]; omega_using []

/-- The inversion's code from `x mod m` in array 0: `[acc]`, in Montgomery's form, is the power `m - 2` of
`x mod m`, below `m`. -/
theorem divInvTail_ok [InvLaw] {n : Nat} (L : Lay n) {P : ChainCfg} {F : Field} (hF : FieldOk F)
    (hk : F.S.k = n) {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * n))
    (hodd : m % 2 = 1) (hU : UnitMod m (2 ^ (64 * n))) (hI : InvToM m)
    (hg : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1) (hacc : P.acc + 8 * n ≤ slot n 45) {s : State} {base : Addr}
    (hw : WsReg s base) (hx : wordsVal s.mem base (dvArr n (slot n 45) 0) n < m) :
    WP isa (.seq (.block (dvSetup n m (slot n 45))) <|
      .seq (Impl.Rsa.RISCV64.InvBatch.callDivsteps 248) <|
      .seq (.block (dvEnd n m (slot n 45) ++ sdAt .ra wb (slot n 45))) <|
      .seq (mulCall F P.acc (dvArr n (slot n 45) 6) (dvArr n (slot n 45) 1))
        (.block (ldAt .ra wb (slot n 45)))) s fun s' =>
      Kc s s' ∧ s'.gpr .ra = word s.mem base (slot n 45) ∧
      Unch base (divW n P.acc) s.mem s'.mem ∧ wordsVal s'.mem base P.acc n < m ∧
      toM m (2 ^ (64 * n)) (wordsVal s'.mem base P.acc n) =
        toM m (2 ^ (64 * n)) (wordsVal s.mem base (dvArr n (slot n 45) 0) n) ^ (m - 2) := by
  have hnw := hw.nowrap
  obtain a0 := L.arr 0
  obtain a1 := L.arr 1
  obtain a2 := L.arr 2
  obtain a6 := L.arr 6
  obtain a8 := L.arr 8
  obtain esv := L.sv
  obtain eb := L.b
  obtain ow := L.ow
  obtain ow' := L.ow'
  obtain n4 := L.n4
  obtain n9 := L.n9
  -- The setup.
  refine WP.seq (WP.mono (setup_ok L (m := m) hw) fun s₁ h₁ => ?_)
  obtain x₁ : wordsVal s₁.mem base (dvArr n (slot n 45) 0) n = wordsVal s.mem base (dvArr n (slot n 45) 0) n :=
    h₁.unch.wordsVal (by simp only [List.mem_singleton, forall_eq]; omega_using [a0, a8])
      (by omega_using [a0, n9])
  -- The divsteps.
  refine WP.seq (WP.mono (steps_ok L hw h₁ hmR hodd) fun t ⟨D, tsp⟩ => ?_)
  rw [x₁] at D
  -- What the divsteps write, from the working space's base.
  obtain Uf := unch_of_outs L hnw D.frame (by
    simp only [VG.Proof.Rsa.RISCV64.Keys.ranges, invArrs, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true, VG.Proof.Rsa.RISCV64.Keys.arr,
      VG.Proof.Rsa.RISCV64.Keys.S, VG.Impl.Rsa.RISCV64.Keys.hdr]
    and_intros <;> omega_using [eb, n9])
  simp only [VG.Proof.Rsa.RISCV64.Keys.ranges, invArrs, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, VG.Proof.Rsa.RISCV64.Keys.arr, VG.Proof.Rsa.RISCV64.Keys.S, VG.Impl.Rsa.RISCV64.Keys.hdr]
    at Uf
  obtain t11 : t.gpr .s11 = bOf n base := D.ctx.ws.s11
  -- `s5`, the registers back, `C` or `0`, and `ra` stored.
  rw [dvEnd_eq]
  refine WP.seq ?_
  refine subImm_ok (by omega_using [eb, n9]) fun t₀ u₀ => ?_
  obtain hw₀ : WsReg t₀ base := ⟨by rw [u₀.gpr, t11, bOf, BitVec.add_sub_cancel], by
    rw [u₀.wr, D.keep.2.2, h₁.rest.wr]; exact hw.wr, hnw, hw.al⟩
  rw [dvRestore, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append]
  refine wp_mv fun t₁ u₁ => wp_mv fun t₂ u₂ => wp_mv fun t₃ u₃ => wp_mv fun t₄ u₄ => wp_mv fun t₅ u₅ => ?_
  obtain hw₅ := ((((hw₀.of_upd u₁ (by decide)).of_upd u₂ (by decide)).of_upd u₃ (by decide)).of_upd u₄
    (by decide)).of_upd u₅ (by decide)
  obtain M₅ : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₀.mem]
  -- `C` and `0`, the mask of `x = 0`, and `C` or `0`.
  refine WP.block_append (WP.mono (setConst_ok n hw₅ (o := dvArr n (slot n 45) 1) (x := dvC n m)
    (by omega_using [a1]) (by omega_using [a1, n9])) fun t₆ ⟨r₆, O₆, e₆⟩ => ?_)
  obtain hw₆ := hw₅.of_rest r₆
  refine WP.block_append (WP.mono (setConst_ok n hw₆ (o := dvArr n (slot n 45) 2) (x := 0)
    (by omega_using [a2]) (by omega_using [a2, n9])) fun t₇ ⟨r₇, O₇, e₇⟩ => ?_)
  obtain hw₇ := hw₆.of_rest r₇
  refine WP.block_append (WP.mono (zeroMask_ok (n := n) hw₇ (a := dvArr n (slot n 45) 0) (by omega_using [a0])
    (by omega_using [a0, n9])) fun t₈ ⟨r₈, m₈, a₈⟩ => ?_)
  obtain hw₈ := hw₇.of_rest r₈
  obtain xt : wordsVal t₇.mem base (dvArr n (slot n 45) 0) n = wordsVal s.mem base (dvArr n (slot n 45) 0) n := by
    rw [O₇.wordsVal (by omega_using [a0, a2]) (by omega_using [a0, n9]),
      O₆.wordsVal (by omega_using [a0, a1]) (by omega_using [a0, n9]), M₅,
      Uf.wordsVal (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; and_intros <;> omega_using [a0, eb, esv]) (by omega_using [a0, n9]), x₁]
  refine WP.block_append (WP.mono (sel_ok (decide (wordsVal s.mem base (dvArr n (slot n 45) 0) n = 0)) n hw₈
    (o := dvArr n (slot n 45) 1) (a := dvArr n (slot n 45) 1) (b := dvArr n (slot n 45) 2) (by rw [a₈, xt])
    (by omega_using [a1]) (by omega_using [a1]) (by omega_using [a2]) (by omega_using [a1, n9])
    (by omega_using [a1, n9]) (by omega_using [a2, n9]) (.inl (Nat.le_refl _)) (by omega_using [a1, a2]))
    fun t₉ ⟨e₉, r₉, O₉⟩ => ?_)
  obtain hw₉ := hw₈.of_rest r₉
  rw [← List.append_nil (sdAt .ra wb (slot n 45))]
  refine sdAt_ws hw₉ (by decide) (by omega_using [esv, n9]) (by omega_using [esv]) fun t₁₀ m₁₀ => WP.block_nil ?_
  obtain hw₁₀ := hw₉.of_kp (Kp.of_mupd m₁₀)
  obtain O₁₀ : Outside base (slot n 45) 8 t₉.mem t₁₀.mem := by
    rw [m₁₀.mem]; exact writeW_outside _ _ _ (by omega_using [esv, n9])
  -- `a`, and `C` (or `0`), read back.
  obtain A₁₀ : wordsVal t.mem base (dvArr n (slot n 45) 6) (n + 1) < m := by
    have h : wordsVal t.mem (bOf n base) (VG.Proof.Rsa.RISCV64.Keys.arr n 6)
        (VG.Proof.Rsa.RISCV64.InvBatch.nu (2 * n) + 1) < m := D.scaled_lt
    rw [wordsVal_bOf, arr_eq L, nu2] at h
    exact h
  obtain A₉ : wordsVal t.mem base (dvArr n (slot n 45) 6) (n + 1) = wordsVal t.mem base (dvArr n (slot n 45) 6) n :=
    wordsVal_succ (Nat.lt_trans A₁₀ hmR)
  obtain U₉₁₀ : Unch base [(dvArr n (slot n 45) 1, 8 * n), (dvArr n (slot n 45) 2, 8 * n), (slot n 45, 8)]
      t₅.mem t₁₀.mem :=
    (((O₆.unch.trans O₇.unch).trans ((show Unch base [] t₇.mem t₈.mem from fun x _ => by rw [m₈]).trans
      O₉.unch)).trans O₁₀.unch).mono fun w hw' => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hw' with ((h | h) | h) | h <;> subst h <;>
          first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  obtain av : wordsVal t₁₀.mem base (dvArr n (slot n 45) 6) n = wordsVal t.mem base (dvArr n (slot n 45) 6) n := by
    rw [U₉₁₀.wordsVal (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; and_intros <;> omega_using [a1, a2, a6, esv]) (by omega_using [a6, n9]), M₅]
  obtain cv : wordsVal t₁₀.mem base (dvArr n (slot n 45) 1) n =
      if wordsVal s.mem base (dvArr n (slot n 45) 0) n = 0 then 0 else dvC n m % 2 ^ (64 * n) := by
    rw [O₁₀.wordsVal (by omega_using [a1, esv]) (by omega_using [a1, n9]), e₉, m₈, e₇,
      O₇.wordsVal (by omega_using [a1, a2]) (by omega_using [a1, n9]), e₆]
    by_cases h0 : wordsVal s.mem base (dvArr n (slot n 45) 0) n = 0
    · simp only [h0, decide_true, ite_true, Nat.zero_mod]
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  obtain dvC_lt : dvC n m < m := dvC_lt_of (by omega_using [hm2])
  obtain cv_lt : wordsVal t₁₀.mem base (dvArr n (slot n 45) 1) n < m := by
    rw [cv]; split
    · omega_using [hm2]
    · rw [Nat.mod_eq_of_lt (Nat.lt_trans dvC_lt hmR)]; exact dvC_lt
  -- `acc = a C / R`.
  have k8 : ∀ x, x + 8 * n ≤ own n → x + 8 * F.S.k ≤ own F.S.k := fun x hx => by rw [hk]; exact hx
  refine WP.seq (WP.mono (mulCall_ok hF hw₁₀ (o := P.acc) (a := dvArr n (slot n 45) 6) (b := dvArr n (slot n 45) 1)
    (k8 _ (by omega_using [hacc, esv, ow])) (k8 _ (by omega_using [a6, ow])) (k8 _ (by omega_using [a1, ow]))
    (by omega_using [hacc, esv, n9]) (by omega_using [a6, n9]) (by omega_using [a1, n9])
    (by rw [hk, hm]; exact cv_lt)) fun t₁₁ ⟨C₁₁, lt₁₁, e₁₁⟩ => ?_)
  rw [hk, hm] at lt₁₁ e₁₁
  obtain hw₁₁ := hw₁₀.of_kp C₁₁.kp
  have U₁₁ : Unch base [(P.acc, 8 * n), (own n, 64 * n)] t₁₀.mem t₁₁.mem := by
    have u : Unch base [(P.acc, 8 * F.S.k), (own F.S.k, 64 * F.S.k)] t₁₀.mem t₁₁.mem := C₁₁.mem
    rw [hk] at u; exact u
  -- `ra` back.
  rw [← List.append_nil (ldAt .ra wb (slot n 45))]
  refine ldAt_ws hw₁₁ (by omega_using [esv, n9]) (by omega_using [esv]) fun t₁₂ u₁₂ => WP.block_nil ?_
  -- The registers.
  obtain g₅ : ∀ r, r ∉ [Reg.s11, .s10, .s9, .s8, .s7, .s5] → t₅.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₅.other _ hr.1, u₄.other _ hr.2.1, u₃.other _ hr.2.2.1, u₂.other _ hr.2.2.2.1, u₁.other _ hr.2.2.2.2.1,
      u₀.other _ hr.2.2.2.2.2]
  obtain ka : ∀ r, r ∈ [Reg.a0, .a1, .a2, .a3, .a6] → t.gpr r = s₁.gpr r := fun r hr => by
    refine D.keep.gpr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain g₀ : ∀ r, r ∈ [Reg.a0, .a1, .a2, .a3, .a6] → t₀.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rw [u₀.other _ (by decide)]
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
  obtain eo : ∀ r, r ∉ [Reg.s11, .s10, .s9, .s8, .s7, .s5] → r ∉ invRegs → r ∉ setupRegs →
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
  obtain sep : ∀ w ∈ [(P.acc, 8 * n), (own n, 64 * n)], slot n 45 + 8 ≤ w.1 ∨ w.1 + w.2 ≤ slot n 45 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr hacc, .inl (by omega_using [esv, ow])⟩
  obtain ra₁₂ : t₁₂.gpr .ra = word s.mem base (slot n 45) := by
    rw [u₁₂.gpr, U₁₁.word sep (by omega_using [esv, n9]), m₁₀.mem, word_writeW_self, r₉.gpr _ (by decide),
      r₈.gpr _ (by decide), r₇.gpr _ (by decide), r₆.gpr _ (by decide), g₅ _ (by decide), D.keep.gpr (by decide),
      h₁.ra]
  refine ⟨⟨fun r hr hr1 => ?_, ?_, ?_, ?_⟩, ra₁₂, ?_, ?_, ?_⟩
  · rw [e1210 r hr, e105 r hr]
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eo _ (by decide) (by decide) (by decide)
    · exact absurd rfl hr1
    all_goals first | (rw [hw₅.s0, hw.s0]; done) | exact e7 | exact e8 | exact e9 | exact e10 | exact e11 |
      exact eo _ (by decide) (by decide) (by decide)
  · rw [u₁₂.rd, C₁₁.kp.rd, m₁₀.rd, r₉.rd, r₈.rd, r₇.rd, r₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, u₀.rd,
      D.keep.2.1, h₁.rest.rd]
  · rw [u₁₂.wr, C₁₁.kp.wr, m₁₀.wr, r₉.wr, r₈.wr, r₇.wr, r₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, u₀.wr,
      D.keep.2.2, h₁.rest.wr]
  · rw [u₁₂.sp, C₁₁.kp.sp, m₁₀.sp, r₉.sp, r₈.sp, r₇.sp, r₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, u₀.sp, tsp,
      h₁.rest.sp]
  · -- The memory.
    have U := ((h₁.unch.trans Uf).trans ((show Unch base [] t.mem t₅.mem from fun x _ => by rw [M₅]).trans
      U₉₁₀)).trans U₁₁
    rw [← u₁₂.mem] at U
    refine U.cover fun w hw' => ?_
    rcases List.mem_append.mp hw' with h | h
    · refine cover_fixed L _ ?_
      clear hw'
      revert w h
      simp only [List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true, List.nil_append]
      and_intros <;> omega_using [a0, a1, a2, a8, eb, esv, ow, n4, n9]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨(P.acc, 8 * n), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact cover_fixed L _ (.inr (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
  · rw [u₁₂.mem]; exact lt₁₁
  · obtain hcong := D.congruence
    rw [show VG.Proof.Rsa.RISCV64.Keys.arr n VG.Impl.Rsa.RISCV64.InvBatch.aA =
      VG.Proof.Rsa.RISCV64.Keys.arr n 6 from rfl, nu2, wordsVal_bOf, arr_eq L, A₉] at hcong
    refine toM_end (A := wordsVal t.mem base (dvArr n (slot n 45) 6) n)
      (Cv := wordsVal t₁₀.mem base (dvArr n (slot n 45) 1) n) (K := 2 ^ (5 * (3 * n + 2))) hI hm2 hU hx
      (fun h => hg _ h hx) ?_ ?_ ?_
    · rw [Int.natCast_pow]; exact hcong
    · rw [cv]; split
      · rfl
      · rw [Nat.mod_eq_of_lt (Nat.lt_trans dvC_lt hmR), dvC]
    · rw [u₁₂.mem, e₁₁, av]

/-- The inversion's code: `[acc]`, in Montgomery's form, is the power `m - 2` of `[base]`, below `m`. -/
theorem divInvFn_ok [InvLaw] {n : Nat} (L : Lay n) {P : ChainCfg} {F : Field} (hF : FieldOk F) (hk : F.S.k = n)
    (hn : P.M.n = n) {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * n))
    (hodd : m % 2 = 1) (hU : UnitMod m (2 ^ (64 * n))) (hI : InvToM m)
    (hg : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1) (hacc : P.acc + 8 * n ≤ slot n 45)
    (hxb : P.base + 8 * n ≤ slot n 45) {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (divInvFn P F m (slot n 45)) s fun s' => Kc s s' ∧ s'.gpr .ra = s.gpr .ra ∧
      Unch base (divW n P.acc) s.mem s'.mem ∧ wordsVal s'.mem base P.acc n < m ∧
      toM m (2 ^ (64 * n)) (wordsVal s'.mem base P.acc n) =
        toM m (2 ^ (64 * n)) (wordsVal s.mem base P.base n) ^ (m - 2) := by
  have hnw := hw.nowrap
  obtain a0 := L.arr 0
  obtain a1 := L.arr 1
  obtain esv := L.sv
  obtain ow := L.ow
  obtain n9 := L.n9
  rw [divInvFn, hn]
  -- `ra` kept, and `R mod m` in array 1.
  refine WP.seq (sdAt_ws hw (by decide) (by omega_using [esv, n9]) (by omega_using [esv]) fun s₀ m₀ => ?_)
  obtain hw₀ := hw.of_kp (Kp.of_mupd m₀)
  obtain O₀ : Outside base (slot n 45) 8 s.mem s₀.mem := by
    rw [m₀.mem]; exact writeW_outside _ _ _ (by omega_using [esv, n9])
  refine WP.mono (setConst_ok n hw₀ (o := dvArr n (slot n 45) 1) (x := dvR n m) (by omega_using [a1])
    (by omega_using [a1, n9])) fun s₀' ⟨r₀, O₀', e₀⟩ => ?_
  obtain hw₀' := hw₀.of_rest r₀
  -- `x mod m`.
  have k8 : ∀ x, x + 8 * n ≤ own n → x + 8 * F.S.k ≤ own F.S.k := fun x hx => by rw [hk]; exact hx
  obtain mlt : dvR n m < m := dvR_lt_of (by omega_using [hm2])
  obtain one₀ : wordsVal s₀'.mem base (dvArr n (slot n 45) 1) n = dvR n m := by
    rw [e₀]; exact Nat.mod_eq_of_lt (Nat.lt_trans mlt hmR)
  obtain one_lt : wordsVal s₀'.mem base (dvArr n (slot n 45) 1) n < m := by rw [one₀]; exact mlt
  refine WP.seq (WP.mono (mulCall_ok hF hw₀' (o := dvArr n (slot n 45) 0) (a := P.base)
    (b := dvArr n (slot n 45) 1) (k8 _ (by omega_using [a0, ow])) (k8 _ (by omega_using [hxb, esv, ow]))
    (k8 _ (by omega_using [a1, ow])) (by omega_using [a0, n9]) (by omega_using [hxb, esv, n9])
    (by omega_using [a1, n9]) (by rw [hk, hm]; exact one_lt))
    fun s₁ ⟨C₁, lt₁, e₁⟩ => ?_)
  rw [hk, hm] at lt₁ e₁
  obtain hw₁ := hw₀'.of_kp C₁.kp
  have U₁ : Unch base [(dvArr n (slot n 45) 0, 8 * n), (own n, 64 * n)] s₀'.mem s₁.mem := by
    have u : Unch base [(dvArr n (slot n 45) 0, 8 * F.S.k), (own F.S.k, 64 * F.S.k)] s₀'.mem s₁.mem := C₁.mem
    rw [hk] at u; exact u
  -- The rest.
  refine WP.mono (divInvTail_ok L hF hk hm hm2 hmR hodd hU hI hg hacc hw₁ lt₁) fun s' ⟨K', ra', U', lt', v'⟩ =>
    ⟨(Kp.of_mupd m₀).kc.trans ((Kc.of_rest r₀).trans (C₁.kp.kc.trans K')), ?_, ?_, lt', ?_⟩
  · rw [ra', U₁.word (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; and_intros <;> omega_using [a0, esv, ow]) (by omega_using [esv, n9]),
      O₀'.word (by omega_using [a1, esv]) (by omega_using [esv, n9]), m₀.mem, word_writeW_self]
  · refine (((O₀.unch.trans O₀'.unch).trans U₁).trans U').cover fun w hw' => ?_
    rcases List.mem_append.mp hw' with h | h
    · refine cover_fixed L _ ?_
      clear hw'
      revert w h
      simp only [List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      and_intros <;> omega_using [a0, a1, esv, ow, n9]
    · exact ⟨w, h, Nat.le_refl _, Nat.le_refl _⟩
  · rw [v', toM_mul hU (A := wordsVal s₀'.mem base P.base n) (B := wordsVal s₀'.mem base (dvArr n (slot n 45) 1) n)
      e₁, one₀, dvR, toM_one hU, Fin.mul_one, O₀'.wordsVal (by omega_using [hxb, esv, a1])
        (by omega_using [hxb, esv, n9]),
      O₀.wordsVal (by omega_using [hxb]) (by omega_using [hxb, esv, n9])]

/-- What the inversion modulo `m` needs beyond the code: the divsteps' law (`InvLaw`, of RSA's key
operations), and `m` prime, as `InvToM` reads it and its gcd with what is below it. The curves'
proofs take it as they take the group law (`Law`), from a module of their own that their
registrations import (`Proof/P384/RISCV64/Law.lean`), which proves it with the algebra that the
proofs of the code need not import. -/
structure DivOk (m : Nat) [NeZero m] : Prop where
  law : InvLaw
  toM : InvToM m
  gcd : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1

/-- `divInvFn` called as a function of its own: what `chainCall_ok` says of the chain, but for the
working space it writes (`divW`). -/
theorem divInvCall_ok {n : Nat} (h4 : 4 ≤ n) (h9 : n ≤ 9) {P : ChainCfg} {F : Field} (hF : FieldOk F)
    (hk : F.S.k = n) (hn : P.M.n = n) {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m)
    (hmR : m < 2 ^ (64 * n)) (hodd : m % 2 = 1) (hU : UnitMod m (2 ^ (64 * n))) (hD : DivOk m)
    (hacc : P.acc + 8 * n ≤ slot n 45) (hxb : P.base + 8 * n ≤ slot n 45) {name : String}
    {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.call name (divInvFn P F m (slot n 45))) s fun s' => Kc s s' ∧
      Unch base (divW n P.acc) s.mem s'.mem ∧ wordsVal s'.mem base P.acc n < m ∧
      toM m (2 ^ (64 * n)) (wordsVal s'.mem base P.acc n) =
        toM m (2 ^ (64 * n)) (wordsVal s.mem base P.base n) ^ (m - 2) := by
  haveI := hD.law
  obtain hu : WsReg s.callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hw.s0, by rw [State.callEntry_wr]; exact hw.wr, hw.nowrap,
      hw.al⟩
  refine callBody_wp ?_
  refine WP.mono (divInvFn_ok (lay h4 h9) hF hk hn hm hm2 hmR hodd hU hD.toM hD.gcd hacc hxb hu)
    fun s' ⟨K, ra, U, lt, v⟩ => ⟨ra, ⟨fun r hr h1 => ?_, ?_, ?_, ?_⟩, by rw [← State.callEntry_mem s]; exact U, lt,
      by rw [v, State.callEntry_mem]⟩
  · rw [K.gpr r hr h1, State.callEntry_gpr _ (fun h => preserved_not_link r hr h)]
  · rw [K.rd]; rfl
  · rw [K.wr]; rfl
  · rw [K.sp]; rfl

/-- A prime's gcd with a number below it and not zero. -/
theorem gcd_of_isPrime {m : Nat} (h : IsPrime m) : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1 := by
  intro X h0 h1
  rcases h.2 _ (Nat.gcd_dvd_left m X) with e | e
  · exact e
  · have : m ∣ X := e ▸ Nat.gcd_dvd_right m X
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) this) (Nat.not_le.mpr h1)

end VG.Proof.Ecdh.RISCV64.DivInv
