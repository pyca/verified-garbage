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

`divInvCall_ok`: `Impl/Ecdh/RISCV64.lean`'s `divInvCall`, for numbers of 6
words with `ra` kept at slot 45 (byte 2224), meets what `chainCall_ok`
(`Proof/Weierstrass/RISCV64/Ladder.lean`) says of the chain: the result `acc`
below `m`, in Montgomery's form the base's power `m - 2`, the registers but
`s1` and the caller-saved ones kept, and the working space changed only at
`ra`'s word, `acc`, and from the chain's table (byte 2272) to the end of the
field functions' own space (byte 4096).

The key operations' working space is at `B = base + 2016`
(`Proof/Rsa/RISCV64/KeyLayout.lean`'s `Ws`, with `w = 6`, arrays of 64 bytes
from `B + 256`, 15 of them): the setup (`setup_ok`) gives their context
(`Ctx`), `x` in array 0 and `m` in array 8; the divsteps
(`InvLaw.callDivsteps_ok`) leave `a` in array 6 with
`a 2^100 x ≡ gcd(m, x)`; and the end multiplies `a` by the constant of
array 10, `2^100 R³ mod m` (or `0` for `x = 0`), which `InvToM` reads as the
inverse. Before the setup, `x mod m` goes to array 0, by a multiplication by
`R mod m`, which the code stores in array 13 itself. What the proof needs
beyond the code (`DivOk`: the divsteps' law, and `m` prime) its callers take
as a hypothesis, as they take the group law.
-/

@[expose] public section

namespace VG.Proof.Ecdh.RISCV64.DivInv

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdh.RISCV64
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Bignum.RISCV64 (Scr)
open VG.Proof.Rsa.RISCV64 (InvLaw)
open VG.Proof.Rsa.RISCV64.Keys (Ws num)
open VG.Proof.Rsa.RISCV64.InvBatch (Ctx DivstepsOut invArrs invRegs)

/-! ## Offsets from the key operations' base -/

/-- The key operations' base, `base + 2016`. -/
def bOf (base : Addr) : Addr := base + BitVec.ofNat 64 2016

theorem off_bOf (base : Addr) (b : Nat) : off (bOf base) b = off base (2016 + b) := by
  simp only [bOf, off, BitVec.add_assoc, BitVec.ofNat_add]

theorem word_bOf (m : Mem) (base : Addr) (d : Nat) : word m (bOf base) d = word m base (2016 + d) :=
  congrArg (fun a => m.readW a 64) (off_bOf base d)

theorem wordsVal_bOf (m : Mem) (base : Addr) (d k : Nat) :
    wordsVal m (bOf base) d k = wordsVal m base (2016 + d) k := by
  induction k generalizing d with
  | zero => simp only [wordsVal]
  | succ k ih =>
    rw [wordsVal, wordsVal, word_bOf, ih, show 2016 + (d + 8) = 2016 + d + 8 by omega_using []]

/-- An offset of `base` at least `2016` is that less `2016` of `bOf base`; one
below is past `2^64 - 2016`. -/
theorem ofs_bOf (base x : Addr) (hb : base.toNat + 8192 ≤ 2 ^ 64) :
    (2016 ≤ ofs base x → ofs (bOf base) x = ofs base x - 2016) ∧
      (ofs base x < 2016 → 2 ^ 64 - 2016 ≤ ofs (bOf base) x) := by
  have hx := x.isLt
  have hbl := base.isLt
  simp only [ofs, bOf, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  constructor
  · intro h; omega_using [h, hx, hbl, hb]
  · intro h; omega_using [h, hx, hbl, hb]

/-- What the key operations' frame keeps, from the working space's base: only
their arrays and slots changed, all within the `Z ≤ 6176` bytes from `B`. -/
theorem unch_of_outs {base : Addr} (hb : base.toNat + 8192 ≤ 2 ^ 64) {rs : List (Nat × Nat)} {m m' : Mem}
    (h : Outs (bOf base) rs m m') (hr : ∀ r ∈ rs, r.1 + r.2 ≤ 6176) :
    Unch base (rs.map fun r => (2016 + r.1, r.2)) m m' := by
  intro x hx
  refine h x fun r hr' => ?_
  obtain hx' := hx _ (List.mem_map_of_mem (f := fun r : Nat × Nat => (2016 + r.1, r.2)) hr')
  obtain ⟨e1, e2⟩ := ofs_bOf base x hb
  obtain h6 := hr r hr'
  by_cases hlo : 2016 ≤ ofs base x
  · rw [e1 hlo]; simp only at hx'; omega_using [hx', hlo]
  · have := e2 (by omega_using [hlo]); right; omega_using [this, h6]


theorem _root_.VG.Proof.Weierstrass.RISCV64.WsReg.of_upd {s s' : State} {base : Addr} (h : WsReg s base) {r : Reg} {v : BitVec 64}
    (u : Upd s s' r v) (hr : r ≠ .s0) : WsReg s' base :=
  ⟨(u.other _ (Ne.symm hr)).trans h.s0, u.wr ▸ h.wr, h.nowrap, h.al⟩

/-! ## The setup -/

/-- The registers the setup changes. -/
abbrev setupRegs : List Reg := [.ra, .t0, .t1, .t3, .t4, .a7, .s8, .s9, .s10, .s11]

/-- The setup's code, for 6 words and `ra` at 2224, as its pieces. -/
theorem dvSetup_eq (m : Nat) : dvSetup 6 m 2224 =
    ldAt .ra wb 2224 ++ (sdAt .s7 wb 3168 ++ (sdAt .s8 wb 3176 ++ (sdAt .s9 wb 3184 ++ (sdAt .s10 wb 3192 ++
      (sdAt .s11 wb 3200 ++ (setConst 6 2784 m ++ (setConst 6 2912 (dvC 6 m) ++ (setConst 6 3040 0 ++
        (zeroMask 6 2272 ++ (sel 6 2912 2912 3040 ++
          ([.addi .s11 wb 2016, .li .s9 6, .li .s10 64, .li .s8 12] : List Instr))))))))))) := by
  simp only [dvSetup, List.append_assoc]; rfl

/-- What the setup leaves. -/
structure SetupOut (base : Addr) (m : Nat) (s s' : State) : Prop where
  rest : Rest setupRegs s s'
  ra : s'.gpr .ra = word s.mem base 2224
  s11 : s'.gpr .s11 = bOf base
  s9 : s'.gpr .s9 = 6
  s10 : s'.gpr .s10 = 64
  s8 : s'.gpr .s8 = 12
  unch : Unch base [(3168, 40), (2784, 48), (2912, 48), (3040, 48)] s.mem s'.mem
  saved : ∀ i, i < 5 → word s'.mem base (3168 + 8 * i) = s.gpr (dvKept.getD i .s7)
  xv : wordsVal s'.mem base 2272 6 = wordsVal s.mem base 2272 6
  mv : wordsVal s'.mem base 2784 6 = m % 2 ^ (64 * 6)
  cv : wordsVal s'.mem base 2912 6 = if wordsVal s.mem base 2272 6 = 0 then 0 else dvC 6 m % 2 ^ (64 * 6)

theorem setup_ok {s : State} {base : Addr} (hw : WsReg s base) {m : Nat} :
    WP isa (.block (dvSetup 6 m 2224)) s (SetupOut base m s) := by
  have hn := hw.nowrap
  rw [dvSetup_eq]
  -- `ra` back.
  refine ldAt_ws hw (by decide) (by decide) fun s₀ u₀ => ?_
  obtain hw₀ := hw.of_upd u₀ (by decide)
  -- The registers kept.
  refine sdAt_ws hw₀ (by decide) (by decide) (by decide) fun s₁ m₁ => ?_
  obtain hw₁ := hw₀.of_kp (Kp.of_mupd m₁)
  refine sdAt_ws hw₁ (by decide) (by decide) (by decide) fun s₂ m₂ => ?_
  obtain hw₂ := hw₁.of_kp (Kp.of_mupd m₂)
  refine sdAt_ws hw₂ (by decide) (by decide) (by decide) fun s₃ m₃ => ?_
  obtain hw₃ := hw₂.of_kp (Kp.of_mupd m₃)
  refine sdAt_ws hw₃ (by decide) (by decide) (by decide) fun s₄ m₄ => ?_
  obtain hw₄ := hw₃.of_kp (Kp.of_mupd m₄)
  refine sdAt_ws hw₄ (by decide) (by decide) (by decide) fun s₅ m₅ => ?_
  obtain hw₅ := hw₄.of_kp (Kp.of_mupd m₅)
  obtain O₅ : Outside base 3168 40 s.mem s₅.mem := by
    rw [m₅.mem, m₄.mem, m₃.mem, m₂.mem, m₁.mem, u₀.mem]
    exact ((((writeW_outside _ _ _ (by omega_using [])).mono (by decide) (by decide)).trans
      ((writeW_outside _ _ _ (by omega_using [])).mono (by decide) (by decide))).trans
      ((writeW_outside _ _ _ (by omega_using [])).mono (by decide) (by decide))).trans
      ((writeW_outside _ _ _ (by omega_using [])).mono (by decide) (by decide)) |>.trans
      ((writeW_outside _ _ _ (by omega_using [])).mono (by decide) (by decide))
  obtain g₀ : ∀ r, r ≠ .ra → s₀.gpr r = s.gpr r := fun r hr => u₀.other r hr
  obtain sv₅ : ∀ i, i < 5 → word s₅.mem base (3168 + 8 * i) = s.gpr (dvKept.getD i .s7) := by
    intro i hi
    have w5 := word_writeW_self s₄.mem base 3200 (s₄.gpr .s11)
    have w4 := word_writeW_self s₃.mem base 3192 (s₃.gpr .s10)
    have w3 := word_writeW_self s₂.mem base 3184 (s₂.gpr .s9)
    have w2 := word_writeW_self s₁.mem base 3176 (s₁.gpr .s8)
    have w1 := word_writeW_self s₀.mem base 3168 (s₀.gpr .s7)
    have o5 := writeW_outside s₄.mem base (d := 3200) (s₄.gpr .s11) (by omega_using [])
    have o4 := writeW_outside s₃.mem base (d := 3192) (s₃.gpr .s10) (by omega_using [])
    have o3 := writeW_outside s₂.mem base (d := 3184) (s₂.gpr .s9) (by omega_using [])
    have o2 := writeW_outside s₁.mem base (d := 3176) (s₁.gpr .s8) (by omega_using [])
    rw [← m₅.mem] at w5 o5; rw [← m₄.mem] at w4 o4; rw [← m₃.mem] at w3 o3; rw [← m₂.mem] at w2 o2
    rw [← m₁.mem] at w1
    rw [m₄.gpr, m₃.gpr, m₂.gpr, m₁.gpr, g₀ _ (by decide)] at w5
    rw [m₃.gpr, m₂.gpr, m₁.gpr, g₀ _ (by decide)] at w4
    rw [m₂.gpr, m₁.gpr, g₀ _ (by decide)] at w3
    rw [m₁.gpr, g₀ _ (by decide)] at w2
    rw [g₀ _ (by decide)] at w1
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [o5.word (by decide) (by omega_using []), o4.word (by decide) (by omega_using []),
        o3.word (by decide) (by omega_using []), o2.word (by decide) (by omega_using []), w1]; rfl
    · rw [o5.word (by decide) (by omega_using []), o4.word (by decide) (by omega_using []),
        o3.word (by decide) (by omega_using []), w2]; rfl
    · rw [o5.word (by decide) (by omega_using []), o4.word (by decide) (by omega_using []), w3]; rfl
    · rw [o5.word (by decide) (by omega_using []), w4]; rfl
    · exact w5
  -- `m`, `C` and `0`.
  refine WP.block_append (WP.mono (setConst_ok 6 hw₅ (o := 2784) (x := m) (by decide) (by decide))
    fun s₇ ⟨r₇, O₇, e₇⟩ => ?_)
  obtain hw₇ := hw₅.of_rest r₇
  refine WP.block_append (WP.mono (setConst_ok 6 hw₇ (o := 2912) (x := dvC 6 m) (by decide) (by decide))
    fun s₈ ⟨r₈, O₈, e₈⟩ => ?_)
  obtain hw₈ := hw₇.of_rest r₈
  refine WP.block_append (WP.mono (setConst_ok 6 hw₈ (o := 3040) (x := 0) (by decide) (by decide))
    fun s₉ ⟨r₉, O₉, e₉⟩ => ?_)
  obtain hw₉ := hw₈.of_rest r₉
  -- The mask of `x = 0`, and `C` or `0`.
  refine WP.block_append (WP.mono (zeroMask_ok (n := 6) hw₉ (a := 2272) (by decide) (by decide))
    fun s₁₀ ⟨r₁₀, m₁₀, a₁₀⟩ => ?_)
  obtain hw₁₀ := hw₉.of_rest r₁₀
  obtain xv : wordsVal s₉.mem base 2272 6 = wordsVal s.mem base 2272 6 := by
    rw [O₉.wordsVal (by decide) (by decide), O₈.wordsVal (by decide) (by decide),
      O₇.wordsVal (by decide) (by decide), O₅.wordsVal (by decide) (by decide)]
  refine WP.block_append (WP.mono (sel_ok (decide (wordsVal s.mem base 2272 6 = 0)) 6 hw₁₀ (o := 2912) (a := 2912)
    (b := 3040) (by rw [a₁₀, xv]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₁₁ ⟨e₁₁, r₁₁, O₁₁⟩ => ?_)
  -- The key operations' registers.
  refine wp_addi (by decide) fun s₁₂ u₁₂ => wp_li (imm := 6) (by decide) fun s₁₃ u₁₃ =>
    wp_li (imm := 64) (by decide) fun s₁₄ u₁₄ => wp_li (imm := 12) (by decide) fun s₁₅ u₁₅ => WP.block_nil ?_
  obtain M : s₁₅.mem = s₁₁.mem := by rw [u₁₅.mem, u₁₄.mem, u₁₃.mem, u₁₂.mem]
  obtain R : Rest setupRegs s s₁₅ := by
    refine ((u₀.rest (by decide)).trans ((((Mupd.rest m₁ _).trans (Mupd.rest m₂ _)).trans
      ((Mupd.rest m₃ _).trans (Mupd.rest m₄ _))).trans (Mupd.rest m₅ _))).trans ?_
    refine ((((r₇.mono (by decide)).trans (r₈.mono (by decide))).trans
      (r₉.mono (by decide))).trans ((r₁₀.mono (by decide)).trans (r₁₁.mono (by decide)))).trans ?_
    exact ((u₁₂.rest (by decide)).trans (u₁₃.rest (by decide))).trans ((u₁₄.rest (by decide)).trans (u₁₅.rest (by decide)))
  obtain hw₁₁ := hw₁₀.of_rest r₁₁
  obtain U₅ : Unch base [(2784, 48), (2912, 48), (3040, 48)] s₅.mem s₁₅.mem := by
    have U₅ := ((O₇.unch.trans O₈.unch).trans O₉.unch).trans
      ((show Unch base [] s₉.mem s₁₀.mem from fun x _ => by rw [m₁₀]).trans O₁₁.unch)
    rw [← M] at U₅
    exact U₅.mono (by decide)
  obtain U : Unch base [(3168, 40), (2784, 48), (2912, 48), (3040, 48)] s.mem s₁₅.mem := by
    exact (O₅.unch.trans U₅).mono (by decide)
  refine ⟨R, ?_, ?_, ?_, ?_, u₁₅.gpr, U, ?_, ?_, ?_, ?_⟩
  · rw [u₁₅.other _ (by decide), u₁₄.other _ (by decide), u₁₃.other _ (by decide), u₁₂.other _ (by decide),
      r₁₁.gpr _ (by decide), r₁₀.gpr _ (by decide), r₉.gpr _ (by decide), r₈.gpr _ (by decide), r₇.gpr _ (by decide),
      m₅.gpr, m₄.gpr, m₃.gpr, m₂.gpr, m₁.gpr, u₀.gpr]
  · rw [u₁₅.other _ (by decide), u₁₄.other _ (by decide), u₁₃.other _ (by decide), u₁₂.gpr, hw₁₁.s0]; rfl
  · rw [u₁₅.other _ (by decide), u₁₄.other _ (by decide), u₁₃.gpr]; rfl
  · rw [u₁₅.other _ (by decide), u₁₄.gpr]; rfl
  · intro i hi
    rw [← sv₅ i hi]
    exact U₅.word (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega_using [hi])
      (by omega_using [hi])
  · rw [U₅.wordsVal (by decide) (by decide), O₅.wordsVal (by decide) (by decide)]
  · have U₇ : Unch base [(2912, 48), (3040, 48)] s₇.mem s₁₅.mem := by
      have U := (O₈.unch.trans O₉.unch).trans
        ((show Unch base [] s₉.mem s₁₀.mem from fun x _ => by rw [m₁₀]).trans O₁₁.unch)
      rw [← M] at U
      exact U.mono (by decide)
    rw [U₇.wordsVal (by decide) (by decide), e₇]
  · rw [M, e₁₁, m₁₀, e₉, O₉.wordsVal (by decide) (by decide), e₈]
    by_cases h0 : wordsVal s.mem base 2272 6 = 0
    · simp only [h0, decide_true, ite_true, Nat.zero_mod]
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]

/-! ## The divsteps -/

/-- A postcondition with the stack pointer kept, which every execution does. -/
theorem WP.with_sp {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ s'.sp = s.sp := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.sp he⟩

theorem bOf_toNat {base : Addr} (hb : base.toNat + 8192 ≤ 2 ^ 64) : (bOf base).toNat = base.toNat + 2016 := by
  simp only [bOf, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hb]

/-- The key operations' context, from the setup's. -/
theorem ctx_of {s s' : State} {base : Addr} {m : Nat} (hw : WsReg s base) (h : SetupOut base m s s') :
    Ctx s' (bOf base) 1216 6 15 12 := by
  have hn := hw.nowrap
  have hal := hw.al
  refine ⟨⟨⟨⟨base, 2016, 8192, ?_, rfl, by decide, by decide⟩, ?_, ?_⟩, by decide, by decide, by decide, h.s9, h.s10,
    h.s11⟩, h.s8, by decide, by decide, by decide, by decide⟩
  · rw [h.rest.wr]; exact hw.wr
  · rw [bOf_toNat hn]; omega_using [hn]
  · rw [bOf_toNat hn]; omega_using [hal]

theorem lt384 {x : Nat} (h : x < 2 ^ (64 * 6)) : x < 2 ^ (32 * 12) := by
  have e : 64 * 6 = 32 * 12 := rfl
  exact e ▸ h

theorem lt64 {x : Nat} (h : x < 2 ^ 384) : x < 2 ^ (64 * 6) := by
  have e : 384 = 64 * 6 := rfl
  exact e ▸ h

theorem lt384'' {x : Nat} (h : x < 2 ^ (64 * 6)) : x < 2 ^ 384 := by
  have e : 64 * 6 = 384 := rfl
  exact e ▸ h

theorem lt384' {x : Nat} (h : x < 2 ^ 384) : x < 2 ^ (32 * 12) := by
  have e : 384 = 32 * 12 := rfl
  exact e ▸ h

/-- The divsteps from the setup: `DivstepsOut`, with the stack pointer. -/
theorem steps_ok [InvLaw] {s s' : State} {base : Addr} {m : Nat} (hw : WsReg s base) (h : SetupOut base m s s')
    (hm : m < 2 ^ 384) (hodd : m % 2 = 1) :
    WP isa (Impl.Rsa.RISCV64.InvBatch.callDivsteps 208) s' fun t =>
      DivstepsOut (bOf base) 1216 6 15 12 (wordsVal s.mem base 2272 6) m s' t [208] ∧ t.sp = s'.sp := by
  have hx := lt384 (wordsVal_lt s.mem base 2272 6)
  have hm' := lt384' hm
  have hc := ctx_of hw h
  refine WP.with_sp (InvLaw.callDivsteps_ok (d := 208) (x := wordsVal s.mem base 2272 6) (m := m) hc (by decide)
    (by decide) (by decide) ?_ hx ?_ hm' hodd)
  · show wordsVal s'.mem (bOf base) 256 6 = _
    rw [wordsVal_bOf]; exact h.xv
  · show wordsVal s'.mem (bOf base) 768 6 = _
    rw [wordsVal_bOf]; exact h.mv.trans (Nat.mod_eq_of_lt (lt64 hm))


/-! ## The end -/

/-- A number of 7 words below `2^(64 · 6)` is its low 6 words'. -/
theorem wordsVal_seven {m : Mem} {b : Addr} {d : Nat} (h : wordsVal m b d 7 < 2 ^ (64 * 6)) :
    wordsVal m b d 7 = wordsVal m b d 6 := by
  have e := wordsVal_succ_top m b d 6
  generalize 2 ^ (64 * 6) = P at e h
  generalize (word m b (d + 8 * 6)).toNat = w at e
  by_cases h0 : w = 0
  · rw [e, h0, Nat.mul_zero, Nat.add_zero]
  · exfalso
    have h1 := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero h0)
    have h2 : P ≤ wordsVal m b d 7 := by rw [e]; exact Nat.le_add_left_of_le h1
    exact absurd h (Nat.not_lt.mpr h2)

/-- The end's code, for 6 words and `ra` at 2224, as its pieces. -/
theorem dvEnd_eq : dvEnd 6 2224 ++ sdAt .ra wb 2224 =
    .addi wb .s11 (-((2016 : Nat) : Int)) :: (ldAt .s7 wb 3168 ++ (ldAt .s8 wb 3176 ++ (ldAt .s9 wb 3184 ++
      (ldAt .s10 wb 3192 ++ (ldAt .s11 wb 3200 ++ sdAt .ra wb 2224))))) := rfl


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

/-- What the inversion writes: `ra`'s word, the result, and from the chain's
table to the end of the field functions' own space. -/
abbrev divW (acc : Nat) : List (Nat × Nat) := [(2224, 8), (acc, 48), (2272, 1440), (3712, 384)]

/-- The inversion's code from `x mod m` in array 0 (byte 2272), for 6 words with `ra` at 2224:
`[acc]`, in Montgomery's form, is the power `m - 2` of `x mod m`, below `m`. -/
theorem divInvTail_ok [InvLaw] {P : ChainCfg} {F : Field} (hF : FieldOk F) (hk : F.S.k = 6)
    {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * 6)) (hodd : m % 2 = 1)
    (hU : UnitMod m (2 ^ (64 * 6))) (hI : InvToM m) (hg : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1)
    (hacc : P.acc + 48 ≤ 2224) {s : State} {base : Addr} (hw : WsReg s base) (hx : wordsVal s.mem base 2272 6 < m) :
    WP isa (.seq (.block (dvSetup 6 m 2224)) <|
      .seq (Impl.Rsa.RISCV64.InvBatch.callDivsteps 208) <|
      .seq (.block (dvEnd 6 2224 ++ sdAt .ra wb 2224)) <|
      .seq (mulCall F P.acc (dvArr 6 2224 6) (dvArr 6 2224 10)) (.block (ldAt .ra wb 2224))) s fun s' =>
      Kc s s' ∧ s'.gpr .ra = word s.mem base 2224 ∧
      Unch base (divW P.acc) s.mem s'.mem ∧ wordsVal s'.mem base P.acc 6 < m ∧
      toM m (2 ^ (64 * 6)) (wordsVal s'.mem base P.acc 6) =
        toM m (2 ^ (64 * 6)) (wordsVal s.mem base 2272 6) ^ (m - 2) := by
  have hnw := hw.nowrap
  -- The setup.
  refine WP.seq (WP.mono (setup_ok (m := m) hw) fun s₁ h₁ => ?_)
  -- The divsteps.
  refine WP.seq (WP.mono (steps_ok hw h₁ (lt384'' hmR) hodd) fun t ⟨D, tsp⟩ => ?_)
  -- What the divsteps write, from the working space's base.
  obtain Uf := unch_of_outs hnw D.frame (by decide)
  simp only [VG.Proof.Rsa.RISCV64.Keys.ranges, invArrs, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, VG.Proof.Rsa.RISCV64.Keys.arr, VG.Proof.Rsa.RISCV64.Keys.S, VG.Impl.Rsa.RISCV64.Keys.hdr]
    at Uf
  obtain t11 : t.gpr .s11 = bOf base := D.ctx.ws.s11
  -- `s0` and the registers back, and `ra` stored.
  rw [dvEnd_eq]
  refine WP.seq ?_
  refine wp_subi (imm := 2016) (by decide) fun t₀ u₀ => ?_
  obtain hw₀ : WsReg t₀ base := ⟨by rw [u₀.gpr, t11]; simp only [bOf, BitVec.add_sub_cancel], by
    rw [u₀.wr, D.keep.2.2, h₁.rest.wr]; exact hw.wr, hnw, hw.al⟩
  refine ldAt_ws hw₀ (by decide) (by decide) fun t₁ u₁ => ?_
  obtain hw₁ := hw₀.of_upd u₁ (by decide)
  refine ldAt_ws hw₁ (by decide) (by decide) fun t₂ u₂ => ?_
  obtain hw₂ := hw₁.of_upd u₂ (by decide)
  refine ldAt_ws hw₂ (by decide) (by decide) fun t₃ u₃ => ?_
  obtain hw₃ := hw₂.of_upd u₃ (by decide)
  refine ldAt_ws hw₃ (by decide) (by decide) fun t₄ u₄ => ?_
  obtain hw₄ := hw₃.of_upd u₄ (by decide)
  refine ldAt_ws hw₄ (by decide) (by decide) fun t₅ u₅ => ?_
  obtain hw₅ := hw₄.of_upd u₅ (by decide)
  rw [← List.append_nil (sdAt .ra wb 2224)]
  refine sdAt_ws hw₅ (by decide) (by decide) (by decide) fun t₆ m₆ => WP.block_nil ?_
  obtain hw₆ := hw₅.of_kp (Kp.of_mupd m₆)
  obtain M₅ : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₀.mem]
  obtain O₆ : Outside base 2224 8 t.mem t₆.mem := by
    rw [m₆.mem, M₅]; exact writeW_outside _ _ _ (by omega_using [hnw])
  -- `a`, `C` (or `0`) and the registers kept, read back.
  obtain A₇ : wordsVal t.mem base 2656 7 < m := by
    have h : wordsVal t.mem (bOf base) 640 7 < m := D.scaled_lt
    rw [wordsVal_bOf] at h
    exact h
  obtain A₆ : wordsVal t.mem base 2656 7 = wordsVal t.mem base 2656 6 := wordsVal_seven (Nat.lt_trans A₇ hmR)
  obtain av : wordsVal t₆.mem base 2656 6 = wordsVal t.mem base 2656 6 :=
    O₆.wordsVal (by omega_using []) (by omega_using [])
  obtain cv : wordsVal t₆.mem base 2912 6 =
      if wordsVal s.mem base 2272 6 = 0 then 0 else dvC 6 m % 2 ^ (64 * 6) := by
    rw [O₆.wordsVal (by omega_using []) (by omega_using []), Uf.wordsVal (by decide) (by decide), h₁.cv]
  obtain dvC_lt : dvC 6 m < m := dvC_lt_of (by omega_using [hm2])
  obtain cv_lt : wordsVal t₆.mem base 2912 6 < m := by
    rw [cv]; split
    · omega_using [hm2]
    · rw [Nat.mod_eq_of_lt (Nat.lt_trans dvC_lt hmR)]; exact dvC_lt
  -- `acc = a C / R`.
  have k8 : ∀ x, x + 48 ≤ 3712 → x + 8 * F.S.k ≤ own F.S.k := fun x hx => by
    rw [hk, show own 6 = 3712 from rfl]; omega_using [hx]
  refine WP.seq (WP.mono (mulCall_ok hF hw₆ (o := P.acc) (a := 2656) (b := 2912) (k8 _ (by omega_using [hacc]))
    (k8 _ (by decide)) (k8 _ (by decide)) (by omega_using [hacc]) (by decide) (by decide) (by rw [hk, hm]; exact cv_lt))
    fun t₇ ⟨C₇, lt₇, e₇⟩ => ?_)
  rw [hk, hm] at lt₇ e₇
  obtain hw₇ := hw₆.of_kp C₇.kp
  have U₇ : Unch base [(P.acc, 48), (3712, 384)] t₆.mem t₇.mem := by
    have u : Unch base [(P.acc, 8 * F.S.k), (own F.S.k, 64 * F.S.k)] t₆.mem t₇.mem := C₇.mem
    rw [hk, show own 6 = 3712 from rfl] at u; exact u
  -- `ra` back.
  rw [← List.append_nil (ldAt .ra wb 2224)]
  refine ldAt_ws hw₇ (by decide) (by decide) fun t₈ u₈ => WP.block_nil ?_
  -- The registers.
  obtain g₅ : ∀ r, r ∉ [Reg.s11, .s10, .s9, .s8, .s7, .s0] → t₅.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₅.other _ hr.1, u₄.other _ hr.2.1, u₃.other _ hr.2.2.1, u₂.other _ hr.2.2.2.1, u₁.other _ hr.2.2.2.2.1,
      u₀.other _ hr.2.2.2.2.2]
  obtain ws : ∀ d, 3168 ≤ d → d + 8 ≤ 3208 → word t.mem base d = word s₁.mem base d := fun d h1 h2 =>
    Uf.word (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega_using [h1, h2])
      (by omega_using [h2])
  obtain mt₀ : t₀.mem = t.mem := u₀.mem
  obtain e7 : t₅.gpr .s7 = s.gpr .s7 := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, mt₀,
      ws _ (by decide) (by decide)]
    exact h₁.saved 0 (by decide)
  obtain e8 : t₅.gpr .s8 = s.gpr .s8 := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.mem, mt₀,
      ws _ (by decide) (by decide)]
    exact h₁.saved 1 (by decide)
  obtain e9 : t₅.gpr .s9 = s.gpr .s9 := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.mem, u₁.mem, mt₀, ws _ (by decide) (by decide)]
    exact h₁.saved 2 (by decide)
  obtain e10 : t₅.gpr .s10 = s.gpr .s10 := by
    rw [u₅.other _ (by decide), u₄.gpr, u₃.mem, u₂.mem, u₁.mem, mt₀, ws _ (by decide) (by decide)]
    exact h₁.saved 3 (by decide)
  obtain e11 : t₅.gpr .s11 = s.gpr .s11 := by
    rw [u₅.gpr, u₄.mem, u₃.mem, u₂.mem, u₁.mem, mt₀, ws _ (by decide) (by decide)]
    exact h₁.saved 4 (by decide)
  obtain eo : ∀ r, r ∉ [Reg.s11, .s10, .s9, .s8, .s7, .s0] → r ∉ invRegs → r ∉ setupRegs →
      t₅.gpr r = s.gpr r := fun r h1 h2 h3 => by
    rw [g₅ r h1, D.keep.gpr h2, h₁.rest.gpr r h3]
  obtain e86 : ∀ r, r ∈ preserved → t₈.gpr r = t₅.gpr r := fun r hr => by
    rw [u₈.other _ (fun e => by subst e; exact absurd hr (by decide)), C₇.kp.gpr r hr, m₆.gpr]
  obtain sep : ∀ w ∈ [(P.acc, 48), (3712, 384)], 2224 + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 2224 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr hacc, .inl (by decide)⟩
  obtain ra₈ : t₈.gpr .ra = word s.mem base 2224 := by
    rw [u₈.gpr, U₇.word sep (by omega_using []), m₆.mem, word_writeW_self, g₅ _ (by decide), D.keep.gpr (by decide),
      h₁.ra]
  refine ⟨⟨fun r hr hr1 => ?_, ?_, ?_, ?_⟩, ra₈, ?_, ?_, ?_⟩
  · rw [e86 r hr]
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw₅.s0, hw.s0]
    · exact absurd rfl hr1
    all_goals first | exact e7 | exact e8 | exact e9 | exact e10 | exact e11 |
      exact eo _ (by decide) (by decide) (by decide)
  · rw [u₈.rd, C₇.kp.rd, m₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, u₀.rd, D.keep.2.1, h₁.rest.rd]
  · rw [u₈.wr, C₇.kp.wr, m₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, u₀.wr, D.keep.2.2, h₁.rest.wr]
  · rw [u₈.sp, C₇.kp.sp, m₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, u₀.sp, tsp, h₁.rest.sp]
  · -- The memory.
    have U := (h₁.unch.trans Uf).trans (O₆.unch.trans U₇)
    rw [← u₈.mem] at U
    refine U.cover fun w hw' => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with (h | h) | (h | h | h)
    · rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨(2272, 1440), by simp, by decide, by decide⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨(2272, 1440), by simp, by decide, by decide⟩ | exact ⟨(2224, 8), by simp, by decide, by decide⟩
    · subst h; exact ⟨(2224, 8), by simp, by decide, by decide⟩
    · subst h; exact ⟨(P.acc, 48), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · subst h; exact ⟨(3712, 384), by simp, by decide, by decide⟩
  · rw [u₈.mem]; exact lt₇
  · obtain hcong := D.congruence
    rw [show VG.Proof.Rsa.RISCV64.Keys.arr 6 VG.Impl.Rsa.RISCV64.InvBatch.aA = 640 from rfl,
      show VG.Proof.Rsa.RISCV64.InvBatch.nu 12 + 1 = 7 from rfl, wordsVal_bOf,
      show (2016 + 640 : Nat) = 2656 from rfl, A₆] at hcong
    refine toM_end (A := wordsVal t.mem base 2656 6) (Cv := wordsVal t₆.mem base 2912 6)
      (K := 2 ^ (5 * (3 * 6 + 2))) hI hm2 hU hx (fun h => hg _ h hx) ?_ ?_ ?_
    · rw [Int.natCast_pow]; exact hcong
    · rw [cv]; split
      · rfl
      · rw [Nat.mod_eq_of_lt (Nat.lt_trans dvC_lt hmR), dvC]
    · rw [u₈.mem, e₇, av]


/-- The inversion's code, for 6 words with `ra` at 2224: `[acc]`, in Montgomery's form, is the power
`m - 2` of `[base]`, below `m`. -/
theorem divInvFn_ok [InvLaw] {P : ChainCfg} {F : Field} (hF : FieldOk F) (hk : F.S.k = 6) (hn : P.M.n = 6)
    {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * 6)) (hodd : m % 2 = 1)
    (hU : UnitMod m (2 ^ (64 * 6))) (hI : InvToM m) (hg : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1)
    (hacc : P.acc + 48 ≤ 2224) (hxb : P.base + 48 ≤ 2224) {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (divInvFn P F m 2224) s fun s' => Kc s s' ∧ s'.gpr .ra = s.gpr .ra ∧
      Unch base (divW P.acc) s.mem s'.mem ∧ wordsVal s'.mem base P.acc 6 < m ∧
      toM m (2 ^ (64 * 6)) (wordsVal s'.mem base P.acc 6) =
        toM m (2 ^ (64 * 6)) (wordsVal s.mem base P.base 6) ^ (m - 2) := by
  have hnw := hw.nowrap
  rw [divInvFn, hn, show dvArr 6 2224 13 = 3104 from rfl, show dvArr 6 2224 0 = 2272 from rfl]
  -- `ra` kept, and `R mod m` in array 13.
  refine WP.seq (sdAt_ws hw (by decide) (by decide) (by decide) fun s₀ m₀ => ?_)
  obtain hw₀ := hw.of_kp (Kp.of_mupd m₀)
  obtain O₀ : Outside base 2224 8 s.mem s₀.mem := by rw [m₀.mem]; exact writeW_outside _ _ _ (by omega_using [])
  refine WP.mono (setConst_ok 6 hw₀ (o := 3104) (x := dvR 6 m) (by decide) (by decide))
    fun s₀' ⟨r₀, O₀', e₀⟩ => ?_
  obtain hw₀' := hw₀.of_rest r₀
  -- `x mod m`.
  have k8 : ∀ x, x + 48 ≤ 3712 → x + 8 * F.S.k ≤ own F.S.k := fun x hx => by
    rw [hk, show own 6 = 3712 from rfl]; omega_using [hx]
  obtain mlt : dvR 6 m < m := dvR_lt_of (by omega_using [hm2])
  obtain one₀ : wordsVal s₀'.mem base 3104 6 = dvR 6 m := by
    rw [e₀]; exact Nat.mod_eq_of_lt (Nat.lt_trans mlt hmR)
  obtain one_lt : wordsVal s₀'.mem base 3104 6 < m := by rw [one₀]; exact mlt
  refine WP.seq (WP.mono (mulCall_ok hF hw₀' (o := 2272) (a := P.base) (b := 3104) (k8 _ (by decide))
    (k8 _ (by omega_using [hxb])) (k8 _ (by decide)) (by decide) (by omega_using [hxb])
    (by decide) (by rw [hk, hm]; exact one_lt))
    fun s₁ ⟨C₁, lt₁, e₁⟩ => ?_)
  rw [hk, hm] at lt₁ e₁
  obtain hw₁ := hw₀'.of_kp C₁.kp
  have U₁ : Unch base [(2272, 48), (3712, 384)] s₀'.mem s₁.mem := by
    have u : Unch base [(2272, 8 * F.S.k), (own F.S.k, 64 * F.S.k)] s₀'.mem s₁.mem := C₁.mem
    rw [hk, show own 6 = 3712 from rfl] at u; exact u
  -- The rest.
  refine WP.mono (divInvTail_ok hF hk hm hm2 hmR hodd hU hI hg hacc hw₁ lt₁) fun s' ⟨K', ra', U', lt', v'⟩ =>
    ⟨(Kp.of_mupd m₀).kc.trans ((Kc.of_rest r₀).trans (C₁.kp.kc.trans K')), ?_, ?_, lt', ?_⟩
  · rw [ra', U₁.word (by decide) (by omega_using []), O₀'.word (by decide) (by omega_using []), m₀.mem,
      word_writeW_self]
  · refine (((O₀.unch.trans O₀'.unch).trans U₁).trans U').cover fun w hw' => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with ((h | h) | h | h) | (h | h | h | h)
    · subst h; exact ⟨(2224, 8), by simp, by decide, by decide⟩
    · subst h; exact ⟨(2272, 1440), by simp, by decide, by decide⟩
    · subst h; exact ⟨(2272, 1440), by simp, by decide, by decide⟩
    · subst h; exact ⟨(3712, 384), by simp, by decide, by decide⟩
    · subst h; exact ⟨(2224, 8), by simp, by decide, by decide⟩
    · subst h; exact ⟨(P.acc, 48), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · subst h; exact ⟨(2272, 1440), by simp, by decide, by decide⟩
    · subst h; exact ⟨(3712, 384), by simp, by decide, by decide⟩
  · rw [v', toM_mul hU (A := wordsVal s₀'.mem base P.base 6) (B := wordsVal s₀'.mem base 3104 6)
      e₁, one₀, dvR, toM_one hU, Fin.mul_one, O₀'.wordsVal (by omega_using [hxb]) (by omega_using [hxb]),
      O₀.wordsVal (by omega_using [hxb]) (by omega_using [hxb])]


/-- What the inversion modulo `m` needs beyond the code: the divsteps' law (`InvLaw`, of RSA's key
operations), and `m` prime, as `InvToM` reads it and its gcd with what is below it. The curves'
proofs take it as they take the group law (`Law`), from a module of their own that their
registrations import (`Proof/P384/RISCV64/Law.lean`), which proves it with the algebra that the
proofs of the code need not import. -/
structure DivOk (m : Nat) [NeZero m] : Prop where
  law : InvLaw
  toM : InvToM m
  gcd : ∀ X, X ≠ 0 → X < m → Nat.gcd m X = 1

/-- `divInvFn` called as a function of its own (`divInvCall`): what `chainCall_ok` says of the chain, but
for the working space it writes (`divW`). -/
theorem divInvCall_ok {P : ChainCfg} {F : Field} (hF : FieldOk F) (hk : F.S.k = 6) (hn : P.M.n = 6)
    {m : Nat} [NeZero m] (hm : F.S.m = m) (hm2 : 2 < m) (hmR : m < 2 ^ (64 * 6)) (hodd : m % 2 = 1)
    (hU : UnitMod m (2 ^ (64 * 6))) (hD : DivOk m)
    (hacc : P.acc + 48 ≤ 2224) (hxb : P.base + 48 ≤ 2224) {name : String}
    {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (divInvCall name P F m 2224) s fun s' => Kc s s' ∧ Unch base (divW P.acc) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc 6 < m ∧
      toM m (2 ^ (64 * 6)) (wordsVal s'.mem base P.acc 6) =
        toM m (2 ^ (64 * 6)) (wordsVal s.mem base P.base 6) ^ (m - 2) := by
  haveI := hD.law
  obtain hu : WsReg s.callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hw.s0, by rw [State.callEntry_wr]; exact hw.wr, hw.nowrap,
      hw.al⟩
  refine callBody_wp ?_
  refine WP.mono (divInvFn_ok hF hk hn hm hm2 hmR hodd hU hD.toM hD.gcd hacc hxb hu)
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
