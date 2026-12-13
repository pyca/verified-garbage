module

public import VerifiedGarbage.Proof.P384.X86_64.PairProg
public import VerifiedGarbage.Proof.P384.X86_64.PairSel
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJ
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.HambPlanes
import VerifiedGarbage.Proof.Mont.X86_64.Ops

-- separate module: the comb's loop, apart from the products' proofs (`PairsFn`), which it only calls

/-!
# P-384's signed comb by products two at a time, on x86-64: the proof

`combP` (`Impl/P384/X86_64/PairComb.lean`) on P-384's working space: each step's entry from the
accumulators (`fold_ok`), negated for a clear top tooth (`negY_ok`), added by the mixed addition of
plain entries to a sum with `ZZ`, `ZZZ` scaled by `R` (`maddP_ok`, `invZ_madd`) while the next
selection runs, the doubling after a round (`dblP_ok`, `invZ_dbl`), all under the invariant `CInv`.
-/

@[expose] public section

namespace VG.Proof.P384.X86_64.Pairs

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.P384.X86_64.Pairs VG.Proof.Mont.X86_64 VG.Proof.Mont
open VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- The comb's configuration on P-384's working space: its slots, `p` at slot 0, the temporary area,
6 teeth, the planes of the bits. -/
structure PK (K : TCombCfg) (oneS : Nat) : Prop where
  A : K.A = ⟨736, 784, 832⟩
  E : K.E = ⟨1024, 1072, 1120⟩
  t0 : K.S.t0 = 1168
  t1 : K.S.t1 = 1216
  t2 : K.S.t2 = 1264
  t3 : K.S.t3 = 1312
  t4 : K.S.t4 = 1360
  t5 : K.S.t5 = 1408
  neg : K.neg = 1504
  zero : K.zero = 208
  one : oneS = 256
  n6 : K.M.n = 6
  mo : K.M.mo = 64
  tmp : K.M.tmp = 4048
  w : K.w = 6
  bits : K.bits = 2224

/-! ## The negation -/

theorem sub1 : ∀ r ∈ ([.rax, .rdx] : List Reg), r ∈ ([.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
  .r14, .r15] : List Reg) := by decide
theorem sub2 : ∀ r ∈ ([.rax, .rcx, .rdx] : List Reg), r ∈ ([.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
  .r14, .r15] : List Reg) := by decide
theorem sub3 : ∀ r ∈ clob 6, r ∈ ([.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg) := by
  decide

section
variable {K : TCombCfg} {oneS : Nat}

/-- `hnegY 1 0` for comb `x = rbx`: `E.y = p - E.y mod p` for a clear top tooth. -/
theorem negY_ok (hk : PK K oneS) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hsz : 4096 ≤ size) {m : Nat} (hM : ModOkW K.M size m s.mem base) (hz : wordsVal s.mem base 208 6 = 0)
    (hY : wordsVal s.mem base 1072 6 < m) {B x : Nat} (hx : s.gpr .rbx = BitVec.ofNat 64 x) (hx64 : x < 64)
    (hbits : ∀ q < 384, s.mem (off base (2224 + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hnegY 1 0)) s fun t =>
      wordsVal t.mem base 1072 6 = (if hTop B 6 1 x 0 then wordsVal s.mem base 1072 6
        else (0 + m - wordsVal s.mem base 1072 6) % m) ∧
      Fr [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] base
        (fun y => (1504 ≤ y ∧ y < 1552) ∨ (1072 ≤ y ∧ y < 1120) ∨ (4048 ≤ y ∧ y < 4096)) s t := by
  have hn := hs.nowrap
  obtain ⟨hA, hE, -, -, -, -, -, -, hng, hzr, -, hn6, hmo, htm, hw, hb⟩ := hk
  rw [TCombCfg.hnegY, List.append_assoc, WP.block_append_iff]
  have hm0 : 0 < m := by omega
  refine WP.mono (sub_ok hs hM (o := K.neg) (a := K.zero) (b := K.E.y) (by rw [hng, hn6]; omega)
    (by rw [hzr, hn6]; omega) (by rw [hE, hn6]; dsimp only; omega) (by rw [hng, hn6, htm]; omega)
    (by rw [hzr, hn6, htm]; omega) (by rw [hE, hn6, htm]; dsimp only; omega) (by rw [hng, hn6, hmo]; omega)
    (by rw [hzr, hn6, hz]; exact hm0) (by rw [hE, hn6]; exact hY)) fun s₁ ⟨k₁, e₁⟩ => ?_
  rw [hng, hn6, hzr, hz, hE] at e₁
  dsimp only at e₁
  have hs₁ : Scr s₁ base size := ⟨(k₁.gpr _ (rdi_not_clob _)).trans hs.rdi, k₁.wr ▸ hs.wr, hn⟩
  have hm₁ : ∀ y, ¬ ((1504 ≤ ofs base y ∧ ofs base y < 1552) ∨ (4048 ≤ ofs base y ∧ ofs base y < 4096)) →
      s₁.mem y = s.mem y := fun y hy => by
    have := k₁.mem y
    rw [hng, hn6, htm] at this
    exact this (by omega) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (hsignMask_ok K hs₁ (B := B) (st := 1) (i := 0) (c := x) (N := 384) (by omega) (by omega)
    (by decide) (by rw [hw]; omega) (by rw [hb]; omega) (by rw [k₁.gpr _ (by rw [hn6]; decide), hx])
    (fun q hq => by rw [hb, hm₁ _ (by rw [ofs_off0 base (by omega)]; omega)]; exact hbits q hq))
    fun s₂ ⟨c₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [hw] at c₂
  refine WP.mono (sel_ok (!hTop B 6 1 x 0) K.M.n hs₂ c₂ (o := K.E.y) (a := K.E.y) (b := K.neg)
    (by rw [hE, hn6]; dsimp only; omega) (by rw [hE, hn6]; dsimp only; omega) (by rw [hng, hn6]; omega)
    (.inl (Nat.le_refl _)) (by rw [hE, hng, hn6]; dsimp only; omega)) fun t ⟨e, k, O⟩ => ?_
  rw [hE, hng, hn6] at e
  rw [hE, hn6] at O
  dsimp only at e O
  refine ⟨?_, ⟨fun r hr => ?_, fun y hy => ?_, ?_, ?_⟩⟩
  · rw [e, k₂.2.1]
    have f₁ : Fr (clob K.M.n) base (fun y => (1504 ≤ y ∧ y < 1552) ∨ (4048 ≤ y ∧ y < 4096)) s s₁ :=
      ⟨k₁.gpr, hm₁, k₁.rd, k₁.wr⟩
    have hy₁ : wordsVal s₁.mem base 1072 6 = wordsVal s.mem base 1072 6 :=
      wordsVal_fr f₁ (fun y h1 h2 hw => by omega) (by omega)
    cases hTop B 6 1 x 0 <;> simp [e₁, hy₁]
  · rw [k.gpr r fun h => hr (sub1 r h), k₂.1 r fun h => hr (sub2 r h), k₁.gpr r fun h => hr (sub3 r (hn6 ▸ h))]
  · rw [O y (by omega), k₂.2.1, hm₁ y (by omega)]
  · rw [k.rd, k₂.2.2.1, k₁.rd]
  · rw [k.wr, k₂.2.2.2, k₁.wr]

end

/-! ## The entry -/

theorem ofNat_neg {p : Nat} [NeZero p] {y : Nat} (hy : y < p) : Fin.ofNat p ((0 + p - y) % p) = -Fin.ofNat p y := by
  have e : Fin.ofNat p ((0 + p - y) % p) + Fin.ofNat p y = 0 := by
    rw [ofNat_mod, ← ofNat_add', Nat.zero_add, Nat.sub_add_cancel (Nat.le_of_lt hy)]
    exact Fin.ext (by simp)
  grind

/-- The entry of comb `j = c + 16 r`: its point, negated for a clear top tooth, plain. -/
theorem entry_rep {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} (hC : Law C) (hR : HRows C P 16 6 4 tbl)
    (hlt : ∀ c < 16, ∀ m < 32, (combAt tbl c m).2 < C.p) {B j : Nat} (hj : j < 64) :
    Rep C (Fin.ofNat C.p (combAt tbl (j % 16) (hIdx (planes B 4 (6 * 16)) 6 1 j 0)).1)
      (Fin.ofNat C.p (if hTop (planes B 4 (6 * 16)) 6 1 j 0 then (combAt tbl (j % 16) (hIdx (planes B 4 (6 * 16)) 6 1 j 0)).2
        else (0 + C.p - (combAt tbl (j % 16) (hIdx (planes B 4 (6 * 16)) 6 1 j 0)).2) % C.p)) 1
      (zmul (hDig B 6 4 (j % 16) (j / 16)) P) := by
  have hjc : j = j % 16 + 16 * (j / 16) := by omega
  have eI : hIdx (planes B 4 (6 * 16)) 6 1 j 0 = hIdx B 6 4 (j % 16) (j / 16) := by
    conv => lhs; rw [hjc]
    exact hIdx_planes (by decide) (by omega) (by omega)
  have eT : hTop (planes B 4 (6 * 16)) 6 1 j 0 = hTop B 6 4 (j % 16) (j / 16) := by
    conv => lhs; rw [hjc]
    exact hTop_planes (by decide) (by omega) (by omega)
  rw [eI, eT, hDig_ptR hR (by decide) (by omega)]
  have hl := hlt (j % 16) (by omega) _ (hIdx_lt B 6 4 (j % 16) (j / 16))
  cases hTop B 6 4 (j % 16) (j / 16)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ofNat_neg hl]
    exact Rep.negY (rep_affine' hC _ _)
  · exact rep_affine' hC _ _

/-! ## The invariant -/

/-- The slots the comb writes. -/
def cWr : List Nat := [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504]

/-- What the comb writes: its slots, the temporaries, and the words kept at `RSIW` and `RBXW`. -/
def CW (y : Nat) : Prop := PW cWr y ∨ (RSIW ≤ y ∧ y < RSIW + 8) ∨ (RBXW ≤ y ∧ y < RBXW + 8)

theorem CW_lt {y : Nat} (h : CW y) : y < 4096 := by
  rcases h with (h | ⟨o, ho, h⟩) | h | h
  · exact tmp_lt h
  · simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · unfold RSIW at h; omega
  · unfold RBXW at h; omega

/-- The comb's slots, all fifteen. -/
def cSl (x : Nat) : Prop := x ∈ [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208]

/-- The comb's slots, as the formulas' (`sm`). -/
def smC : PSl := ⟨736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208⟩

/-- The doubling's (`sd`). -/
def sdC : PSl := ⟨736, 784, 832, 1408, 1024, 256, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 1072, 208⟩

theorem sm_eq {K : TCombCfg} {oneS : Nat} (hk : PK K oneS) : sm K oneS = smC := by
  simp only [sm, hk.A, hk.E, hk.t0, hk.t1, hk.t2, hk.t3, hk.t4, hk.t5, hk.neg, hk.zero, hk.one, smC]

theorem sd_eq {K : TCombCfg} {oneS : Nat} (hk : PK K oneS) : sd K oneS = sdC := by
  simp only [sd, sm, hk.A, hk.E, hk.t0, hk.t1, hk.t2, hk.t3, hk.t4, hk.t5, hk.neg, hk.zero, hk.one, sdC]

/-- What the comb needs of its start state `s₀`: the products' set-up (`PCtx`), `p`, zero, the planes
of the bits of `B`, the tables by columns at `T`, past the working space, and what their entries are. -/
structure CFix (K : TCombCfg) (tsym : String) (C : Curve) (P : Point C) (base : Addr) (size B : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (s₀ : State) : Prop where
  ctx : PCtx K.M size cSl
  hp : C.p = p384
  mod : ModOkW K.M size C.p s₀.mem base
  zero : wordsVal s₀.mem base 208 6 = 0
  bits : ∀ q < 384, s₀.mem (off base (2224 + q)) = if (planes B 4 (6 * 16)).testBit q then 1 else 0
  hT : s₀.syms tsym = T
  hTM : TblMem s₀ T (tcombWordsCols 6 tbl)
  out : ∀ i < (tcombWordsCols 6 tbl).length, ∀ b < 8,
    size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)
  hamb : HambOk C P 16 6 4 tbl
  unit : UnitMod C.p (2 ^ (64 * 6))
  law : Law C
  am3 : AM3 C
  ord : ZDvd C P
  tb : TCombCfg.tblBytes { K with tsym := tsym } = 3072
  sz : RSIW + 8 ≤ size

/-- `ρ = R⁻¹ mod p`, what the integer 1 stands for. -/
abbrev ρP (C : Curve) [NeZero C.p] : Fe C := rinv C.p (2 ^ (64 * 6))

/-- The entry index of comb `j` (from 1). -/
abbrev idxP (B j : Nat) : Nat := hIdx (planes B 4 (6 * 16)) 6 1 j 0 + 1

/-- The loop's invariant at `rbx = j`, sum `z`: the registers but `pClob`, `rsi` at `RSIW`, the memory
but `CW`, `A` and `ZZZ` below `p`, XYZZ coordinates of `[z]P` with `ZZ`, `ZZZ` scaled by `R` where `g`
holds, and the accumulators after the 16 units of the selection of comb `j - 1`. -/
structure CInv (K : TCombCfg) (C : Curve) [NeZero C.p] (P : Point C) (base : Addr) (size B : Nat) (T : Addr)
    (s₀ s : State) (g : Prop) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  rbx : s.gpr .rbx = BitVec.ofNat 64 j
  gpr : ∀ r, r ∉ pClob → s.gpr r = s₀.gpr r
  rsi : word s.mem base RSIW = s₀.gpr .rsi
  mem : ∀ x, ¬ CW (ofs base x) → s.mem x = s₀.mem x
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  syms : s.syms = s₀.syms
  lt : ∀ x ∈ [736, 784, 832, 1408], wordsVal s.mem base x 6 < C.p
  rep : g → InvZ C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832 * ρP C)
    (tmv C 6 base s 1408 * ρP C) (zmul z P)
  acc : ∀ q < 12, ∀ l < 2, qword (s.xmm (selX q)) l =
    accW s₀.mem (T + BitVec.ofNat 64 ((j - 1) % 16 * 3072)) (idxP B (j - 1)) (fun _ _ => 0) 16 q l

/-! ## Frames -/

section
variable {K : TCombCfg} {tsym : String} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

/-- Past the working space, the memory is `s₀`'s. -/
theorem CFix.far (hF : CFix K tsym C P base size B T tbl s₀) {s : State}
    (hm : ∀ x, ¬ CW (ofs base x) → s.mem x = s₀.mem x) : ∀ x, size ≤ ofs base x → s.mem x = s₀.mem x :=
  fun x hx => hm x fun h => by have := CW_lt h; have := hF.ctx.sz; omega

theorem CFix.tblAt (hF : CFix K tsym C P base size B T tbl s₀) {s : State}
    (hm : ∀ x, ¬ CW (ofs base x) → s.mem x = s₀.mem x) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    TblMem s T (tcombWordsCols 6 tbl) :=
  hF.hTM.unch (by rw [hrd, hwr]) fun i hi b hb => hF.far hm _ (hF.out i hi b hb)

theorem wv_congr {m m' : Mem} {base : Addr} {W : Nat → Prop} (h : ∀ x, ¬ W (ofs base x) → m x = m' x) :
    ∀ (k d : Nat), (∀ y, d ≤ y → y < d + 8 * k → ¬ W y) → d + 8 * k ≤ 2 ^ 64 →
      wordsVal m base d k = wordsVal m' base d k
  | 0, _, _, _ => rfl
  | k + 1, d, hd, hd' => by
    simp only [wordsVal]
    rw [wv_congr h k (d + 8) (fun y h1 h2 => hd y (by omega) (by omega)) (by omega)]
    congr 2
    exact Mem.readW_congr fun i hi => h _ (by rw [ofs_off base (by omega)]; exact hd _ (by omega) (by omega))

/-- A slot of `s₀` outside `CW`. -/
theorem wv_s0 {s : State}
    (hm : ∀ x, ¬ CW (ofs base x) → s.mem x = s₀.mem x) {d : Nat} (hd : ∀ y, d ≤ y → y < d + 48 → ¬ CW y)
    (hd' : d + 48 ≤ 4096) : wordsVal s.mem base d 6 = wordsVal s₀.mem base d 6 :=
  wv_congr hm 6 d (fun y h1 h2 => hd y h1 h2) (by omega)

end

end VG.Proof.P384.X86_64.Pairs
