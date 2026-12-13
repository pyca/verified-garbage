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
import VerifiedGarbage.Proof.Weierstrass.HambTwo
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJDigit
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

/-- What the comb writes: its slots and the temporaries. -/
def CW (y : Nat) : Prop := PW cWr y

theorem CW_lt {y : Nat} (h : CW y) : y < 4096 := by
  rcases h with h | ⟨o, ho, h⟩
  · exact tmp_lt h
  · simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at ho; omega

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
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * 6)) K.one = 1

/-- `ρ = R⁻¹ mod p`, what the integer 1 stands for. -/
abbrev ρP (C : Curve) [NeZero C.p] : Fe C := rinv C.p (2 ^ (64 * 6))

/-- The entry index of comb `j` (from 1). -/
abbrev idxP (B j : Nat) : Nat := hIdx (planes B 4 (6 * 16)) 6 1 j 0 + 1

/-- The loop's invariant, sum `z`: the registers but `pClob` and `rbx`, the memory but `CW`, `A` and `ZZZ`
below `p`, and XYZZ coordinates of `[z]P` with `ZZ`, `ZZZ` scaled by `R` where `g` holds. -/
structure CInv (K : TCombCfg) (C : Curve) [NeZero C.p] (P : Point C) (base : Addr) (size : Nat)
    (s₀ s : State) (g : Prop) (z : Int) : Prop where
  scr : Scr s base size
  gpr : ∀ r, r ∉ pClob → r ≠ .rbx → s.gpr r = s₀.gpr r
  mem : ∀ x, ¬ CW (ofs base x) → s.mem x = s₀.mem x
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  syms : s.syms = s₀.syms
  lt : ∀ x ∈ [736, 784, 832, 1408], wordsVal s.mem base x 6 < C.p
  rep : g → InvZ C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832 * ρP C)
    (tmv C 6 base s 1408 * ρP C) (zmul z P)

/-! ## Frames -/

theorem CW_iv {y : Nat} (h : CW y) : (736 ≤ y ∧ y < 1456) ∨ (1504 ≤ y ∧ y < 1552) ∨ (1984 ≤ y ∧ y < 2024) ∨
    (4048 ≤ y ∧ y < 4096) := by
  rcases h with h | ⟨o, ho, h⟩
  · unfold Tmp P1L P2L O1W CTR P2H at h; omega
  · simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at ho; omega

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

theorem p384_lt : p384 < 2 ^ (64 * 6) := by unfold p384; omega_using []

theorem tbl_len {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} (h : HambOk C P 16 6 4 tbl) :
    ∀ t ∈ tbl, t.length = 32 := by
  intro t ht
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp ht
  have := h.lenH c (by rw [← h.len]; exact hc)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this

theorem hlen_cols {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} (h : HambOk C P 16 6 4 tbl) :
    (tcombWordsCols 6 tbl).length = 6144 := by
  unfold tcombWordsCols
  rw [List.length_flatMap, show (tbl.map fun t => ((List.range (2 * 6)).flatMap fun c => t.map fun e =>
      wordOf (if c < 6 then e.1 else e.2) (c % 6)).length) = tbl.map fun _ => 384 from
    List.map_congr_left fun t ht => by
      simp only [List.length_flatMap, List.length_map, tbl_len h t ht, List.map_const', List.length_range]
      decide, sum_const, h.len]

/-- What the head of a step writes (the selection, the entry and its negation). -/
def Wh (y : Nat) : Prop := (1024 ≤ y ∧ y < 1120) ∨ (1504 ≤ y ∧ y < 1552) ∨ Tmp y

theorem Wh_CW {y : Nat} (h : Wh y) : CW y := by
  rcases h with h | h | h
  · refine .inr ?_
    by_cases h' : y < 1072
    · exact ⟨1024, by simp [cWr], by omega, by omega⟩
    · exact ⟨1072, by simp [cWr], by omega, by omega⟩
  · exact .inr ⟨1504, by simp [cWr], by omega, by omega⟩
  · exact .inl h

theorem negW_CW {y : Nat} (h : (1504 ≤ y ∧ y < 1552) ∨ (1072 ≤ y ∧ y < 1120) ∨ (4048 ≤ y ∧ y < 4096)) : CW y := by
  rcases h with h | h | h
  · exact .inr ⟨1504, by simp [cWr], h⟩
  · exact .inr ⟨1072, by simp [cWr], h⟩
  · exact .inl (.inr (.inr (by unfold P2H; omega)))

theorem pClob_head : ∀ r ∈ ([.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg),
    r ∈ pClob := by decide

/-- The registers a step's head changes: `pClob` and `rbx`. -/
abbrev hClob : List Reg := .rbx :: pClob

theorem notIn {l : List Reg} (h : ∀ r ∈ l, r ∈ pClob) {r : Reg} (hr : r ∉ pClob) : r ∉ l := fun hl => hr (h r hl)

theorem selV0 (m₀ : Mem) (B : Addr) (i : Nat) (f : Nat → BitVec 128 := fun _ => 0) :
    SelV m₀ B i (fun _ _ => 0) 0 (sel0 true f B) := by
  refine ⟨rfl, by simp [sel0], fun q _ l _ => ?_⟩
  simp only [sel0, ↓reduceIte, accW, Nat.not_lt_zero, and_false]
  show (0 : BitVec 128).extractLsb' (64 * l) 64 = _
  simp

section
variable {K : TCombCfg} {tsym : String} {oneS : Nat} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

theorem CFix.modAt (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) {t : State}
    (hM : ∀ x, ¬ CW (ofs base x) → t.mem x = s₀.mem x) : ModOkW K.M size C.p t.mem base := by
  obtain ⟨a, b, c, d, e, f, g'⟩ := hF.mod
  refine ⟨a, b, c, d, ?_, f, g'⟩
  rw [hk.mo, hk.n6, wv_s0 hM (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]
  have := hF.mod.val; rw [hk.mo, hk.n6] at this; exact this

/-- The selection of the entry of comb `g = rbx`: its digit, and its 16 units, which leave the entry in the
accumulators. -/
theorem selP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) {s : State} (hs : Scr s base size)
    (hM : ∀ x, ¬ CW (ofs base x) → s.mem x = s₀.mem x) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr)
    (hsy : s.syms = s₀.syms) {g : Nat} (hb : s.gpr .rbx = BitVec.ofNat 64 g) (hg : g < 64) :
    WP isa (.seq (.block (selBegin K tsym)) selLoop) s fun t =>
      Fr [.rax, .rcx, .rdx, .r8] base Tmp s t ∧ t.syms = s.syms ∧
      ∀ q < 12, ∀ l < 2, qword (t.xmm (selX q)) l =
        accW s₀.mem (T + BitVec.ofNat 64 (g % 16 * 3072)) (idxP B g) (fun _ _ => 0) 16 q l := by
  have hn := hs.nowrap
  have hsz4 := hF.ctx.sz
  refine WP.seq ?_
  have hidx := hIdx_lt (planes B 4 (6 * 16)) K.w 1 g 0
  have h32 : 2 ^ (K.w - 1) = 32 := by rw [hk.w]
  rw [h32] at hidx
  refine WP.mono_syms (selBegin_ok K tsym (T := T) hs (by unfold CTR; omega) hF.tb hk.w (by rw [hk.bits]; omega)
    (B := planes B 4 (6 * 16)) hb hg (fun q hq => by
      rw [hk.bits, hM _ (by rw [ofs_off0 base (by omega)]; intro h; have := CW_iv h; omega)]
      exact hF.bits q hq) (by rw [hsy]; exact hF.hT)) fun t₁ ⟨a₁, f₁, _, y₁⟩ sy₁ => ?_
  rw [hk.w] at a₁ hidx
  have hs₁ := f₁.scr hs (by decide)
  have hM₁ : ∀ x, ¬ CW (ofs base x) → t₁.mem x = s₀.mem x := fun x hx => by
    rw [f₁.mem x fun h => hx (.inl (tmp_selW h))]; exact hM x hx
  have hσ := selOk_tbl (hF.tblAt hM₁ (by rw [f₁.rd, hrd]) (by rw [f₁.wr, hwr]))
    hF.out (o := g % 16 * 3072) (n := 16)
    (by rw [hlen_cols hF.hamb]; have := Nat.mod_lt g (show 0 < 16 by decide); omega) (hF.far hM₁) a₁ rfl
  refine WP.mono_syms (selLoop_ok hs₁ (by unfold CTR; omega) hσ) fun a ⟨Sa, Fa, _, ya⟩ sya => ?_
  have SV := SelV.steps (m₀ := s₀.mem) (B := T + BitVec.ofNat 64 (g % 16 * 3072))
    (i := hIdx (planes B 4 (6 * 16)) 6 1 g 0 + 1) (ini := fun _ _ => 0) (by omega) 16 (selV0 _ _ _) (by decide)
  refine ⟨(f₁.mono (fun r hr => hr) fun y h => tmp_selW h).trans
      (Fa.mono (fun r hr => by revert r; decide) fun y h => tmp_selW h), by rw [sya, sy₁], fun q hq l hl => ?_⟩
  rw [Sa.at_.acc q hq]
  rw [Nat.zero_add] at SV
  exact SV.acc q hq l hl

end

/-! ## A step -/

section
variable {K : TCombCfg} {tsym : String} {oneS : Nat} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

/-- The head of step `j`, then `c`: `rbx = j - 1`, the entry of comb `j - 1` selected into `E.x`, `E.y`,
negated for a clear top tooth. -/
theorem headP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {z : Int}
    {j : Nat} {s : State} (h1 : 1 ≤ j) (hj : j < 64) (hI : CInv K C P base size s₀ s g z)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) {c : Prog isa} {R : State → Prop}
    (hc : ∀ t, Scr t base size → t.gpr .rbx = BitVec.ofNat 64 (j - 1) → Fr hClob base Wh s t → t.syms = s.syms →
      wordsVal t.mem base 1024 6 = (combAt tbl ((j - 1) % 16) (idxP B (j - 1) - 1)).1 →
      wordsVal t.mem base 1072 6 = (if hTop (planes B 4 (6 * 16)) 6 1 (j - 1) 0 then
        (combAt tbl ((j - 1) % 16) (idxP B (j - 1) - 1)).2
        else (0 + C.p - (combAt tbl ((j - 1) % 16) (idxP B (j - 1) - 1)).2) % C.p) → WP isa c t R) :
    WP isa (.seq (.block (.alu .sub .rbx (.imm 1) :: selBegin K tsym))
      (.seq selLoop (.seq (.block (fold K ++ K.hnegY 1 0)) c))) s R := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  have hl := tbl_len hF.hamb
  have hidx := hIdx_lt (planes B 4 (6 * 16)) 6 1 (j - 1) 0
  have h32 : 2 ^ (6 - 1) = 32 := rfl
  rw [h32] at hidx
  have hc16 : (j - 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hlt := hF.hamb.lt ((j - 1) % 16) hc16 (idxP B (j - 1) - 1) (by unfold idxP; omega)
  have hp384 : C.p < 2 ^ (64 * 6) := hp ▸ p384_lt
  refine WP.seq ?_
  rw [show (Instr.alu .sub .rbx (.imm 1) :: selBegin K tsym) = [.alu .sub .rbx (.imm 1)] ++ selBegin K tsym from rfl,
    WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s h1 (by omega) hb) fun t₁ ⟨b₁, k₁⟩ sy₁ => ?_
  have hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hsel := WP.seq_iff.mp (selP_ok hk hF hs₁ (fun x hx => by rw [k₁.2.1]; exact hI.mem x hx)
    (by rw [k₁.2.2.1, hI.rd]) (by rw [k₁.2.2.2, hI.wr]) (by rw [sy₁, hI.syms]) b₁ (by omega))
  refine WP.mono hsel fun t₂ h₂ => WP.seq (WP.mono h₂ fun t₃ ⟨F₃, sy₃, acc₃⟩ => WP.seq ?_)
  have hs₃ := F₃.scr hs₁ (by decide)
  have hM₃ : ∀ x, ¬ CW (ofs base x) → t₃.mem x = s₀.mem x := fun x hx => by
    rw [F₃.mem x fun h => hx (.inl h), k₁.2.1]; exact hI.mem x hx
  rw [WP.block_append_iff]
  refine WP.mono_syms (fold_ok K hs₃ (by rw [hk.E]; dsimp only; omega) (by rw [hk.E]; decide) (m₀ := s₀.mem) (T := T)
    (tbl := tbl) (fun k hk' => hF.hTM.val k hk') hl (by rw [hF.hamb.len]; exact hc16) (by unfold idxP; omega)
    (by unfold idxP; omega) acc₃ (by omega) (by omega)) fun t₄ ⟨x₄, y₄, w₄, g₄⟩ sy₄ => ?_
  rw [hk.E] at x₄ y₄ w₄
  dsimp only at x₄ y₄ w₄
  have hs₄ : Scr t₄ base size := ⟨(g₄.1 _).trans hs₃.rdi, g₄.2.2 ▸ hs₃.wr, hn⟩
  have hM₄ : ∀ x, ¬ CW (ofs base x) → t₄.mem x = s₀.mem x := fun x hx =>
    (w₄ x (by
      rcases Nat.lt_or_ge (ofs base x) 1024 with h | h
      · exact .inl h
      · right; by_contra hc; exact hx (Wh_CW (.inl ⟨h, by omega⟩)))).trans (hM₃ x hx)
  have hz₄ : wordsVal t₄.mem base 208 6 = 0 := by
    rw [wv_s0 hM₄ (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]; exact hF.zero
  have hbits₄ : ∀ q < 384, t₄.mem (off base (2224 + q)) = if (planes B 4 (6 * 16)).testBit q then 1 else 0 :=
    fun q hq => by
      rw [hM₄ _ (by rw [ofs_off0 base (by omega)]; intro h; have := CW_iv h; omega)]; exact hF.bits q hq
  have hb₄ : t₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [g₄.1, F₃.gpr _ (by decide), b₁]
  refine WP.mono_syms (negY_ok hk hs₄ (by omega) (hF.modAt hk hM₄) hz₄ (by rw [y₄]; exact hlt.2) hb₄ (by omega)
    hbits₄) fun t₅ ⟨v₅, f₅⟩ sy₅ => ?_
  have F1 : Fr hClob base Wh s t₁ := (Fr.of_keeps k₁).mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide)
    fun _ h => h
  have F3 : Fr hClob base Wh t₁ t₃ := F₃.mono (fun r hr => by revert r; decide) fun _ h => .inr (.inr h)
  have F4 : Fr hClob base Wh t₃ t₄ := ⟨fun r _ => g₄.1 r, fun x hx => w₄ x (by
    rcases Nat.lt_or_ge (ofs base x) 1024 with h | h
    · exact .inl h
    · right; by_contra hc; exact hx (.inl ⟨h, by omega⟩)), g₄.2.1, g₄.2.2⟩
  have F5 : Fr hClob base Wh t₄ t₅ := f₅.mono (fun r hr => List.mem_cons_of_mem _ (pClob_head r hr)) fun y h => by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inl (by omega)
    · exact .inr (.inr (.inr (.inr (by unfold P2H; omega))))
  refine hc t₅ (f₅.scr hs₄ (by decide)) (by rw [f₅.gpr _ (by decide), hb₄]) (((F1.trans F3).trans F4).trans F5)
    (by rw [sy₅, sy₄, sy₃, sy₁]) ?_ ?_
  · rw [wordsVal_fr f₅ (fun y h1 h2 h => by omega) (by omega)]; exact x₄
  · rw [v₅, y₄]

theorem maddW : ∀ o ∈ maddI.map (pσ smC), o ∈ cWr := by decide
theorem dblW : ∀ o ∈ dblI.map (pσ sdC), o ∈ cWr := by decide

theorem PW_CW {L : List Nat} (hL : ∀ o ∈ L, o ∈ cWr) {y : Nat} (h : PW L y) : CW y := PW.mono hL h

theorem hClob_gpr {s t : State} {W : Nat → Prop} (F : Fr hClob base W s t) {r : Reg} (hr : r ∉ pClob)
    (hb : r ≠ .rbx) : t.gpr r = s.gpr r :=
  F.gpr r fun h => (List.mem_cons.mp h).elim hb hr

/-- A step's head and mixed addition, then `c`: the sum plus the entry of comb `j - 1`, `rbx = j - 1`. -/
theorem maddStep_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {z : Int}
    {j : Nat} {s : State} (h1 : 1 ≤ j) (hj : j < 64)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16)))
    (hI : CInv K C P base size s₀ s g z) (hb : s.gpr .rbx = BitVec.ofNat 64 j) {c : Prog isa} {R : State → Prop}
    (hc : ∀ t, CInv K C P base size s₀ t g (z + hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16)) →
      t.gpr .rbx = BitVec.ofNat 64 (j - 1) → WP isa c t R) :
    WP isa (.seq (.block (.alu .sub .rbx (.imm 1) :: selBegin K tsym))
      (.seq selLoop (.seq (.block (fold K ++ K.hnegY 1 0)) (.seq (pprog K.M (maddP (sm K oneS))).inline c)))) s R := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  refine headP_ok hk hF h1 hj hI hb fun u hsu bu Fu syu xu yu => ?_
  have hMu : ∀ x, ¬ CW (ofs base x) → u.mem x = s₀.mem x := fun x hx =>
    (Fu.mem x fun h => hx (Wh_CW h)).trans (hI.mem x hx)
  have hAu : ∀ x ∈ [736, 784, 832, 1408], wordsVal u.mem base x 6 = wordsVal s.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wordsVal_fr Fu (fun y h1 h2 h => by unfold Wh Tmp P1L P2L O1W CTR P2H at h; omega) (by omega)
  have hc16 : (j - 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hidx := hIdx_lt (planes B 4 (6 * 16)) 6 1 (j - 1) 0
  have h32 : 2 ^ (6 - 1) = 32 := rfl
  rw [h32] at hidx
  have hlt := hF.hamb.lt ((j - 1) % 16) hc16 (idxP B (j - 1) - 1) (by unfold idxP; omega)
  have hxs : wordsVal u.mem base 1024 6 < C.p := by rw [xu]; exact hlt.1
  have hys : wordsVal u.mem base 1072 6 < C.p := by
    rw [yu]; split
    · exact hlt.2
    · exact Nat.mod_lt _ (by omega)
  have Iu : Inv K.M base size C.p cSl [736, 784, 832, 1408, 1024, 1072] (tmv C 6 base u) u := by
    refine ⟨hsu, hF.modAt hk hMu, fun x hx => ?_, fun x hx => ?_, fun x hx => by rw [hk.n6]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold cSl; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [hk.n6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · exact hxs
      · exact hys
  rw [sm_eq hk]
  refine WP.seq (WP.mono_syms (maddP_ok hF.ctx hp hF.unit (S := smC) (show (pAll smC).Nodup by decide)
    (fun x hx => by unfold cSl; exact hx) Iu (by simp [smC])) fun v ⟨Fv, Iv, _, _⟩ syv => ?_)
  have hMv : ∀ x, ¬ CW (ofs base x) → v.mem x = s₀.mem x := fun x hx =>
    (Fv.mem x fun h => hx (PW_CW maddW h)).trans (hMu x hx)
  have Fsv : Fr hClob base CW s v := (Fu.mono (fun r h => h) fun _ h => Wh_CW h).trans
    (Fv.mono (fun r h => List.mem_cons_of_mem _ h) fun _ h => PW_CW maddW h)
  have hρ : ρP C * Fin.ofNat C.p (2 ^ (64 * 6)) = 1 := by
    rw [Lean.Grind.CommSemiring.mul_comm]; exact mul_rinv hF.unit
  refine hc v ⟨Iv.scr, fun r hr hrb => (hClob_gpr Fsv hr hrb).trans (hI.gpr r hr hrb), hMv, Fsv.rd.trans hI.rd,
    Fsv.wr.trans hI.wr, by rw [syv, syu, hI.syms], fun x hx => ?_, fun hg => ?_⟩ (by rw [Fv.gpr _ (by decide), bu])
  · have := Iv.lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega)
    rwa [hk.n6] at this
  · obtain ⟨hn0, hne⟩ := hsafe hg
    have hv : ∀ x ∈ [736, 784, 832, 1408, 1024, 1072], tmv C 6 base v x =
        runOps ((maddP smC).flatMap PStep.ops) (tmv C 6 base u) x := fun x hx => by
      have := Iv.val x hx; rwa [hk.n6] at this
    have hrun : (runOps ((maddP smC).flatMap PStep.ops) (tmv C 6 base u) 736,
        runOps ((maddP smC).flatMap PStep.ops) (tmv C 6 base u) 784,
        runOps ((maddP smC).flatMap PStep.ops) (tmv C 6 base u) 832,
        runOps ((maddP smC).flatMap PStep.ops) (tmv C 6 base u) 1408) =
        maddZF (tmv C 6 base u 736) (tmv C 6 base u 784) (tmv C 6 base u 832) (tmv C 6 base u 1024)
          (tmv C 6 base u 1072) (tmv C 6 base u 1408) :=
      maddP_run (S := smC) (show (pAll smC).Nodup by decide) (tmv C 6 base u)
    have hu : ∀ x ∈ [736, 784, 832, 1408], tmv C 6 base u x = tmv C 6 base s x := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [hAu x hx]
    have hrep : InvZ C (tmv C 6 base u 736) (tmv C 6 base u 784) (tmv C 6 base u 832 * ρP C)
        (tmv C 6 base u 1408 * ρP C) (zmul z P) := by
      rw [hu _ (by simp), hu _ (by simp), hu _ (by simp), hu _ (by simp)]; exact hI.rep hg
    have hR := entry_rep hF.law (hRows_of_hamb hF.hamb) (fun c hc m hm => (hF.hamb.lt c hc m hm).2) (B := B)
      (j := j - 1) (by omega)
    have e1 : tmv C 6 base u 1024 = Fin.ofNat C.p (combAt tbl ((j - 1) % 16) (hIdx (planes B 4 (6 * 16)) 6 1 (j - 1) 0)).1
        * ρP C := by
      show toM _ _ _ = _; rw [xu]; rfl
    have e2 : tmv C 6 base u 1072 = Fin.ofNat C.p (if hTop (planes B 4 (6 * 16)) 6 1 (j - 1) 0 then
        (combAt tbl ((j - 1) % 16) (hIdx (planes B 4 (6 * 16)) 6 1 (j - 1) 0)).2 else (0 + C.p -
        (combAt tbl ((j - 1) % 16) (hIdx (planes B 4 (6 * 16)) 6 1 (j - 1) 0)).2) % C.p) * ρP C := by
      show toM _ _ _ = _; rw [yu]; rfl
    have hQa := Rep.eq_affine hF.law hR
    have hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
      have := hF.ord z 0 (by rw [e, zmul_zero']); simpa using this)
    have hne' : zmul z P ≠ zmul (hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16)) P := fun e => hne (hF.ord _ _ e)
    have hon := hF.law.onCurve_zmul hF.hamb.onP (hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16))
    rw [hQa] at hon hne'
    have h := invZ_madd hF.law hF.am3 hρ (hF.law.onCurve_zmul hF.hamb.onP z) hon hrep hQ0 hne'
    rw [← hQa, hF.law.add_zmul hF.hamb.onP, ← e1, ← e2] at h
    rw [hv 736 (by simp), hv 784 (by simp), hv 832 (by simp), hv 1408 (by simp)]
    have k1 := congrArg Prod.fst hrun
    have k2 := congrArg (fun q => q.2.1) hrun
    have k3 := congrArg (fun q => q.2.2.1) hrun
    have k4 := congrArg (fun q => q.2.2.2) hrun
    dsimp only at k1 k2 k3 k4
    rw [k1, k2, k3, k4]
    exact h

end

section
variable {K : TCombCfg} {tsym : String} {oneS : Nat} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

/-- A doubling (after comb `0` of a round): `ZZ`, `ZZZ` unscaled by the product with the integer 1 (in `E.y`),
then `c`; `rbx` kept. -/
theorem dblStep_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {z : Int}
    {s : State} (hI : CInv K C P base size s₀ s g z) {c : Prog isa} {R : State → Prop}
    (hc : ∀ t, CInv K C P base size s₀ t g (2 * z) → t.gpr .rbx = s.gpr .rbx → WP isa c t R) :
    WP isa (.seq (.block (setConst 6 K.E.y 1)) (.seq (pprog K.M (dblP (sd K oneS))).inline c)) s R := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  rw [hk.E]
  dsimp only
  refine WP.seq (WP.mono_syms (WP.vecKeep (by decide) (setConst_ok hI.scr (n := 6) (o := 1072) (x := 1) (by omega)
    (by decide))) fun u ⟨⟨e₁, k₁, O₁⟩, _, _⟩ syu => ?_)
  have Fu : Fr pClob base (fun y => 1072 ≤ y ∧ y < 1120) s u :=
    ⟨fun r hr => k₁.gpr r fun h => hr (by rw [List.mem_singleton.mp h]; decide), fun x hx => O₁ x (by omega),
      k₁.rd, k₁.wr⟩
  have WuCW : ∀ y, (1072 ≤ y ∧ y < 1120) → CW y := fun y h => .inr ⟨1072, by simp [cWr], h⟩
  have hMu : ∀ x, ¬ CW (ofs base x) → u.mem x = s₀.mem x := fun x hx =>
    (Fu.mem x fun h => hx (WuCW _ h)).trans (hI.mem x hx)
  have hAu : ∀ x ∈ [736, 784, 832, 1408], wordsVal u.mem base x 6 = wordsVal s.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact wordsVal_fr Fu (fun y h1 h2 h => by omega) (by omega)
  have hzu : wordsVal u.mem base 208 6 = 0 := by
    rw [wv_s0 hMu (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]; exact hF.zero
  have Iu : Inv K.M base size C.p cSl [736, 784, 832, 1408, 1072, 208] (tmv C 6 base u) u := by
    refine ⟨Fu.scr hI.scr rdi_pClob, hF.modAt hk hMu, fun x hx => ?_, fun x hx => ?_, fun x hx => by rw [hk.n6]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold cSl; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [hk.n6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hAu _ (by simp)]; exact hI.lt _ (by simp)
      · rw [e₁, hp]; decide
      · rw [hzu, hp]; decide
  rw [sd_eq hk]
  refine WP.seq (WP.mono_syms (dblP_ok hF.ctx hp hF.unit (S := sdC) (show (pAll sdC).Nodup by decide)
    (fun x hx => by unfold cSl; simp only [pAll, sdC, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega)
    Iu (by simp [sdC])) fun v ⟨Fv, Iv, _, _⟩ syv => ?_)
  have hMv : ∀ x, ¬ CW (ofs base x) → v.mem x = s₀.mem x := fun x hx =>
    (Fv.mem x fun h => hx (PW_CW dblW h)).trans (hMu x hx)
  have Fsv : Fr pClob base CW s v := (Fu.mono (fun r h => h) WuCW).trans
    (Fv.mono (fun r h => h) fun _ h => PW_CW dblW h)
  have hρ : ρP C * Fin.ofNat C.p (2 ^ (64 * 6)) = 1 := by
    rw [Lean.Grind.CommSemiring.mul_comm]; exact mul_rinv hF.unit
  refine hc v ⟨Iv.scr, fun r hr hrb => (Fsv.gpr r hr).trans (hI.gpr r hr hrb), hMv, Fsv.rd.trans hI.rd,
    Fsv.wr.trans hI.wr, by rw [syv, syu, hI.syms], fun x hx => ?_, fun hg => ?_⟩ (Fsv.gpr _ (by decide))
  · have := Iv.lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega)
    rwa [hk.n6] at this
  · have hv : ∀ x ∈ [736, 784, 832, 1408, 1072, 208], tmv C 6 base v x =
        runOps ((dblP sdC).flatMap PStep.ops) (tmv C 6 base u) x := fun x hx => by
      have := Iv.val x hx; rwa [hk.n6] at this
    have hrun : (runOps ((dblP sdC).flatMap PStep.ops) (tmv C 6 base u) 736,
        runOps ((dblP sdC).flatMap PStep.ops) (tmv C 6 base u) 784,
        runOps ((dblP sdC).flatMap PStep.ops) (tmv C 6 base u) 832,
        runOps ((dblP sdC).flatMap PStep.ops) (tmv C 6 base u) 1408) =
        dblPF (tmv C 6 base u 736) (tmv C 6 base u 784) (tmv C 6 base u 832) (tmv C 6 base u 1408)
          (tmv C 6 base u 1072) :=
      dblP_run (S := sdC) (show (pAll sdC).Nodup by decide) (tmv C 6 base u)
    have hu : ∀ x ∈ [736, 784, 832, 1408], tmv C 6 base u x = tmv C 6 base s x := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [hAu x hx]
    have hrep : InvZ C (tmv C 6 base u 736) (tmv C 6 base u 784) (tmv C 6 base u 832 * ρP C)
        (tmv C 6 base u 1408 * ρP C) (zmul z P) := by
      rw [hu _ (by simp), hu _ (by simp), hu _ (by simp), hu _ (by simp)]; exact hI.rep hg
    have e1 : tmv C 6 base u 1072 = ρP C := by
      show toM _ _ _ = _; rw [e₁]; show Fin.ofNat C.p 1 * _ = _
      rw [show Fin.ofNat C.p 1 = 1 from rfl, Lean.Grind.Semiring.one_mul]
    have h := invZ_dbl hF.law hF.am3 hρ (hF.law.onCurve_zmul hF.hamb.onP z) hrep
    rw [hF.law.add_zmul hF.hamb.onP, ← Int.two_mul] at h
    rw [e1] at hrun
    rw [hv 736 (by simp), hv 784 (by simp), hv 832 (by simp), hv 1408 (by simp)]
    have k1 := congrArg Prod.fst hrun
    have k2 := congrArg (fun q => q.2.1) hrun
    have k3 := congrArg (fun q => q.2.2.1) hrun
    have k4 := congrArg (fun q => q.2.2.2) hrun
    dsimp only at k1 k2 k3 k4
    rw [k1, k2, k3, k4]
    exact h

/-- `CInv` across code that changes only registers of `pClob` (and `rbx`), flags and no memory. -/
theorem CInv.keeps {g : Prop} {z : Int} {s t : State} [NeZero C.p]
    (hI : CInv K C P base size s₀ s g z) {l : List Reg} (k : Keeps l s t)
    (sy : t.syms = s.syms) (hl : ∀ r ∈ l, r ∈ hClob) : CInv K C P base size s₀ t g z := by
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C 6 base t x = tmv C 6 base s x := fun x => by show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k (fun h => absurd (hl _ h) (by decide)),
    fun r hr hrb => (k.1 r fun h => (List.mem_cons.mp (hl r h)).elim hrb hr).trans (hI.gpr r hr hrb),
    fun x hx => by rw [m]; exact hI.mem x hx, k.2.2.1.trans hI.rd, k.2.2.2.trans hI.wr,
    sy.trans hI.syms, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e, e]; exact hI.rep⟩

/-- A step of the loop: comb `j - 1` added, then the doubling after comb `0` of a round but round `0`. -/
theorem stepP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {j : Nat}
    {s : State} (h1 : 1 ≤ j) (hj : j < 64) (hsafe : HSafeZ C B 6 4 16 g)
    (hI : CInv K C P base size s₀ s g (zAtT B 6 4 16 j)) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (stepP K tsym oneS).inline s fun s' =>
      (CInv K C P base size s₀ s' g (zAtT B 6 4 16 (j - 1)) ∧ s'.gpr .rbx = BitVec.ofNat 64 (j - 1)) ∧
      s'.zf = some (decide (j - 1 = 0)) := by
  have hsafe' : g → ¬ (C.n : Int) ∣ zAtT B 6 4 16 j ∧
      ¬ (C.n : Int) ∣ (zAtT B 6 4 16 j - hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16)) := fun hg => by
    rw [zAtT_pos h1]; exact zAtG_safe hsafe hg h1 (by omega)
  have hstep : zAtT B 6 4 16 j + hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16) = zAtG B 6 4 16 (j - 1) := by
    rw [zAtT_pos h1]; exact zAtG_step h1 (by omega)
  show WP isa (.seq (.block (.alu .sub .rbx (.imm 1) :: selBegin K tsym))
    (.seq selLoop (.seq (.block (fold K ++ K.hnegY 1 0))
    (.seq (pprog K.M (maddP (sm K oneS))).inline
      (.seq (.block (TCombCfg.modNc 4 16 ++ [.alu .test .rax (.reg .rax)]))
        (.ite .ne (.block [.alu .test .rbx (.reg .rbx)])
          (.seq (.block [.alu .test .rbx (.reg .rbx)])
            (.ite .e (.block [])
              (.seq (.block (setConst 6 K.E.y 1))
                (.seq (pprog K.M (dblP (sd K oneS))).inline
                  (.block [.alu .test .rbx (.reg .rbx)]))))))))))) s _
  refine maddStep_ok hk hF h1 hj hsafe' hI hb (fun v Iv bv => ?_)
  rw [hstep] at Iv
  have fin : ∀ {t : State} {z' : Int}, CInv K C P base size s₀ t g z' →
      t.gpr .rbx = BitVec.ofNat 64 (j - 1) →
      WP isa (.block [.alu .test .rbx (.reg .rbx)]) t fun t' =>
        (CInv K C P base size s₀ t' g z' ∧ t'.gpr .rbx = BitVec.ofNat 64 (j - 1)) ∧
          t'.zf = some (decide (j - 1 = 0)) := fun It bt =>
    WP.mono_syms (testRbx_ok _ (by omega) bt) fun t' ⟨z, k⟩ sy =>
      ⟨⟨It.keeps k sy (fun _ h => absurd h List.not_mem_nil), by rw [k.1 _ (by simp)]; exact bt⟩, z⟩
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (modNc_ok v bv (g := j - 1) (st := 4) (nc := 16) (by omega) (by decide) (by decide)
    (by omega)) fun v₂ ⟨a₂, k₂, _, y₂⟩ _ => ?_
  have I₂ := Iv.keeps k₂ y₂ (fun r h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
  have b₂ : v₂.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₂.1 _ (by decide), bv]
  refine WP.mono_syms (testRax_ok v₂ (by omega) a₂) fun v₃ ⟨z₃, k₃⟩ sy₃ => ?_
  have I₃ := I₂.keeps k₃ sy₃ (fun _ h => absurd h List.not_mem_nil)
  have b₃ : v₃.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₃.1 _ (by simp), b₂]
  refine WP.ite (!decide ((j - 1) % 16 = 0)) (by show v₃.zf.map (!·) = _; rw [z₃]; rfl) (fun hb' => ?_) (fun hb' => ?_)
  · have hne : ¬ (j - 1) % 16 = 0 := by simpa using hb'
    rw [zAtT_pred, ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.1)]
    exact fin I₃ b₃
  · have heq : (j - 1) % 16 = 0 := by simpa using hb'
    refine WP.seq (WP.mono_syms (testRbx_ok v₃ (by omega) b₃) fun v₄ ⟨z₄, k₄⟩ sy₄ => ?_)
    have I₄ := I₃.keeps k₄ sy₄ (fun _ h => absurd h List.not_mem_nil)
    have b₄ : v₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₄.1 _ (by simp), b₃]
    refine WP.ite (decide (j - 1 = 0)) z₄ (fun hb'' => ?_) (fun hb'' => ?_)
    · have h0 : j - 1 = 0 := by simpa using hb''
      rw [zAtT_pred, ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2 h0)]
      exact WP.block_nil ⟨⟨I₄, b₄⟩, by rw [z₄]⟩
    · have h0 : ¬ j - 1 = 0 := by simpa using hb''
      rw [zAtT_pred, ite_eq_left_of_eq_true _ _ (eq_true ⟨heq, h0⟩)]
      exact dblStep_ok hk hF I₄ fun v₆ I₆ b₆ => fin I₆ (b₆.trans b₄)

/-- The loop over the combs, from `rbx = 63`. -/
theorem loopP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop}
    (hsafe : HSafeZ C B 6 4 16 g) {s : State} (hI : CInv K C P base size s₀ s g (zAtT B 6 4 16 63))
    (hb : s.gpr .rbx = BitVec.ofNat 64 63) :
    WP isa (.loop (stepP K tsym oneS).inline .ne) s fun s' =>
      CInv K C P base size s₀ s' g (zAtT B 6 4 16 0) :=
  countLoop_ok (Inv := fun j s => CInv K C P base size s₀ s g (zAtT B 6 4 16 j) ∧
      s.gpr .rbx = BitVec.ofNat 64 j) (n := 63)
    (fun j s h1 h2 ⟨I, b⟩ => stepP_ok hk hF h1 (by omega) hsafe I b) (fun _ h => h.1) (by decide) ⟨hI, hb⟩

end

/-! ## The start -/

theorem rrP_eq : rrP = 2 ^ (64 * 6) * 2 ^ (64 * 6) % p384 := by unfold rrP p384; omega_using []

theorem zAt63 (B : Nat) : zAtT B 6 4 16 63 = hDig B 6 4 15 3 := by
  unfold zAtT zAtG
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), show 63 / 16 + 1 = 4 from rfl, show 63 / 16 = 3 from rfl,
    show 63 % 16 = 15 from rfl, hHi_top, show (15 : Nat) = 16 - 1 from rfl,
    hPartT_step (j := 16) (by decide) (Nat.le_refl _), hPartT_top]
  simp

theorem sq_rho {p : Nat} [NeZero p] (Q : Nat) (ρ : Fin p) (h : Fin.ofNat p Q * ρ = 1) :
    Fin.ofNat p (Q * Q % p) * ρ * ρ = 1 := by
  rw [ofNat_mod, ofNat_mul']
  generalize Fin.ofNat p Q = r at h ⊢
  grind

/-- What the start writes before its product. -/
def Wst (y : Nat) : Prop := Wh y ∨ (832 ≤ y ∧ y < 880) ∨ (1408 ≤ y ∧ y < 1456)

theorem Wst_CW {y : Nat} (h : Wst y) : CW y := by
  rcases h with h | h | h
  · exact Wh_CW h
  · exact .inr ⟨832, by simp [cWr], h⟩
  · exact .inr ⟨1408, by simp [cWr], h⟩

theorem cancel_rho {p : Nat} [NeZero p] (w r ρ : Fin p) (h : r * ρ * ρ = 1) : w * ρ * (r * ρ) = w := by grind

/-- `R² ρ² = 1`. -/
theorem rr_rho {C : Curve} [NeZero C.p] (hp : C.p = p384) (hu : UnitMod C.p (2 ^ (64 * 6))) :
    Fin.ofNat C.p rrP * ρP C * ρP C = 1 := by
  have h := mul_rinv (m := C.p) hu
  have e : rrP = 2 ^ (64 * 6) * 2 ^ (64 * 6) % C.p := by rw [hp]; exact rrP_eq
  rw [e]
  show Fin.ofNat C.p (2 ^ (64 * 6) * 2 ^ (64 * 6) % C.p) * rinv C.p (2 ^ (64 * 6)) * rinv C.p (2 ^ (64 * 6)) = 1
  revert h
  generalize 2 ^ (64 * 6) = Q
  intro h
  exact sq_rho Q _ h

section
variable {K : TCombCfg} {tsym : String} {oneS : Nat} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

/-- The start, then `c`: comb 63's entry selected into `E`, `A` that entry (`X`, `Y` times `R²` into
Montgomery's form, `ZZ = ZZZ = R²`), `rbx = 63`. -/
theorem preP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop}
    (hs : Scr s₀ base size) {c : Prog isa} {R : State → Prop}
    (hc : ∀ t, CInv K C P base size s₀ t g (zAtT B 6 4 16 63) → t.gpr .rbx = BitVec.ofNat 64 63 → WP isa c t R) :
    WP isa (.seq (.block (.mov32 .rbx (.imm 63) :: selBegin K tsym)) (.seq selLoop
      (.seq (.block (fold K ++ K.hnegY 1 0 ++ setConst 6 K.A.z rrP ++ copy 6 K.S.t5 K.A.z))
      (.seq (pprog K.M [.mul2 K.A.x K.E.x K.A.z K.A.y K.E.y K.A.z]).inline c)))) s₀ R := by
  have hn := hs.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  have hl := tbl_len hF.hamb
  have hidx := hIdx_lt (planes B 4 (6 * 16)) 6 1 63 0
  rw [show 2 ^ (6 - 1) = 32 from rfl] at hidx
  have hlt := hF.hamb.lt 15 (by decide) (idxP B 63 - 1) (by unfold idxP; omega)
  have hp384 : C.p < 2 ^ (64 * 6) := hp ▸ p384_lt
  refine WP.seq ?_
  rw [show (Instr.mov32 .rbx (.imm 63) :: selBegin K tsym) =
    [.mov32 .rbx (.imm (BitVec.ofNat 32 63))] ++ selBegin K tsym from rfl, WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s₀ (v := 63) (by decide)) fun t₁ ⟨b₁, k₁⟩ sy₁ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  have hsel := WP.seq_iff.mp (selP_ok hk hF hs₁ (fun x _ => by rw [k₁.2.1]) k₁.2.2.1 k₁.2.2.2 sy₁ b₁ (by decide))
  refine WP.mono hsel fun t₂ h₂ => WP.seq (WP.mono h₂ fun t₃ ⟨F₃, sy₃, acc₃⟩ => WP.seq ?_)
  have hs₃ := F₃.scr hs₁ (by decide)
  have hM₃ : ∀ x, ¬ CW (ofs base x) → t₃.mem x = s₀.mem x := fun x hx => by
    rw [F₃.mem x fun h => hx (.inl h), k₁.2.1]
  rw [hk.A, hk.E, hk.t5]
  dsimp only
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (fold_ok K hs₃ (by rw [hk.E]; dsimp only; omega) (by rw [hk.E]; decide) (m₀ := s₀.mem) (T := T)
    (tbl := tbl) (fun k hk' => hF.hTM.val k hk') hl (c := 15) (by rw [hF.hamb.len]; decide) (by unfold idxP; omega)
    (by unfold idxP; omega) acc₃ (by omega) (by omega)) fun t₄ ⟨x₄, y₄, w₄, g₄⟩ sy₄ => ?_
  rw [hk.E] at x₄ y₄ w₄
  dsimp only at x₄ y₄ w₄
  have hs₄ : Scr t₄ base size := ⟨(g₄.1 _).trans hs₃.rdi, g₄.2.2 ▸ hs₃.wr, hn⟩
  have hM₄ : ∀ x, ¬ CW (ofs base x) → t₄.mem x = s₀.mem x := fun x hx =>
    (w₄ x (by
      rcases Nat.lt_or_ge (ofs base x) 1024 with h | h
      · exact .inl h
      · right; by_contra hc; exact hx (Wh_CW (.inl ⟨h, by omega⟩)))).trans (hM₃ x hx)
  have hz₄ : wordsVal t₄.mem base 208 6 = 0 := by
    rw [wv_s0 hM₄ (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]; exact hF.zero
  have hbits₄ : ∀ q < 384, t₄.mem (off base (2224 + q)) = if (planes B 4 (6 * 16)).testBit q then 1 else 0 :=
    fun q hq => by
      rw [hM₄ _ (by rw [ofs_off0 base (by omega)]; intro h; have := CW_iv h; omega)]; exact hF.bits q hq
  have hb₄ : t₄.gpr .rbx = BitVec.ofNat 64 63 := by rw [g₄.1, F₃.gpr _ (by decide), b₁]
  rw [WP.block_append_iff]
  refine WP.mono_syms (negY_ok hk hs₄ (by omega) (hF.modAt hk hM₄) hz₄ (by rw [y₄]; exact hlt.2) hb₄ (by decide)
    hbits₄) fun t₅ ⟨v₅, f₅⟩ sy₅ => ?_
  have hs₅ := f₅.scr hs₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (setConst_ok hs₅ (n := 6) (o := 832) (x := rrP) (by omega) (by unfold rrP; omega_using []))
    fun t₆ ⟨e₆, k₆, O₆⟩ sy₆ => ?_
  have hs₆ : Scr t₆ base size := ⟨(k₆.gpr _ (by decide)).trans hs₅.rdi, k₆.wr ▸ hs₅.wr, hn⟩
  refine WP.mono_syms (copy_ok 6 hs₆ (o := 1408) (a := 832) (by omega) (by omega) (by omega))
    fun t₇ ⟨e₇, k₇, O₇⟩ sy₇ => ?_
  have hs₇ : Scr t₇ base size := ⟨(k₇.gpr _ (by decide)).trans hs₆.rdi, k₇.wr ▸ hs₆.wr, hn⟩
  -- What the block wrote.
  have F1 : Fr hClob base Wst s₀ t₁ := (Fr.of_keeps k₁).mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide)
    fun _ h => h
  have F3 : Fr hClob base Wst t₁ t₃ := F₃.mono (fun r hr => by revert r; decide) fun _ h => .inl (.inr (.inr h))
  have F4 : Fr hClob base Wst t₃ t₄ := ⟨fun r _ => g₄.1 r, fun x hx => w₄ x (by
    rcases Nat.lt_or_ge (ofs base x) 1024 with h | h
    · exact .inl h
    · right; by_contra hc; exact hx (.inl (.inl ⟨h, by omega⟩))), g₄.2.1, g₄.2.2⟩
  have F5 : Fr hClob base Wst t₄ t₅ := f₅.mono (fun r hr => List.mem_cons_of_mem _ (pClob_head r hr)) fun y h => by
    rcases h with h | h | h
    · exact .inl (.inr (.inl h))
    · exact .inl (.inl (by omega))
    · exact .inl (.inr (.inr (.inr (.inr (by unfold P2H; omega)))))
  have F6 : Fr hClob base Wst t₅ t₆ := ⟨fun r hr => k₆.gpr r fun h => hr (by
      rw [List.mem_singleton.mp h]; decide), fun x hx => O₆ x (by
    rcases Nat.lt_or_ge (ofs base x) 832 with h | h
    · exact .inl h
    · right; by_contra hc; exact hx (.inr (.inl ⟨h, by omega⟩))), k₆.rd, k₆.wr⟩
  have F7 : Fr hClob base Wst t₆ t₇ := ⟨fun r hr => k₇.gpr r fun h => hr (by rw [List.mem_singleton.mp h]; decide),
    fun x hx => O₇ x (by
    rcases Nat.lt_or_ge (ofs base x) 1408 with h | h
    · exact .inl h
    · right; by_contra hc; exact hx (.inr (.inr ⟨h, by omega⟩))), k₇.rd, k₇.wr⟩
  have F₇ : Fr hClob base Wst s₀ t₇ := ((((F1.trans F3).trans F4).trans F5).trans F6).trans F7
  have hM₇ : ∀ x, ¬ CW (ofs base x) → t₇.mem x = s₀.mem x := fun x hx => F₇.mem x fun h => hx (Wst_CW h)
  have hx₇ : wordsVal t₇.mem base 1024 6 = (combAt tbl 15 (idxP B 63 - 1)).1 := by
    rw [O₇.wordsVal (by omega) (by omega), O₆.wordsVal (by omega) (by omega),
      wordsVal_fr f₅ (fun y h1 h2 h => by omega) (by omega)]
    exact x₄
  have hy₇ : wordsVal t₇.mem base 1072 6 = wordsVal t₅.mem base 1072 6 := by
    rw [O₇.wordsVal (by omega) (by omega), O₆.wordsVal (by omega) (by omega)]
  have hz₇ : wordsVal t₇.mem base 832 6 = rrP := by rw [O₇.wordsVal (by omega) (by omega)]; exact e₆
  have hzz₇ : wordsVal t₇.mem base 1408 6 = rrP := by rw [e₇]; exact e₆
  have hrr : rrP < C.p := by rw [hp]; unfold rrP p384; omega_using []
  have hys : wordsVal t₇.mem base 1072 6 < C.p := by
    rw [hy₇, v₅]; split
    · rw [y₄]; exact hlt.2
    · exact Nat.mod_lt _ (by omega)
  have I₇ : Inv K.M base size C.p cSl [1024, 1072, 832] (tmv C 6 base t₇) t₇ := by
    refine ⟨hs₇, hF.modAt hk hM₇, fun x hx => ?_, fun x hx => ?_, fun x hx => by rw [hk.n6]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold cSl; rcases hx with rfl | rfl | rfl <;> simp
    · rw [hk.n6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hx₇]; exact hlt.1
      · exact hys
      · rw [hz₇]; exact hrr
  refine WP.seq (WP.mono_syms (psteps_ok hF.ctx hp hF.unit [.mul2 736 1024 832 784 1072 832] (by decide)
    (fun st hst op hop x hx => by
      simp only [List.mem_singleton] at hst; subst hst
      simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false] at hop
      unfold cSl
      rcases hop with rfl | rfl <;> simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> simp) (by decide) I₇) fun t₈ ⟨F₈, I₈, _⟩ sy₈ => ?_)
  have nW8 : ∀ {y}, PW ((List.flatMap PStep.ops [PStep.mul2 736 1024 832 784 1072 832]).map FOp.out) y →
      ¬ (832 ≤ y ∧ y < 880) ∧ ¬ (1408 ≤ y ∧ y < 1456) := by
    intro y h
    rcases h with h | ⟨o, ho, h⟩
    · unfold Tmp P1L P2L O1W CTR P2H at h; omega
    · simp only [List.flatMap_cons, List.flatMap_nil, PStep.ops, List.append_nil, List.map_cons, List.map_nil,
        FOp.out, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
  have W8 : ∀ {y}, PW ((List.flatMap PStep.ops [PStep.mul2 736 1024 832 784 1072 832]).map FOp.out) y → CW y :=
    fun h => PW_CW (by decide) h
  have Fall : Fr hClob base CW s₀ t₈ := (F₇.mono (fun r h => h) fun _ h => Wst_CW h).trans
    (F₈.mono (fun r h => List.mem_cons_of_mem _ h) fun _ h => W8 h)
  have h736 : tmv C 6 base t₈ 736 = tmv C 6 base t₇ 1024 * tmv C 6 base t₇ 832 := by
    have := I₈.val 736 (by decide); rw [hk.n6] at this; exact this
  have h784 : tmv C 6 base t₈ 784 = tmv C 6 base t₇ 1072 * tmv C 6 base t₇ 832 := by
    have := I₈.val 784 (by decide); rw [hk.n6] at this; exact this
  have hz₈ : wordsVal t₈.mem base 832 6 = rrP := by
    rw [wordsVal_fr F₈ (fun y h1 h2 h => (nW8 h).1 ⟨h1, h2⟩) (by omega)]; exact hz₇
  have hzz₈ : wordsVal t₈.mem base 1408 6 = rrP := by
    rw [wordsVal_fr F₈ (fun y h1 h2 h => (nW8 h).2 ⟨h1, h2⟩) (by omega)]; exact hzz₇
  have hρ := rr_rho hp hF.unit (C := C)
  refine hc t₈ ⟨I₈.scr, fun r hr hrb => hClob_gpr Fall hr hrb, Fall.mem, Fall.rd, Fall.wr,
    by rw [sy₈, sy₇, sy₆, sy₅, sy₄, sy₃, sy₁], fun x hx => ?_, fun _ => ?_⟩
    (by rw [F₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), f₅.gpr _ (by decide), hb₄])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have := I₈.lt 736 (by decide); rwa [hk.n6] at this
    · have := I₈.lt 784 (by decide); rwa [hk.n6] at this
    · rw [hz₈]; exact hrr
    · rw [hzz₈]; exact hrr
  · rw [h736, h784, zAt63]
    have e832 : tmv C 6 base t₈ 832 * ρP C = 1 := by
      show toM _ _ _ * _ = _; rw [hz₈]; exact hρ
    have e1408 : tmv C 6 base t₈ 1408 * ρP C = 1 := by
      show toM _ _ _ * _ = _; rw [hzz₈]; exact hρ
    have e5 : ∀ v : Nat, toM C.p (2 ^ (64 * 6)) v * tmv C 6 base t₇ 832 = Fin.ofNat C.p v := fun v => by
      show Fin.ofNat C.p v * ρP C * toM _ _ _ = _
      rw [hz₇]
      show Fin.ofNat C.p v * rinv C.p (2 ^ (64 * 6)) * (Fin.ofNat C.p rrP * rinv C.p (2 ^ (64 * 6))) = _
      have hρ' : Fin.ofNat C.p rrP * rinv C.p (2 ^ (64 * 6)) * rinv C.p (2 ^ (64 * 6)) = 1 := hρ
      revert hρ'
      generalize rinv C.p (2 ^ (64 * 6)) = ρ
      generalize Fin.ofNat C.p rrP = r
      generalize Fin.ofNat C.p v = w
      intro hρ'
      exact cancel_rho w r ρ hρ'
    rw [e832, e1408, show tmv C 6 base t₇ 1024 = toM C.p (2 ^ (64 * 6)) (wordsVal t₇.mem base 1024 6) from rfl,
      show tmv C 6 base t₇ 1072 = toM C.p (2 ^ (64 * 6)) (wordsVal t₇.mem base 1072 6) from rfl, e5, e5, hx₇, hy₇, v₅,
      y₄]
    have hR := entry_rep hF.law (hRows_of_hamb hF.hamb) (fun c hc m hm => (hF.hamb.lt c hc m hm).2) (B := B)
      (j := 63) (by decide)
    exact InvZ.of_rep1 hR

end

/-! ## The end -/

theorem zAt0 (B : Nat) : zAtT B 6 4 16 0 = hHi B 6 4 16 0 := by
  unfold zAtT zAtG
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2 rfl)]
  rw [Nat.zero_div, Nat.zero_mod, Nat.zero_add, hPartT_zero, hHi_step (r := 0) (by decide), Nat.zero_add]
  omega

/-- The end steps: `ZZ`, `ZZZ` unscaled, `X·ZZZ`, `Y·ZZ`, `ZZ·ZZZ`. -/
def endL : List PStep :=
  [.mul2 832 832 1072 1408 1408 1072, .mul2 736 736 1408 784 784 832, .mul2 832 832 1408 1120 208 208]

theorem endL_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps (endL.flatMap PStep.ops) e 736, runOps (endL.flatMap PStep.ops) e 784,
      runOps (endL.flatMap PStep.ops) e 832) =
    (e 736 * (e 1408 * e 1072), e 784 * (e 832 * e 1072), e 832 * e 1072 * (e 1408 * e 1072)) := rfl

/-- What the comb's result needs: the registers but `powClob`, the memory but `CW`, `p`, `A` below `p`, and
`A = [hHi 0]P` in projective coordinates where `g` holds. -/
structure CPost (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B : Nat) (s₀ t : State) (g : Prop) :
    Prop where
  keep : KeepRegs (powClob 6) s₀ t
  mem : ∀ x, ¬ CW (ofs base x) → t.mem x = s₀.mem x
  mod : ModOkW K.M size C.p t.mem base
  lt : ∀ x ∈ [736, 784, 832], wordsVal t.mem base x 6 < C.p
  rep : g → Rep C (tmv C 6 base t 736) (tmv C 6 base t 784) (tmv C 6 base t 832) (zmul (hHi B 6 4 16 0) P)
  syms : t.syms = s₀.syms

theorem hClob_sub : ∀ r ∈ hClob, r ∈ powClob 6 := by decide

section
variable {K : TCombCfg} {tsym : String} {oneS : Nat} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

/-- The end: `ZZ`, `ZZZ` unscaled, `A` in projective coordinates, `Y` one where `Z = 0`. -/
theorem postP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {s : State}
    (hI : CInv K C P base size s₀ s g (zAtT B 6 4 16 0)) :
    WP isa (.seq (.block (setConst 6 K.E.y 1)) (.seq (pprog K.M [.mul2 K.A.z K.A.z K.E.y K.S.t5 K.S.t5 K.E.y,
        .mul2 K.A.x K.A.x K.S.t5 K.A.y K.A.y K.A.z, .mul2 K.A.z K.A.z K.S.t5 K.E.z K.zero K.zero]).inline
      (.block K.outFix))) s fun t => CPost K C P base size B s₀ t g := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  have hA := hk.A
  rw [hk.E, hk.A, hk.t5, hk.zero]
  dsimp only
  refine WP.seq (WP.mono_syms (WP.vecKeep (by decide) (setConst_ok hI.scr (n := 6) (o := 1072) (x := 1) (by omega)
    (by decide))) fun t₂ ⟨⟨e₁, k₁, O₁⟩, _, _⟩ sy₂ => ?_)
  have F₂ : Fr pClob base (fun y => 1072 ≤ y ∧ y < 1120) s t₂ :=
    ⟨fun r hr => k₁.gpr r fun h => hr (by rw [List.mem_singleton.mp h]; decide), fun x hx => O₁ x (by omega),
      k₁.rd, k₁.wr⟩
  have W2 : ∀ y, (1072 ≤ y ∧ y < 1120) → CW y := fun y h => .inr ⟨1072, by simp [cWr], h⟩
  have hM₂ : ∀ x, ¬ CW (ofs base x) → t₂.mem x = s₀.mem x := fun x hx =>
    (F₂.mem x fun h => hx (W2 _ h)).trans (hI.mem x hx)
  have hA2 : ∀ x ∈ [736, 784, 832, 1408], wordsVal t₂.mem base x 6 = wordsVal s.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact wordsVal_fr F₂ (fun y h1 h2 h => by omega) (by omega)
  have hz2 : wordsVal t₂.mem base 208 6 = 0 := by
    rw [wv_s0 hM₂ (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]; exact hF.zero
  have hs₂ := F₂.scr hI.scr rdi_pClob
  have I₂ : Inv K.M base size C.p cSl [736, 784, 832, 1408, 1072, 208] (tmv C 6 base t₂) t₂ := by
    refine ⟨hs₂, hF.modAt hk hM₂, fun x hx => ?_, fun x hx => ?_, fun x hx => by rw [hk.n6]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold cSl; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [hk.n6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hA2 _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hA2 _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hA2 _ (by simp)]; exact hI.lt _ (by simp)
      · rw [hA2 _ (by simp)]; exact hI.lt _ (by simp)
      · rw [e₁, hp]; decide
      · rw [hz2, hp]; decide
  refine WP.seq (WP.mono_syms (psteps_ok hF.ctx hp hF.unit endL (by decide)
    (fun st hst op hop x hx => by
      simp only [endL, List.mem_cons, List.not_mem_nil, or_false] at hst
      unfold cSl
      rcases hst with rfl | rfl | rfl <;>
      simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false] at hop <;>
      rcases hop with rfl | rfl <;> simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> simp) (by decide) I₂) fun t₃ ⟨F₃, I₃, _⟩ sy₃ => ?_)
  have W3 : ∀ {y}, PW ((endL.flatMap PStep.ops).map FOp.out) y → CW y := fun h => PW_CW (by decide) h
  have hM₃ : ∀ x, ¬ CW (ofs base x) → t₃.mem x = s₀.mem x := fun x hx =>
    (F₃.mem x fun h => hx (W3 h)).trans (hM₂ x hx)
  have hs₃ := I₃.scr
  have hv3 : ∀ x ∈ [736, 784, 832], tmv C 6 base t₃ x = runOps (endL.flatMap PStep.ops) (tmv C 6 base t₂) x :=
    fun x hx => by
      have := I₃.val x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide)
      rwa [hk.n6] at this
  have hl3 : ∀ x ∈ [736, 784, 832], wordsVal t₃.mem base x 6 < C.p := fun x hx => by
    have := I₃.lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide)
    rwa [hk.n6] at this
  have hz3 : wordsVal t₃.mem base 208 6 = 0 := by
    rw [wv_s0 hM₃ (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]; exact hF.zero
  have hone : K.one < 2 ^ (64 * K.M.n) := by
    rw [hk.n6]; have := hF.one_lt; rw [hp] at this; exact Nat.lt_trans this p384_lt
  refine WP.mono_syms (outFix_ok K hs₃ (by rw [hk.n6]; decide) hone (by rw [hk.n6, hA]; dsimp only; omega)
      (by rw [hk.n6, hA]; dsimp only; omega) (by rw [hk.n6, hk.zero]; omega) (by rw [hk.n6, hA, hk.zero]; decide)
      (by rw [hk.n6, hk.zero]; exact hz3))
    fun t₄ ⟨ey₄, k₄, O₄⟩ sy₄ => ?_
  rw [hk.n6, hA] at ey₄ O₄
  dsimp only at ey₄ O₄
  have hx4 : wordsVal t₄.mem base 736 6 = wordsVal t₃.mem base 736 6 := O₄.wordsVal (by omega) (by omega)
  have hz4 : wordsVal t₄.mem base 832 6 = wordsVal t₃.mem base 832 6 := O₄.wordsVal (by omega) (by omega)
  have hM₄ : ∀ x, ¬ CW (ofs base x) → t₄.mem x = s₀.mem x := fun x hx => by
    rw [O₄ x (by
      rcases Nat.lt_or_ge (ofs base x) 784 with h | h
      · exact .inl h
      · right; by_contra hc; exact hx (.inr ⟨784, by simp [cWr], h, by omega⟩))]
    exact hM₃ x hx
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, hM₄, hF.modAt hk hM₄, fun x hx => ?_, fun hg => ?_,
    by rw [sy₄, sy₃, sy₂, hI.syms]⟩
  · have hp' : r ∉ pClob := fun h => hr (hClob_sub r (List.mem_cons_of_mem _ h))
    have hb' : r ≠ .rbx := fun h => hr (hClob_sub r (by rw [h]; exact List.mem_cons_self ..))
    rw [k₄.gpr r (notIn (by decide) hp'), F₃.gpr r hp', F₂.gpr r hp', hI.gpr r hp' hb']
  · rw [k₄.rd, F₃.rd, F₂.rd, hI.rd]
  · rw [k₄.wr, F₃.wr, F₂.wr, hI.wr]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hx4]; exact hl3 _ (by simp)
    · rw [ey₄]; split
      · exact hF.one_lt
      · exact hl3 _ (by simp)
    · rw [hz4]; exact hl3 _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal t₄.mem base x 6 = wordsVal t₃.mem base y 6 →
        tmv C 6 base t₄ x = tmv C 6 base t₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    have hy5 : tmv C 6 base t₄ 784 = if tmv C 6 base t₃ 832 = 0 then 1 else tmv C 6 base t₃ 784 := by
      show toM _ _ _ = _
      rw [ey₄]
      by_cases h : wordsVal t₃.mem base 832 6 = 0
      · have h' : tmv C 6 base t₃ 832 = 0 := by show toM _ _ _ = 0; rw [h]; exact toM_zero _ _
        simp only [h, h', ↓reduceIte]; exact hF.one
      · have h' : tmv C 6 base t₃ 832 ≠ 0 := fun h0 => h ((toM_eq_zero_iff hF.unit (hl3 _ (by simp))).mp h0)
        simp only [h, h', ↓reduceIte]
    rw [e (x := 736) (y := 736) hx4, e (x := 832) (y := 832) hz4, hy5, hv3 _ (by simp), hv3 _ (by simp),
      hv3 _ (by simp)]
    have hrun := endL_run (tmv C 6 base t₂)
    have k1 := congrArg Prod.fst hrun
    have k2 := congrArg (fun q => q.2.1) hrun
    have k3 := congrArg (fun q => q.2.2) hrun
    dsimp only at k1 k2 k3
    rw [k1, k2, k3]
    have e1 : tmv C 6 base t₂ 1072 = ρP C := by
      show toM _ _ _ = _; rw [e₁]; show Fin.ofNat C.p 1 * _ = _
      rw [show Fin.ofNat C.p 1 = 1 from rfl, Lean.Grind.Semiring.one_mul]
    have ht2 : ∀ x ∈ [736, 784, 832, 1408], tmv C 6 base t₂ x = tmv C 6 base s x := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [hA2 x hx]
    rw [e1, ht2 _ (by simp), ht2 _ (by simp), ht2 _ (by simp), ht2 _ (by simp)]
    have h := InvZ.out hF.law (hI.rep hg)
    rw [zAt0] at h
    exact h

/-- The comb: `A = [hHi 0]P` where `g` and the selections are safe. -/
theorem combP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop}
    (hsafe : HSafeZ C B 6 4 16 g) (hs : Scr s₀ base size) :
    WP isa (combP K tsym oneS).inline s₀ fun t => CPost K C P base size B s₀ t g := by
  show WP isa (.seq (.block _) (.seq selLoop (.seq (.block _) (.seq (pprog K.M _).inline
    (.seq (.loop (stepP K tsym oneS).inline .ne) (.seq (.block _) (.seq (pprog K.M _).inline (.block _)))))))) s₀ _
  refine preP_ok hk hF (g := g) hs fun t hI hb => ?_
  exact WP.seq_iff.mpr (WP.mono (loopP_ok hk hF hsafe hI hb) fun _ hI' => postP_ok hk hF hI')

end

end VG.Proof.P384.X86_64.Pairs
