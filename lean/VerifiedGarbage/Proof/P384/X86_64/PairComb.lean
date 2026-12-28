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

/-- Two blocks one after the other, as one. -/
theorem seqB {a b : List Instr} {c : Prog isa} {s : State} {Q : State → Prop} :
    WP isa (.seq (.block a) (.seq (.block b) c)) s Q ↔ WP isa (.seq (.block (a ++ b)) c) s Q := by
  rw [WP.seq_iff, WP.seq_iff, WP.block_append_iff]
  exact ⟨fun h => WP.mono h fun _ h' => WP.seq_iff.mp h', fun h => WP.mono h fun _ h' => WP.seq_iff.mpr h'⟩

theorem sub1 : ∀ r ∈ ([.rax, .rdx] : List Reg), r ∈ ([.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13,
  .r14, .r15] : List Reg) := by decide
theorem sub2 : ∀ r ∈ ([.rax, .rcx, .rdx] : List Reg), r ∈ ([.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13,
  .r14, .r15] : List Reg) := by decide
theorem sub3 : ∀ r ∈ clob 6, r ∈ ([.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg) := by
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
      Fr [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] base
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
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * 6)) K.one = 1

/-- `ρ = R⁻¹ mod p`, what the integer 1 stands for. -/
abbrev ρP (C : Curve) [NeZero C.p] : Fe C := rinv C.p (2 ^ (64 * 6))

/-- The entry index of comb `j` (from 1). -/
abbrev idxP (B j : Nat) : Nat := hIdx (planes B 4 (6 * 16)) 6 1 j 0 + 1

/-- The loop's invariant for comb `j` (`rbx = j` apart), sum `z`: the registers but `pClob`, `rsi` at `RSIW`, the memory
but `CW`, `A` and `ZZZ` below `p`, XYZZ coordinates of `[z]P` with `ZZ`, `ZZZ` scaled by `R` where `g`
holds, and the accumulators after the 16 units of the selection of comb `j - 1`. -/
structure CInv (K : TCombCfg) (C : Curve) [NeZero C.p] (P : Point C) (base : Addr) (size B : Nat) (T : Addr)
    (s₀ s : State) (g : Prop) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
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

theorem CW_iv {y : Nat} (h : CW y) : (736 ≤ y ∧ y < 1456) ∨ (1504 ≤ y ∧ y < 1552) ∨ (1984 ≤ y ∧ y < 2032) ∨
    (2608 ≤ y ∧ y < 2616) ∨ (4048 ≤ y ∧ y < 4096) := by
  rcases h with (h | ⟨o, ho, h⟩) | h | h
  · unfold Tmp P1L P2L O1W CTR P2H at h; omega
  · simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · unfold RSIW at h; omega
  · unfold RBXW at h; omega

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

/-! ## A step -/

theorem p384_lt : p384 < 2 ^ (64 * 6) := by unfold p384; omega_using []

theorem tbl_len {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} (h : HambOk C P 16 6 4 tbl) :
    ∀ t ∈ tbl, t.length = 32 := by
  intro t ht
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp ht
  have := h.lenH c (by rw [← h.len]; exact hc)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this

/-- What the head of a step leaves (`fold`, `rbx - 1`, the negation, the next selection's set-up). -/
def Wh (y : Nat) : Prop := (1024 ≤ y ∧ y < 1120) ∨ (1504 ≤ y ∧ y < 1552) ∨ Tmp y ∨ (RBXW ≤ y ∧ y < RBXW + 8)

theorem Wh_CW {y : Nat} (h : Wh y) : CW y := by
  rcases h with h | h | h | h
  · refine .inl (.inr ?_)
    by_cases h' : y < 1072
    · exact ⟨1024, by simp [cWr], by omega, by omega⟩
    · exact ⟨1072, by simp [cWr], by omega, by omega⟩
  · exact .inl (.inr ⟨1504, by simp [cWr], by omega, by omega⟩)
  · exact .inl (.inl h)
  · exact .inr (.inr h)

theorem negW_CW {y : Nat} (h : (1504 ≤ y ∧ y < 1552) ∨ (1072 ≤ y ∧ y < 1120) ∨ (4048 ≤ y ∧ y < 4096)) : CW y := by
  rcases h with h | h | h
  · exact .inl (.inr ⟨1504, by simp [cWr], h⟩)
  · exact .inl (.inr ⟨1072, by simp [cWr], h⟩)
  · exact .inl (.inl (.inr (.inr (by unfold P2H; omega))))

theorem pClob_head : ∀ r ∈ ([.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg),
    r ∈ pClob := by decide

section
variable {K : TCombCfg} {tsym : String} {oneS : Nat} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

/-- The head of step `j`: the entry of comb `j - 1` (negated for a clear top tooth) in `E.x`, `E.y`,
`rbx = j - 1`, and the selection of comb `j - 2` (`0` for `j = 1`) set up. -/
theorem headP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {z : Int}
    {j : Nat} {s : State} (h1 : 1 ≤ j) (hj : j < 64) (hI : CInv K C P base size B T s₀ s g z j)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block (fold K ++ (([.alu .sub .rbx (.imm 1)] : List Instr) ++ (K.hnegY 1 0 ++ nextSel K tsym)))) s fun t =>
      Scr t base size ∧ t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧ word t.mem base RBXW = BitVec.ofNat 64 (j - 1) ∧
      Fr pClob base Wh s t ∧ t.syms = s.syms ∧
      wordsVal t.mem base 1024 6 = (combAt tbl ((j - 1) % 16) (idxP B (j - 1) - 1)).1 ∧
      wordsVal t.mem base 1072 6 = (if hTop (planes B 4 (6 * 16)) 6 1 (j - 1) 0 then
        (combAt tbl ((j - 1) % 16) (idxP B (j - 1) - 1)).2
        else (0 + C.p - (combAt tbl ((j - 1) % 16) (idxP B (j - 1) - 1)).2) % C.p) ∧
      SelAt base (bc32 (BitVec.ofNat 32 (idxP B (j - 1 - 1)))) (bc32 (BitVec.ofNat 32 2))
        (sel0 true (fun _ => 0) (T + BitVec.ofNat 64 ((j - 1 - 1) % 16 * 3072))) t := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hRS := hF.sz
  have hp := hF.hp
  have hl := tbl_len hF.hamb
  have hlen : tbl.length = 16 := hF.hamb.len
  have hidx := hIdx_lt (planes B 4 (6 * 16)) 6 1 (j - 1) 0
  have h32 : 2 ^ (6 - 1) = 32 := rfl
  rw [h32] at hidx
  have hc16 : (j - 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hlt := hF.hamb.lt ((j - 1) % 16) hc16 (idxP B (j - 1) - 1) (by unfold idxP; omega)
  have hp384 : C.p < 2 ^ (64 * 6) := hp ▸ p384_lt
  rw [WP.block_append_iff]
  refine WP.mono_syms (fold_ok K hI.scr (by rw [hk.E]; dsimp only; omega) (by rw [hk.E]; decide) (m₀ := s₀.mem) (T := T)
    (tbl := tbl) (fun k hk' => hF.hTM.val k hk') hl (by omega) (by unfold idxP; omega) (by unfold idxP; omega)
    hI.acc (by omega) (by omega)) fun t₁ ⟨x₁, y₁, w₁, g₁⟩ sy₁ => ?_
  rw [hk.E] at x₁ y₁ w₁
  dsimp only at x₁ y₁ w₁
  have hs₁ : Scr t₁ base size := ⟨(g₁.1 _).trans hI.scr.rdi, g₁.2.2 ▸ hI.scr.wr, hn⟩
  have m₁ : ∀ x, ¬ (1024 ≤ ofs base x ∧ ofs base x < 1120) → t₁.mem x = s.mem x := fun x hx => w₁ x (by omega)
  have M₀ : ∀ x, ¬ CW (ofs base x) → s.mem x = s₀.mem x := hI.mem
  -- What is `s₀`'s in `t₁`.
  have hM₁ : ∀ x, ¬ CW (ofs base x) → t₁.mem x = s₀.mem x := fun x hx =>
    (m₁ x fun h => hx (Wh_CW (.inl h))).trans (M₀ x hx)
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok t₁ h1 (by omega) (by rw [g₁.1]; exact hb)) fun t₂ ⟨b₂, k₂⟩ sy₂ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have hM₂ : ∀ x, ¬ CW (ofs base x) → t₂.mem x = s₀.mem x := fun x hx => by rw [k₂.2.1]; exact hM₁ x hx
  have hmod₂ : ModOkW K.M size C.p t₂.mem base := by
    obtain ⟨a, b, c, d, e, f, g'⟩ := hF.mod
    refine ⟨a, b, c, d, ?_, f, g'⟩
    rw [hk.mo, hk.n6, wv_s0 hM₂ (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]
    have := hF.mod.val; rw [hk.mo, hk.n6] at this; exact this
  have hz₂ : wordsVal t₂.mem base 208 6 = 0 := by
    rw [wv_s0 hM₂ (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]; exact hF.zero
  have hy₂ : wordsVal t₂.mem base 1072 6 = (combAt tbl ((j - 1) % 16) (idxP B (j - 1) - 1)).2 := by
    rw [k₂.2.1]; exact y₁
  have hbits₂ : ∀ q < 384, t₂.mem (off base (2224 + q)) = if (planes B 4 (6 * 16)).testBit q then 1 else 0 :=
    fun q hq => by
      rw [hM₂ _ (by rw [ofs_off0 base (by omega)]; intro h; have := CW_iv h; omega)]; exact hF.bits q hq
  rw [WP.block_append_iff]
  refine WP.mono_syms (negY_ok hk hs₂ (by omega) hmod₂ hz₂ (by rw [hy₂]; omega) b₂ (by omega) hbits₂)
    fun t₃ ⟨v₃, f₃⟩ sy₃ => ?_
  have hs₃ := f₃.scr hs₂ (by decide)
  have hM₃ : ∀ x, ¬ CW (ofs base x) → t₃.mem x = s₀.mem x := fun x hx =>
    (f₃.mem x fun h => hx (negW_CW h)).trans (hM₂ x hx)
  have hb₃ : t₃.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [f₃.gpr _ (by decide), b₂]
  have hbits₃ : ∀ q < 384, t₃.mem (off base (K.bits + q)) = if (planes B 4 (6 * 16)).testBit q then 1 else 0 :=
    fun q hq => by
      rw [hk.bits, hM₃ _ (by rw [ofs_off0 base (by omega)]; intro h; have := CW_iv h; omega)]; exact hF.bits q hq
  have hT₃ : t₃.syms tsym = T := by
    rw [sy₃, sy₂, sy₁, hI.syms]; exact hF.hT
  refine WP.mono (nextSel_ok K tsym hs₃ (by unfold RBXW; omega) hF.tb hk.w (by rw [hk.bits]; omega) hb₃ (by omega)
    hbits₃ (by rw [hk.bits]; decide) (by rw [hk.bits]; decide) hT₃) fun t₄ ⟨a₄, b₄, r₄, f₄, y₄⟩ => ?_
  rw [hk.w] at a₄
  have W4 : ∀ y, (selW y ∨ (RBXW ≤ y ∧ y < RBXW + 8)) → Wh y := fun y h => by
    rcases h with h | h
    · exact .inr (.inr (.inl (tmp_selW h)))
    · exact .inr (.inr (.inr h))
  have W3 : ∀ y, ((1504 ≤ y ∧ y < 1552) ∨ (1072 ≤ y ∧ y < 1120) ∨ (4048 ≤ y ∧ y < 4096)) → Wh y := fun y h => by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inl (by omega)
    · exact .inr (.inr (.inl (.inr (.inr (by unfold P2H; omega)))))
  have F₁ : Fr pClob base Wh s t₁ := ⟨fun r _ => g₁.1 r, fun x hx => m₁ x fun h => hx (.inl h), g₁.2.1, g₁.2.2⟩
  have F₂ : Fr pClob base Wh t₁ t₂ := (Fr.of_keeps k₂).mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide)
    fun _ h => h
  have F₃ : Fr pClob base Wh t₂ t₃ := f₃.mono pClob_head W3
  have F₄ : Fr pClob base Wh t₃ t₄ := f₄.mono (fun r hr => by revert r; decide) W4
  have F₂₄ : Fr [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx] base
      (fun y => (1504 ≤ y ∧ y < 1552) ∨ (1072 ≤ y ∧ y < 1120) ∨ Tmp y ∨ (RBXW ≤ y ∧ y < RBXW + 8)) t₂ t₄ :=
    (f₃.mono (fun r hr => by revert r; decide) fun y h => by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inr (.inr (by unfold P2H; omega)))))).trans
    (f₄.mono (fun r hr => by revert r; decide) fun y h => by
      rcases h with h | h
      · exact .inr (.inr (.inl (tmp_selW h)))
      · exact .inr (.inr (.inr h)))
  refine ⟨f₄.scr hs₃ (by decide), b₄, r₄, ((F₁.trans F₂).trans F₃).trans F₄, by rw [y₄, sy₃, sy₂, sy₁], ?_, ?_, a₄⟩
  · rw [wordsVal_fr F₂₄ (fun y h1 h2 h => by unfold Tmp P1L P2L O1W CTR P2H RBXW at h; omega) (by omega), k₂.2.1]
    exact x₁
  · rw [wordsVal_fr f₄ (fun y h1 h2 h => by unfold selW COLP CTR RBXW at h; omega) (by omega), v₃, hy₂]
end

section
variable {K : TCombCfg} {tsym : String} {oneS : Nat} {C : Curve} {P : Point C} {base : Addr} {size B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {s₀ : State}

theorem CFix.modAt (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) {t : State}
    (hM : ∀ x, ¬ CW (ofs base x) → t.mem x = s₀.mem x) : ModOkW K.M size C.p t.mem base := by
  obtain ⟨a, b, c, d, e, f, g'⟩ := hF.mod
  refine ⟨a, b, c, d, ?_, f, g'⟩
  rw [hk.mo, hk.n6, wv_s0 hM (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]
  have := hF.mod.val; rw [hk.mo, hk.n6] at this; exact this

theorem maddW : ∀ o ∈ maddI.map (pσ smC), o ∈ cWr := by decide
theorem dblW : ∀ o ∈ dblI.map (pσ sdC), o ∈ cWr := by decide

theorem PW_CW {L : List Nat} (hL : ∀ o ∈ L, o ∈ cWr) {y : Nat} (h : PW L y) : CW y := .inl (PW.mono hL h)

theorem selV0 (m₀ : Mem) (B : Addr) (i : Nat) (f : Nat → BitVec 128 := fun _ => 0) :
    SelV m₀ B i (fun _ _ => 0) 0 (sel0 true f B) := by
  refine ⟨rfl, by simp [sel0], fun q _ l _ => ?_⟩
  simp only [sel0, ↓reduceIte, accW, Nat.not_lt_zero, and_false]
  show (0 : BitVec 128).extractLsb' (64 * l) 64 = _
  simp

/-- A step's mixed addition: the sum plus the entry of comb `j - 1`, `rbx = j - 1` kept at `RBXW`. -/
theorem maddStep_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {z : Int}
    {j : Nat} {s : State} (h1 : 1 ≤ j) (hj : j < 64)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16)))
    (hI : CInv K C P base size B T s₀ s g z j) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.seq (.block (fold K ++ (([.alu .sub .rbx (.imm 1)] : List Instr) ++ (K.hnegY 1 0 ++ nextSel K tsym))))
      (pprog K.M (maddP (sm K oneS))).inline) s fun t =>
      CInv K C P base size B T s₀ t g (z + hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16)) (j - 1) ∧
        word t.mem base RBXW = BitVec.ofNat 64 (j - 1) := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  have hlen : (tcombWordsCols 6 tbl).length = 6144 := by
    unfold tcombWordsCols
    rw [List.length_flatMap, show (tbl.map fun t => ((List.range (2 * 6)).flatMap fun c => t.map fun e =>
        wordOf (if c < 6 then e.1 else e.2) (c % 6)).length) = tbl.map fun _ => 384 from
      List.map_congr_left fun t ht => by
        simp only [List.length_flatMap, List.length_map, tbl_len hF.hamb t ht, List.map_const', List.length_range]
        decide, sum_const, hF.hamb.len]
  refine WP.seq (WP.mono_syms (headP_ok hk hF h1 hj hI hb) fun u ⟨hsu, _, wu, Fu, syu, xu, yu, au⟩ syu' => ?_)
  have hMu : ∀ x, ¬ CW (ofs base x) → u.mem x = s₀.mem x := fun x hx =>
    (Fu.mem x fun h => hx (Wh_CW h)).trans (hI.mem x hx)
  have hAu : ∀ x ∈ [736, 784, 832, 1408], wordsVal u.mem base x 6 = wordsVal s.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wordsVal_fr Fu (fun y h1 h2 h => by unfold Wh Tmp P1L P2L O1W CTR P2H RBXW at h; omega) (by omega)
  have hc16 : (j - 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hidx := hIdx_lt (planes B 4 (6 * 16)) 6 1 (j - 1) 0
  have h32 : 2 ^ (6 - 1) = 32 := rfl
  rw [h32] at hidx
  have hidx' := hIdx_lt (planes B 4 (6 * 16)) 6 1 (j - 1 - 1) 0
  rw [h32] at hidx'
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
  have hσ : SelOk base size s₀.mem (bc32 (BitVec.ofNat 32 (idxP B (j - 1 - 1)))) (bc32 (BitVec.ofNat 32 2))
      (sel0 true (fun _ => 0) (T + BitVec.ofNat 64 ((j - 1 - 1) % 16 * 3072))) (0 + 16) u :=
    selOk_tbl (hF.tblAt hMu (Fu.rd.trans hI.rd) (Fu.wr.trans hI.wr)) hF.out (o := (j - 1 - 1) % 16 * 3072)
      (by rw [hlen]; have := Nat.mod_lt (j - 1 - 1) (show 0 < 16 by decide); omega) (hF.far hMu) au rfl
  rw [sm_eq hk]
  refine WP.mono_syms (maddP_ok hF.ctx hp hF.unit (S := smC) (show (pAll smC).Nodup by decide) (fun x hx => by unfold cSl; exact hx) Iu (by simp [smC]) hσ)
    fun v ⟨Fv, Iv, _, Sv, _⟩ syv => ?_
  -- The selection after its 16 units.
  have SV := SelV.steps (m₀ := s₀.mem) (B := T + BitVec.ofNat 64 ((j - 1 - 1) % 16 * 3072))
    (i := idxP B (j - 1 - 1)) (ini := fun _ _ => 0) (by unfold idxP; omega) 16 (selV0 _ _ _) (by decide)
  have hMv : ∀ x, ¬ CW (ofs base x) → v.mem x = s₀.mem x := fun x hx =>
    (Fv.mem x fun h => hx (PW_CW maddW h)).trans (hMu x hx)
  have Fsv : Fr pClob base CW s v := (Fu.mono (fun r h => h) fun _ h => Wh_CW h).trans
    (Fv.mono (fun r h => h) fun _ h => PW_CW maddW h)
  have nW : ∀ {y}, PW (maddI.map (pσ smC)) y → ¬ (2024 ≤ y ∧ y < 2032) ∧ ¬ (2608 ≤ y ∧ y < 2616) := by
    intro y h
    rcases h with h | ⟨o, ho, h⟩
    · unfold Tmp P1L P2L O1W CTR P2H at h; omega
    · simp only [maddI, pσ, pAll, smC, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
  have hρ : ρP C * Fin.ofNat C.p (2 ^ (64 * 6)) = 1 := by
    rw [Lean.Grind.CommSemiring.mul_comm]; exact mul_rinv hF.unit
  refine ⟨⟨Iv.scr, fun r hr => (Fsv.gpr r hr).trans (hI.gpr r hr), ?_, hMv, Fsv.rd.trans hI.rd, Fsv.wr.trans hI.wr,
    by rw [syv, syu', hI.syms], fun x hx => ?_, fun hg => ?_, fun q hq l hl => ?_⟩, ?_⟩
  · rw [Fv.word (fun i hi h => by have := nW h; unfold RSIW at this; omega) (by decide),
      Fu.word (fun i hi h => by unfold Wh Tmp P1L P2L O1W CTR P2H RBXW RSIW at h; omega) (by decide)]
    exact hI.rsi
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
  · rw [Sv.at_.acc q hq]; exact SV.acc q hq l hl
  · rw [Fv.word (fun i hi h => by have := nW h; unfold RBXW at this; omega) (by decide)]; exact wu

/-- A doubling (after comb `0` of a round): `ZZ`, `ZZZ` unscaled by the product with the integer 1
(in `E.y`), its units reading the table under the mask of index zero, which keeps the accumulators. -/
theorem dblStep_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {z : Int}
    {j : Nat} {s : State} (hI : CInv K C P base size B T s₀ s g z j) :
    WP isa (.seq (.block (oneZero K tsym)) (pprog K.M (dblP (sd K oneS))).inline) s fun t =>
      CInv K C P base size B T s₀ t g (2 * z) j ∧ word t.mem base RBXW = word s.mem base RBXW := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  have hlen : (tcombWordsCols 6 tbl).length = 6144 := by
    unfold tcombWordsCols
    rw [List.length_flatMap, show (tbl.map fun t => ((List.range (2 * 6)).flatMap fun c => t.map fun e =>
        wordOf (if c < 6 then e.1 else e.2) (c % 6)).length) = tbl.map fun _ => 384 from
      List.map_congr_left fun t ht => by
        simp only [List.length_flatMap, List.length_map, tbl_len hF.hamb t ht, List.map_const', List.length_range]
        decide, sum_const, hF.hamb.len]
  rw [oneZero, hk.E]
  dsimp only
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (WP.vecKeep (by decide) (setConst_ok hI.scr (n := 6) (o := 1072) (x := 1) (by omega) (by decide)))
    fun t₁ ⟨⟨e₁, k₁, O₁⟩, x₁, _⟩ sy₁ => ?_
  have hs₁ : Scr t₁ base size := ⟨(k₁.gpr _ (by decide)).trans hI.scr.rdi, k₁.wr ▸ hI.scr.wr, hn⟩
  refine WP.mono_syms (zeroSel_ok tsym hs₁ (by unfold CTR; omega) (T := T)
    (by rw [sy₁, hI.syms]; exact hF.hT)) fun u ⟨au, fu, _, syu⟩ syu' => ?_
  have hm1 : ∀ x, ¬ (1072 ≤ ofs base x ∧ ofs base x < 1120) → t₁.mem x = s.mem x := fun x hx => O₁ x (by omega)
  have Fu : Fr pClob base (fun y => (1072 ≤ y ∧ y < 1120) ∨ selW y) s u :=
    (⟨fun r hr => k₁.gpr r fun h => hr (by rw [List.mem_singleton.mp h]; decide), fun x hx => hm1 x fun h => hx (.inl h),
      k₁.rd, k₁.wr⟩ : Fr pClob base (fun y => (1072 ≤ y ∧ y < 1120) ∨ selW y) s t₁).trans
      (fu.mono (fun r hr => by revert r; decide) fun y h => .inr h)
  have WuCW : ∀ y, ((1072 ≤ y ∧ y < 1120) ∨ selW y) → CW y := fun y h => by
    rcases h with h | h
    · exact .inl (.inr ⟨1072, by simp [cWr], h⟩)
    · exact .inl (.inl (tmp_selW h))
  have hMu : ∀ x, ¬ CW (ofs base x) → u.mem x = s₀.mem x := fun x hx =>
    (Fu.mem x fun h => hx (WuCW _ h)).trans (hI.mem x hx)
  have hAu : ∀ x ∈ [736, 784, 832, 1408], wordsVal u.mem base x 6 = wordsVal s.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wordsVal_fr Fu (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega)
  have h1u : wordsVal u.mem base 1072 6 = 1 := by
    rw [wordsVal_fr fu (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega)]; exact e₁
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
      · rw [h1u, hp]; decide
      · rw [hzu, hp]; decide
  have hσ := selOk_tbl (hF.tblAt hMu (Fu.rd.trans hI.rd) (Fu.wr.trans hI.wr)) hF.out (o := 0) (n := 0 + 19)
    (by rw [hlen]; decide) (hF.far hMu) au (by simp [sel0])
  rw [sd_eq hk]
  refine WP.mono_syms (dblP_ok hF.ctx hp hF.unit (S := sdC) (show (pAll sdC).Nodup by decide)
    (fun x hx => by unfold cSl; simp only [pAll, sdC, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega)
    Iu (by simp [sdC]) hσ) fun v ⟨Fv, Iv, _, Sv, _⟩ syv => ?_
  have SV := SelV.steps (m₀ := s₀.mem) (B := T) (i := 0) (ini := fun q l => qword (t₁.xmm (selX q)) l)
    (by decide) 19 (u := 0) (σ := sel0 false (fun q => t₁.xmm (selX q)) T)
    ⟨rfl, by simp [sel0], fun q _ l _ => by rw [accW_0]; simp [sel0]⟩ (by decide)
  have hMv : ∀ x, ¬ CW (ofs base x) → v.mem x = s₀.mem x := fun x hx =>
    (Fv.mem x fun h => hx (PW_CW dblW h)).trans (hMu x hx)
  have Fsv : Fr pClob base CW s v := (Fu.mono (fun r h => h) WuCW).trans
    (Fv.mono (fun r h => h) fun _ h => PW_CW dblW h)
  have nW : ∀ {y}, PW (dblI.map (pσ sdC)) y → ¬ (2024 ≤ y ∧ y < 2032) ∧ ¬ (2608 ≤ y ∧ y < 2616) := by
    intro y h
    rcases h with h | ⟨o, ho, h⟩
    · unfold Tmp P1L P2L O1W CTR P2H at h; omega
    · simp only [dblI, pσ, pAll, sdC, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
  have nWu : ∀ {y}, ((1072 ≤ y ∧ y < 1120) ∨ selW y) → ¬ (2024 ≤ y ∧ y < 2032) ∧ ¬ (2608 ≤ y ∧ y < 2616) := by
    intro y h; rcases h with h | h
    · omega
    · unfold selW COLP CTR at h; omega
  have hρ : ρP C * Fin.ofNat C.p (2 ^ (64 * 6)) = 1 := by
    rw [Lean.Grind.CommSemiring.mul_comm]; exact mul_rinv hF.unit
  refine ⟨⟨Iv.scr, fun r hr => (Fsv.gpr r hr).trans (hI.gpr r hr), ?_, hMv, Fsv.rd.trans hI.rd, Fsv.wr.trans hI.wr,
    by rw [syv, syu', sy₁, hI.syms], fun x hx => ?_, fun hg => ?_, fun q hq l hl => ?_⟩, ?_⟩
  · rw [Fv.word (fun i hi h => by have := nW h; unfold RSIW at this; omega) (by decide),
      Fu.word (fun i hi h => by have := nWu h; unfold RSIW at this; omega) (by decide)]
    exact hI.rsi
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
      show toM _ _ _ = _; rw [h1u]; show Fin.ofNat C.p 1 * _ = _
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
  · rw [Sv.at_.acc q hq, SV.acc q hq l hl, accW_0, x₁]; exact hI.acc q hq l hl
  · rw [Fv.word (fun i hi h => by have := nW h; unfold RBXW at this; omega) (by decide),
      Fu.word (fun i hi h => by have := nWu h; unfold RBXW at this; omega) (by decide)]

/-- `CInv` across code that changes only `rax`, `rcx` or `rbx`, flags and no memory. -/
theorem CInv.keeps {g : Prop} {z : Int} {j : Nat} {s t : State} [NeZero C.p]
    (hI : CInv K C P base size B T s₀ s g z j) {l : List Reg} (k : Keeps l s t) (hx : t.xmm = s.xmm)
    (sy : t.syms = s.syms) (hl : ∀ r ∈ l, r ∈ pClob) : CInv K C P base size B T s₀ t g z j := by
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C 6 base t x = tmv C 6 base s x := fun x => by show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k (fun h => absurd (hl _ h) rdi_pClob), fun r hr => (k.1 r fun h => hr (hl r h)).trans (hI.gpr r hr),
    by rw [m]; exact hI.rsi, fun x hx => by rw [m]; exact hI.mem x hx, k.2.2.1.trans hI.rd, k.2.2.2.trans hI.wr,
    sy.trans hI.syms, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e, e]; exact hI.rep,
    fun q hq l hl => by rw [hx]; exact hI.acc q hq l hl⟩

/-- A step of the loop: comb `j - 1` added, then the doubling after comb `0` of a round but round `0`. -/
theorem stepP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {j : Nat}
    {s : State} (h1 : 1 ≤ j) (hj : j < 64) (hsafe : HSafeZ C B 6 4 16 g)
    (hI : CInv K C P base size B T s₀ s g (zAtT B 6 4 16 j) j) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (stepP K tsym oneS).inline s fun s' =>
      (CInv K C P base size B T s₀ s' g (zAtT B 6 4 16 (j - 1)) (j - 1) ∧ s'.gpr .rbx = BitVec.ofNat 64 (j - 1)) ∧
      s'.zf = some (decide (j - 1 = 0)) := by
  have hsafe' : g → ¬ (C.n : Int) ∣ zAtT B 6 4 16 j ∧
      ¬ (C.n : Int) ∣ (zAtT B 6 4 16 j - hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16)) := fun hg => by
    rw [zAtT_pos h1]; exact zAtG_safe hsafe hg h1 (by omega)
  have hstep : zAtT B 6 4 16 j + hDig B 6 4 ((j - 1) % 16) ((j - 1) / 16) = zAtG B 6 4 16 (j - 1) := by
    rw [zAtT_pos h1]; exact zAtG_step h1 (by omega)
  have hm := maddStep_ok hk hF h1 hj hsafe' hI hb
  rw [hstep] at hm
  show WP isa (.seq (.block (fold K)) (.seq (.block [.alu .sub .rbx (.imm 1)]) (.seq (.block (K.hnegY 1 0))
    (.seq (.block (nextSel K tsym)) (.seq (pprog K.M (maddP (sm K oneS))).inline
      (.seq (.block (.mov .rbx (.mem (sc RBXW)) :: TCombCfg.modNc 4 16 ++ [.alu .test .rax (.reg .rax)]))
        (.ite .ne (.block [.alu .test .rbx (.reg .rbx)])
          (.seq (.block [.alu .test .rbx (.reg .rbx)])
            (.ite .e (.block [])
              (.seq (.block (oneZero K tsym))
                (.seq (pprog K.M (dblP (sd K oneS))).inline
                  (.block [.mov .rbx (.mem (sc RBXW)), .alu .test .rbx (.reg .rbx)])))))))))))) s _
  rw [seqB, seqB, seqB]
  simp only [List.append_assoc]
  rw [WP.seq_iff] at hm ⊢
  refine WP.mono hm fun u hu => ?_
  rw [WP.seq_iff]
  refine WP.mono hu fun v ⟨Iv, wv⟩ => ?_
  have hsz : RBXW + 8 ≤ size := by have := hF.ctx.sz; unfold RBXW; omega
  have fin : ∀ {t : State} {z' : Int}, CInv K C P base size B T s₀ t g z' (j - 1) →
      t.gpr .rbx = BitVec.ofNat 64 (j - 1) →
      WP isa (.block [.alu .test .rbx (.reg .rbx)]) t fun t' =>
        (CInv K C P base size B T s₀ t' g z' (j - 1) ∧ t'.gpr .rbx = BitVec.ofNat 64 (j - 1)) ∧
          t'.zf = some (decide (j - 1 = 0)) := fun It bt =>
    WP.mono_syms (WP.vecKeep (by decide) (testRbx_ok _ (by omega) bt)) fun t' ⟨⟨z, k⟩, x, _⟩ sy =>
      ⟨⟨It.keeps k x sy (fun _ h => absurd h List.not_mem_nil), by rw [k.1 _ (by simp)]; exact bt⟩, z⟩
  have ldb : ∀ {t : State} {z' : Int}, CInv K C P base size B T s₀ t g z' (j - 1) →
      word t.mem base RBXW = BitVec.ofNat 64 (j - 1) →
      WP isa (.block [.mov .rbx (.mem (sc RBXW))]) t fun t' =>
        CInv K C P base size B T s₀ t' g z' (j - 1) ∧ t'.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧ t'.mem = t.mem :=
    fun It wt =>
    WP.mono_syms (WP.vecKeep (by decide) (movW_ok It.scr .rbx hsz)) fun t' ⟨⟨b, _, k⟩, x, _⟩ sy =>
      ⟨It.keeps k x sy (fun r h => by rw [List.mem_singleton.mp h]; decide), by rw [b, wt], k.2.1⟩
  refine WP.seq ?_
  rw [show ∀ l : List Instr, (Instr.mov .rbx (.mem (sc RBXW)) :: l) = [.mov .rbx (.mem (sc RBXW))] ++ l from
    fun _ => rfl]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ldb Iv wv) fun v₁ ⟨I₁, b₁, m₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (modNc_ok v₁ b₁ (g := j - 1) (st := 4) (nc := 16) (by omega) (by decide) (by decide)
    (by omega)) fun v₂ ⟨a₂, k₂, x₂, y₂⟩ _ => ?_
  have I₂ := I₁.keeps k₂ x₂ y₂ (fun r h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
  have b₂ : v₂.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₂.1 _ (by decide), b₁]
  refine WP.mono_syms (WP.vecKeep (by decide) (testRax_ok v₂ (by omega) a₂)) fun v₃ ⟨⟨z₃, k₃⟩, x₃, _⟩ sy₃ => ?_
  have I₃ := I₂.keeps k₃ x₃ sy₃ (fun _ h => absurd h List.not_mem_nil)
  have b₃ : v₃.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₃.1 _ (by simp), b₂]
  refine WP.ite (!decide ((j - 1) % 16 = 0)) (by show v₃.zf.map (!·) = _; rw [z₃]; rfl) (fun hb' => ?_) (fun hb' => ?_)
  · have hne : ¬ (j - 1) % 16 = 0 := by simpa using hb'
    rw [zAtT_pred, ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.1)]
    exact fin I₃ b₃
  · have heq : (j - 1) % 16 = 0 := by simpa using hb'
    refine WP.seq (WP.mono_syms (WP.vecKeep (by decide) (testRbx_ok v₃ (by omega) b₃))
      fun v₄ ⟨⟨z₄, k₄⟩, x₄, _⟩ sy₄ => ?_)
    have I₄ := I₃.keeps k₄ x₄ sy₄ (fun _ h => absurd h List.not_mem_nil)
    have b₄ : v₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [k₄.1 _ (by simp), b₃]
    have w₄ : word v₄.mem base RBXW = BitVec.ofNat 64 (j - 1) := by
      rw [k₄.2.1, k₃.2.1, k₂.2.1, m₁]; exact wv
    refine WP.ite (decide (j - 1 = 0)) z₄ (fun hb'' => ?_) (fun hb'' => ?_)
    · have h0 : j - 1 = 0 := by simpa using hb''
      rw [zAtT_pred, ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2 h0)]
      exact WP.block_nil ⟨⟨I₄, b₄⟩, by rw [z₄]⟩
    · have h0 : ¬ j - 1 = 0 := by simpa using hb''
      rw [zAtT_pred, ite_eq_left_of_eq_true _ _ (eq_true ⟨heq, h0⟩)]
      have hd := dblStep_ok hk hF I₄
      rw [WP.seq_iff] at hd
      rw [WP.seq_iff]
      refine WP.mono hd fun v₅ h₅ => ?_
      rw [WP.seq_iff]
      refine WP.mono h₅ fun v₆ ⟨I₆, w₆⟩ => ?_
      rw [show ([.mov .rbx (.mem (sc RBXW)), .alu .test .rbx (.reg .rbx)] : List Instr) =
        [.mov .rbx (.mem (sc RBXW))] ++ [.alu .test .rbx (.reg .rbx)] from rfl, WP.block_append_iff]
      exact WP.mono (ldb I₆ (w₆.trans w₄)) fun v₇ ⟨I₇, b₇, _⟩ => fin I₇ b₇

/-- The loop over the combs, from `rbx = 63`. -/
theorem loopP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop}
    (hsafe : HSafeZ C B 6 4 16 g) {s : State} (hI : CInv K C P base size B T s₀ s g (zAtT B 6 4 16 63) 63)
    (hb : s.gpr .rbx = BitVec.ofNat 64 63) :
    WP isa (.loop (stepP K tsym oneS).inline .ne) s fun s' =>
      CInv K C P base size B T s₀ s' g (zAtT B 6 4 16 0) 0 :=
  countLoop_ok (Inv := fun j s => CInv K C P base size B T s₀ s g (zAtT B 6 4 16 j) j ∧
      s.gpr .rbx = BitVec.ofNat 64 j) (n := 63)
    (fun j s h1 h2 ⟨I, b⟩ => stepP_ok hk hF h1 (by omega) hsafe I b) (fun _ h => h.1) (by decide) ⟨hI, hb⟩

/-! ## The start -/

theorem notIn {l : List Reg} (h : ∀ r ∈ l, r ∈ pClob) {r : Reg} (hr : r ∉ pClob) : r ∉ l := fun hl => hr (h r hl)

theorem rrP_eq : rrP = 2 ^ (64 * 6) * 2 ^ (64 * 6) % p384 := by unfold rrP p384; omega_using []

/-- `[rdi + d] = r`. -/
theorem storeR_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (r : Reg) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.store (sc d) r]) s fun t => word t.mem base d = s.gpr r ∧
      Outside base d 8 s.mem t.mem ∧ (∀ q, t.gpr q = s.gpr q) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.xmm = s.xmm := by
  have hn := hs.nowrap
  have hw : InRegions s.wr (off base d) 8 := hs.wr.inRegions (hs.contains (d := d) hd (by decide))
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, ea_sc, hs.rdi, State.store64, hw, ↓reduceIte,
    Option.some.injEq, exists_eq_left']
  exact ⟨word_writeW_self .., writeW_outside _ _ _ (by omega), fun _ => trivial, trivial, trivial, trivial⟩

theorem hlen_cols {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} (h : HambOk C P 16 6 4 tbl) :
    (tcombWordsCols 6 tbl).length = 6144 := by
  unfold tcombWordsCols
  rw [List.length_flatMap, show (tbl.map fun t => ((List.range (2 * 6)).flatMap fun c => t.map fun e =>
      wordOf (if c < 6 then e.1 else e.2) (c % 6)).length) = tbl.map fun _ => 384 from
    List.map_congr_left fun t ht => by
      simp only [List.length_flatMap, List.length_map, tbl_len h t ht, List.map_const', List.length_range]
      decide, sum_const, h.len]

/-- The start, to the first selection: `rsi` kept, comb 63's digit, and its 16 units. -/
theorem preA_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) (hs : Scr s₀ base size) :
    WP isa (.seq (.block (([.store (sc RSIW) .rsi, .mov32 .rbx (.imm 63)] : List Instr) ++ K.hdigit 1 0 ++ selBegin K tsym))
      selLoop) s₀ fun a =>
      Scr a base size ∧ a.gpr .rbx = BitVec.ofNat 64 63 ∧ word a.mem base RSIW = s₀.gpr .rsi ∧
      Fr pClob base CW s₀ a ∧ a.syms = s₀.syms ∧
      ∀ q < 12, ∀ l < 2, qword (a.xmm (selX q)) l =
        accW s₀.mem (T + BitVec.ofNat 64 (63 % 16 * 3072)) (idxP B 63) (fun _ _ => 0) 16 q l := by
  have hn := hs.nowrap
  have hsz4 := hF.ctx.sz
  have hRS := hF.sz
  simp only [List.append_assoc]
  refine WP.seq ?_
  rw [show ([.store (sc RSIW) .rsi, .mov32 .rbx (.imm 63)] : List Instr) ++ (K.hdigit 1 0 ++ selBegin K tsym) =
    [.store (sc RSIW) .rsi] ++ ([.mov32 .rbx (.imm (BitVec.ofNat 32 63))] ++ (K.hdigit 1 0 ++ selBegin K tsym))
    from rfl, WP.block_append_iff]
  refine WP.mono_syms (storeR_ok hs .rsi (d := RSIW) (by omega)) fun t₁ ⟨w₁, O₁, g₁, rd₁, wr₁, _⟩ sy₁ => ?_
  have hs₁ : Scr t₁ base size := ⟨(g₁ _).trans hs.rdi, wr₁ ▸ hs.wr, hn⟩
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok t₁ (v := 63) (by decide)) fun t₂ ⟨b₂, k₂⟩ sy₂ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have hM₂ : ∀ x, ¬ (RSIW ≤ ofs base x ∧ ofs base x < RSIW + 8) → t₂.mem x = s₀.mem x := fun x hx => by
    rw [k₂.2.1]; exact O₁ x (by omega)
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigit_ok K hs₂ (B := planes B 4 (6 * 16)) (st := 1) (i := 0) (c := 63) (N := K.w * 64)
    (by rw [hk.w]; omega) (by rw [hk.w]; omega) (by rw [hk.w]; omega) (by decide) (by rw [hk.w])
    (by rw [hk.w, hk.bits]; omega) b₂ (fun q hq => by
      rw [hk.w] at hq; rw [hk.bits, hM₂ _ (by rw [ofs_off0 base (by omega)]; unfold RSIW; omega)]
      exact hF.bits q hq)) fun t₃ ⟨_, r₃, k₃⟩ sy₃ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  have hidx := hIdx_lt (planes B 4 (6 * 16)) K.w 1 63 0
  have h32 : 2 ^ (K.w - 1) = 32 := by rw [hk.w]
  rw [h32] at hidx
  refine WP.mono_syms (selBegin_ok K tsym (T := T) hs₃ (by unfold CTR; omega) hF.tb (g := 63)
    (by rw [k₃.1 _ (by decide), b₂]) (by decide) r₃ (by omega)
    (by rw [sy₃, sy₂, sy₁]; exact hF.hT)) fun t₄ ⟨a₄, f₄, _, y₄⟩ sy₄ => ?_
  rw [hk.w] at a₄ hidx
  have hs₄ := f₄.scr hs₃ (by decide)
  have hM₄ : ∀ x, ¬ CW (ofs base x) → t₄.mem x = s₀.mem x := fun x hx => by
    rw [f₄.mem x fun h => hx (.inl (.inl (tmp_selW h))), k₃.2.1]
    exact hM₂ x fun h => hx (.inr (.inl h))
  have hσ := selOk_tbl (hF.tblAt hM₄ (by rw [f₄.rd, k₃.2.2.1, k₂.2.2.1, rd₁]) (by rw [f₄.wr, k₃.2.2.2, k₂.2.2.2, wr₁]))
    hF.out (o := 63 % 16 * 3072) (n := 16) (by simp only [hlen_cols hF.hamb]; decide) (hF.far hM₄) a₄ rfl
  refine WP.mono_syms (selLoop_ok hs₄ (by unfold CTR; omega) hσ) fun a ⟨Sa, Fa, _, ya⟩ sya => ?_
  have SV := SelV.steps (m₀ := s₀.mem) (B := T + BitVec.ofNat 64 (63 % 16 * 3072))
    (i := hIdx (planes B 4 (6 * 16)) 6 1 63 0 + 1) (ini := fun _ _ => 0) (by omega) 16 (selV0 _ _ _ (fun q => t₃.xmm (selX q))) (by decide)
  refine ⟨Fa.scr hs₄ (by decide), by rw [Fa.gpr _ (by decide), f₄.gpr _ (by decide), k₃.1 _ (by decide), b₂], ?_, ?_,
    by rw [sya, sy₄, sy₃, sy₂, sy₁], fun q hq l hl => ?_⟩
  · rw [Fa.word (fun i hi h => by unfold selW COLP CTR RSIW at h; omega) (by decide),
      f₄.word (fun i hi h => by unfold selW COLP CTR RSIW at h; omega) (by decide), show word t₃.mem base RSIW =
      word t₁.mem base RSIW by rw [k₃.2.1, k₂.2.1]]
    exact w₁.trans (by simp)
  · refine ⟨fun r hr => ?_, fun x hx => ?_, ?_, ?_⟩
    · rw [Fa.gpr r (notIn (by decide) hr), f₄.gpr r (notIn (by decide) hr), k₃.1 r (notIn (by decide) hr),
        k₂.1 r (notIn (by decide) hr), g₁]
    · rw [Fa.mem x fun h => hx (.inl (.inl (tmp_selW h)))]; exact hM₄ x hx
    · rw [Fa.rd, f₄.rd, k₃.2.2.1, k₂.2.2.1, rd₁]
    · rw [Fa.wr, f₄.wr, k₃.2.2.2, k₂.2.2.2, wr₁]
  · rw [Sa.at_.acc q hq]
    rw [Nat.zero_add] at SV
    exact SV.acc q hq l hl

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

/-- What the start's block writes. -/
def Wst (y : Nat) : Prop := (1024 ≤ y ∧ y < 1120) ∨ (1504 ≤ y ∧ y < 1552) ∨ (4048 ≤ y ∧ y < 4096) ∨
  (832 ≤ y ∧ y < 880) ∨ (1408 ≤ y ∧ y < 1456) ∨ selW y

theorem Wst_CW {y : Nat} (h : Wst y) : CW y := by
  rcases h with h | h | h | h | h | h
  · exact Wh_CW (.inl h)
  · exact Wh_CW (.inr (.inl h))
  · exact .inl (.inl (.inr (.inr (by unfold P2H; omega))))
  · exact .inl (.inr ⟨832, by simp [cWr], h⟩)
  · exact .inl (.inr ⟨1408, by simp [cWr], h⟩)
  · exact .inl (.inl (tmp_selW h))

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

/-- The start: `A` comb 63's entry (`X`, `Y` times `R²` into Montgomery's form, `ZZ = ZZZ = R²`, the
sum's `ZZ`, `ZZZ` scaled by `R`), then the selection of comb 62. -/
theorem preB_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {a : State}
    (hs : Scr a base size) (hb : a.gpr .rbx = BitVec.ofNat 64 63) (hrsi : word a.mem base RSIW = s₀.gpr .rsi)
    (hF₀ : Fr pClob base CW s₀ a) (hsy : a.syms = s₀.syms)
    (hacc : ∀ q < 12, ∀ l < 2, qword (a.xmm (selX q)) l =
        accW s₀.mem (T + BitVec.ofNat 64 (63 % 16 * 3072)) (idxP B 63) (fun _ _ => 0) 16 q l) :
    WP isa (.seq (.block (fold K)) (.seq (.block (K.hnegY 1 0))
      (.seq (.block (setConst 6 K.A.z rrP ++ copy 6 K.S.t5 K.A.z ++ zeroSel tsym))
      (.seq (pprog K.M [.mul2 K.A.x K.E.x K.A.z K.A.y K.E.y K.A.z]).inline
      (.seq (.block [.mov32 .rbx (.imm 63)]) (.seq (.block (nextSel K tsym)) selLoop)))))) a fun t =>
      CInv K C P base size B T s₀ t g (zAtT B 6 4 16 63) 63 ∧ t.gpr .rbx = BitVec.ofNat 64 63 := by
  have hn := hs.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  have hl := tbl_len hF.hamb
  have hidx := hIdx_lt (planes B 4 (6 * 16)) 6 1 63 0
  rw [show 2 ^ (6 - 1) = 32 from rfl] at hidx
  have hlt := hF.hamb.lt 15 (by decide) (idxP B 63 - 1) (by unfold idxP; omega)
  have hp384 : C.p < 2 ^ (64 * 6) := hp ▸ p384_lt
  have hMa : ∀ x, ¬ CW (ofs base x) → a.mem x = s₀.mem x := hF₀.mem
  rw [seqB, seqB]
  rw [hk.A, hk.E, hk.t5]
  dsimp only
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (fold_ok K hs (by rw [hk.E]; dsimp only; omega) (by rw [hk.E]; decide) (m₀ := s₀.mem) (T := T)
    (tbl := tbl) (fun k hk' => hF.hTM.val k hk') hl (c := 15) (by rw [hF.hamb.len]; decide) (by unfold idxP; omega)
    (by unfold idxP; omega) hacc (by omega) (by omega)) fun t₁ ⟨x₁, y₁, w₁, g₁⟩ sy₁ => ?_
  rw [hk.E] at x₁ y₁ w₁
  dsimp only at x₁ y₁ w₁
  have hs₁ : Scr t₁ base size := ⟨(g₁.1 _).trans hs.rdi, g₁.2.2 ▸ hs.wr, hn⟩
  have hM₁ : ∀ x, ¬ CW (ofs base x) → t₁.mem x = s₀.mem x := fun x hx =>
    (w₁ x (by
      rcases Nat.lt_or_ge (ofs base x) 1024 with h | h
      · exact .inl h
      · right; by_contra hc; exact hx (Wh_CW (.inl ⟨h, by omega⟩)))).trans (hMa x hx)
  rw [WP.block_append_iff]
  have hz₁ : wordsVal t₁.mem base 208 6 = 0 := by
    rw [wv_s0 hM₁ (fun y h1 h2 h => by have := CW_iv h; omega) (by decide)]; exact hF.zero
  have hbits₁ : ∀ q < 384, t₁.mem (off base (2224 + q)) = if (planes B 4 (6 * 16)).testBit q then 1 else 0 :=
    fun q hq => by
      rw [hM₁ _ (by rw [ofs_off0 base (by omega)]; intro h; have := CW_iv h; omega)]; exact hF.bits q hq
  refine WP.mono_syms (negY_ok hk hs₁ (by omega) (hF.modAt hk hM₁) hz₁ (by rw [y₁]; exact hlt.2)
    (x := 63) (by rw [g₁.1]; exact hb) (by decide) hbits₁) fun t₂ ⟨v₂, f₂⟩ sy₂ => ?_
  have hs₂ := f₂.scr hs₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (setConst_ok hs₂ (n := 6) (o := 832) (x := rrP) (by omega) (by unfold rrP; omega_using []))
    fun t₃ ⟨e₃, k₃, O₃⟩ sy₃ => ?_
  have hs₃ : Scr t₃ base size := ⟨(k₃.gpr _ (by decide)).trans hs₂.rdi, k₃.wr ▸ hs₂.wr, hn⟩
  rw [WP.block_append_iff]
  refine WP.mono_syms (copy_ok 6 hs₃ (o := 1408) (a := 832) (by omega) (by omega) (by omega))
    fun t₄ ⟨e₄, k₄, O₄⟩ sy₄ => ?_
  have hs₄ : Scr t₄ base size := ⟨(k₄.gpr _ (by decide)).trans hs₃.rdi, k₄.wr ▸ hs₃.wr, hn⟩
  refine WP.mono_syms (zeroSel_ok tsym hs₄ (by unfold CTR; omega) (T := T)
    (by rw [sy₄, sy₃, sy₂, sy₁, hsy]; exact hF.hT)) fun t₅ ⟨a₅, f₅, _, y₅⟩ sy₅ => ?_
  -- What the block wrote.
  have Fa1 : Fr pClob base Wst a t₁ := ⟨fun r _ => g₁.1 r, fun x hx => w₁ x (by
    rcases Nat.lt_or_ge (ofs base x) 1024 with h | h
    · exact .inl h
    · right; by_contra hc; exact hx (.inl ⟨h, by omega⟩)), g₁.2.1, g₁.2.2⟩
  have F12 : Fr pClob base Wst t₁ t₂ := f₂.mono pClob_head fun y h => by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inl (by omega)
    · exact .inr (.inr (.inl h))
  have F23 : Fr pClob base Wst t₂ t₃ := ⟨fun r hr => k₃.gpr r (notIn (by decide) hr), fun x hx => O₃ x (by
    rcases Nat.lt_or_ge (ofs base x) 832 with h | h
    · exact .inl h
    · right; by_contra hc; exact hx (.inr (.inr (.inr (.inl ⟨h, by omega⟩))))), k₃.rd, k₃.wr⟩
  have F34 : Fr pClob base Wst t₃ t₄ := ⟨fun r hr => k₄.gpr r (notIn (by decide) hr), fun x hx => O₄ x (by
    rcases Nat.lt_or_ge (ofs base x) 1408 with h | h
    · exact .inl h
    · right; by_contra hc; exact hx (.inr (.inr (.inr (.inr (.inl ⟨h, by omega⟩)))))), k₄.rd, k₄.wr⟩
  have F45 : Fr pClob base Wst t₄ t₅ :=
    f₅.mono (fun r hr => by revert r; decide) fun y h => .inr (.inr (.inr (.inr (.inr h))))
  have F₅ : Fr pClob base Wst a t₅ := (((Fa1.trans F12).trans F23).trans F34).trans F45
  have hM₅ : ∀ x, ¬ CW (ofs base x) → t₅.mem x = s₀.mem x := fun x hx =>
    (F₅.mem x fun h => hx (Wst_CW h)).trans (hMa x hx)
  have hx₅ : wordsVal t₅.mem base 1024 6 = (combAt tbl 15 (idxP B 63 - 1)).1 := by
    rw [wordsVal_fr f₅ (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega),
      O₄.wordsVal (by omega) (by omega), O₃.wordsVal (by omega) (by omega),
      wordsVal_fr f₂ (fun y h1 h2 h => by omega) (by omega)]
    exact x₁
  have hy₅ : wordsVal t₅.mem base 1072 6 = wordsVal t₂.mem base 1072 6 := by
    rw [wordsVal_fr f₅ (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega),
      O₄.wordsVal (by omega) (by omega), O₃.wordsVal (by omega) (by omega)]
  have hz₅ : wordsVal t₅.mem base 832 6 = rrP := by
    rw [wordsVal_fr f₅ (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega),
      O₄.wordsVal (by omega) (by omega)]; exact e₃
  have hzz₅ : wordsVal t₅.mem base 1408 6 = rrP := by
    rw [wordsVal_fr f₅ (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega), e₄]; exact e₃
  have hrr : rrP < C.p := by rw [hp]; unfold rrP p384; omega_using []
  have hys : wordsVal t₅.mem base 1072 6 < C.p := by
    rw [hy₅, v₂]; split
    · rw [y₁]; exact hlt.2
    · exact Nat.mod_lt _ (by omega)
  have hs₅ := F₅.scr hs rdi_pClob
  have I₅ : Inv K.M base size C.p cSl [1024, 1072, 832] (tmv C 6 base t₅) t₅ := by
    refine ⟨hs₅, hF.modAt hk hM₅, fun x hx => ?_, fun x hx => ?_, fun x hx => by rw [hk.n6]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold cSl; rcases hx with rfl | rfl | rfl <;> simp
    · rw [hk.n6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hx₅]; exact hlt.1
      · exact hys
      · rw [hz₅]; exact hrr
  have hσ₅ := selOk_tbl (hF.tblAt hM₅ (F₅.rd.trans hF₀.rd) (F₅.wr.trans hF₀.wr)) hF.out (o := 0) (n := 0 + 3)
    (by simp only [hlen_cols hF.hamb]; decide) (hF.far hM₅) a₅ (by simp [sel0])
  refine WP.seq (WP.mono_syms (psteps_ok hF.ctx hp hF.unit [.mul2 736 1024 832 784 1072 832] (by decide)
    (fun st hst op hop x hx => by
      simp only [List.mem_singleton] at hst; subst hst
      simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false] at hop
      unfold cSl
      rcases hop with rfl | rfl <;> simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> simp) (by decide) I₅ hσ₅) fun t₆ ⟨F₆, I₆, _, _⟩ sy₆ => ?_)
  have nW6 : ∀ {y}, PW ((List.flatMap PStep.ops [PStep.mul2 736 1024 832 784 1072 832]).map FOp.out) y →
      ¬ (832 ≤ y ∧ y < 880) ∧ ¬ (1408 ≤ y ∧ y < 1456) ∧ ¬ (2024 ≤ y ∧ y < 2032) ∧ ¬ (2608 ≤ y ∧ y < 2616) ∧
        ¬ (2224 ≤ y ∧ y < 2608) := by
    intro y h
    rcases h with h | ⟨o, ho, h⟩
    · unfold Tmp P1L P2L O1W CTR P2H at h; omega
    · simp only [List.flatMap_cons, List.flatMap_nil, PStep.ops, List.append_nil, List.map_cons, List.map_nil,
        FOp.out, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
  have W6 : ∀ {y}, PW ((List.flatMap PStep.ops [PStep.mul2 736 1024 832 784 1072 832]).map FOp.out) y → CW y :=
    fun h => PW_CW (by decide) h
  have hM₆ : ∀ x, ¬ CW (ofs base x) → t₆.mem x = s₀.mem x := fun x hx =>
    (F₆.mem x fun h => hx (W6 h)).trans (hM₅ x hx)
  have hs₆ := I₆.scr
  have h736 : tmv C 6 base t₆ 736 = tmv C 6 base t₅ 1024 * tmv C 6 base t₅ 832 := by
    have := I₆.val 736 (by decide); rw [hk.n6] at this; exact this
  have h784 : tmv C 6 base t₆ 784 = tmv C 6 base t₅ 1072 * tmv C 6 base t₅ 832 := by
    have := I₆.val 784 (by decide); rw [hk.n6] at this; exact this
  have hz₆ : wordsVal t₆.mem base 832 6 = rrP := by
    rw [wordsVal_fr F₆ (fun y h1 h2 h => (nW6 h).1 ⟨h1, h2⟩) (by omega)]; exact hz₅
  have hzz₆ : wordsVal t₆.mem base 1408 6 = rrP := by
    rw [wordsVal_fr F₆ (fun y h1 h2 h => (nW6 h).2.1 ⟨h1, h2⟩) (by omega)]; exact hzz₅
  rw [seqB]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (WP.vecKeep (by decide) (movRbx_ok t₆ (v := 63) (by decide))) fun t₇ ⟨⟨b₇, k₇⟩, _, _⟩ sy₇ => ?_
  have hs₇ := hs₆.of_keeps k₇ (by decide)
  have hbits₇ : ∀ q < 384, t₇.mem (off base (K.bits + q)) = if (planes B 4 (6 * 16)).testBit q then 1 else 0 :=
    fun q hq => by
      rw [hk.bits, k₇.2.1, hM₆ _ (by rw [ofs_off0 base (by omega)]; intro h; have := CW_iv h; omega)]
      exact hF.bits q hq
  refine WP.mono_syms (nextSel_ok K tsym (T := T) hs₇ (by unfold RBXW; omega) hF.tb hk.w (by rw [hk.bits]; omega) b₇
    (by decide) hbits₇ (by rw [hk.bits]; decide) (by rw [hk.bits]; decide)
    (by rw [sy₇, sy₆, sy₅, sy₄, sy₃, sy₂, sy₁, hsy]; exact hF.hT)) fun t₈ ⟨a₈, b₈, _, f₈, _⟩ sy₈ => ?_
  rw [hk.w] at a₈
  have hs₈ := f₈.scr hs₇ (by decide)
  have hM₈ : ∀ x, ¬ CW (ofs base x) → t₈.mem x = s₀.mem x := fun x hx => by
    rw [f₈.mem x fun h => hx (by rcases h with h | h
                                 · exact .inl (.inl (tmp_selW h))
                                 · exact .inr (.inr h)), k₇.2.1]
    exact hM₆ x hx
  have hidx' := hIdx_lt (planes B 4 (6 * 16)) 6 1 (63 - 1) 0
  rw [show 2 ^ (6 - 1) = 32 from rfl] at hidx'
  have hσ₈ := selOk_tbl (hF.tblAt hM₈ (by rw [f₈.rd, k₇.2.2.1, F₆.rd, F₅.rd, hF₀.rd])
    (by rw [f₈.wr, k₇.2.2.2, F₆.wr, F₅.wr, hF₀.wr])) hF.out (o := (63 - 1) % 16 * 3072) (n := 16)
    (by simp only [hlen_cols hF.hamb]; decide) (hF.far hM₈) a₈ rfl
  refine WP.mono_syms (selLoop_ok hs₈ (by unfold CTR; omega) hσ₈) fun t ⟨St, Ft, _, yt⟩ syt => ?_
  have SV := SelV.steps (m₀ := s₀.mem) (B := T + BitVec.ofNat 64 ((63 - 1) % 16 * 3072))
    (i := hIdx (planes B 4 (6 * 16)) 6 1 (63 - 1) 0 + 1) (ini := fun _ _ => 0) (by omega) 16 (selV0 _ _ _ (fun _ => 0))
    (by decide)
  rw [Nat.zero_add] at SV
  have F₈ : Fr pClob base CW t₆ t₈ := ((Fr.of_keeps k₇).mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide)
    (fun _ h => h)).trans (f₈.mono (fun r hr => by revert r; decide) fun y h => by
      rcases h with h | h
      · exact .inl (.inl (tmp_selW h))
      · exact .inr (.inr h))
  have Fall : Fr pClob base CW s₀ t := (((hF₀.trans (F₅.mono (fun r h => h) fun _ h => Wst_CW h)).trans
    (F₆.mono (fun r h => h) fun _ h => W6 h)).trans F₈).trans
    (Ft.mono (fun r hr => by revert r; decide) fun y h => .inl (.inl (tmp_selW h)))
  -- `t₆` to `t` keeps `A`, `ZZZ` and `RSIW`.
  have F6t : Fr pClob base (fun y => selW y ∨ (RBXW ≤ y ∧ y < RBXW + 8)) t₆ t :=
    (((Fr.of_keeps (W := fun _ => False) (base := base) k₇).mono (fun r hr => by rw [List.mem_singleton.mp hr]; decide)
      (fun _ h => h.elim)).trans
      (f₈.mono (fun r hr => by revert r; decide) fun _ h => h)).trans
    (Ft.mono (fun r hr => by revert r; decide) fun _ h => .inl h)
  have k6t : ∀ x ∈ [736, 784, 832, 1408], wordsVal t.mem base x 6 = wordsVal t₆.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wordsVal_fr F6t (fun y h1 h2 h => by unfold selW COLP CTR RBXW at h; omega) (by omega)
  have ht6 : ∀ x ∈ [736, 784, 832, 1408], tmv C 6 base t x = tmv C 6 base t₆ x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [k6t x hx]
  have hρ := rr_rho hp hF.unit (C := C)
  refine ⟨⟨Ft.scr hs₈ (by decide), Fall.gpr, ?_, Fall.mem, Fall.rd, Fall.wr,
    by rw [syt, sy₈, sy₇, sy₆, sy₅, sy₄, sy₃, sy₂, sy₁, hsy], fun x hx => ?_, fun _ => ?_, fun q hq l hl => ?_⟩,
    by rw [Ft.gpr _ (by decide), b₈]⟩
  · rw [Ft.word (fun i hi h => by unfold selW COLP CTR RSIW at h; omega) (by decide),
      f₈.word (fun i hi h => by rcases h with h | h <;> (try unfold selW COLP CTR at h) <;> unfold RSIW RBXW at * <;> omega)
        (by decide),
      show word t₇.mem base RSIW = word t₆.mem base RSIW by rw [k₇.2.1],
      F₆.word (fun i hi h => (nW6 h).2.2.2.1 (by unfold RSIW; omega)) (by decide),
      F₅.word (fun i hi h => by unfold Wst selW COLP CTR RSIW at h; omega) (by decide)]
    exact hrsi
  · rw [k6t x hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have := I₆.lt 736 (by decide); rwa [hk.n6] at this
    · have := I₆.lt 784 (by decide); rwa [hk.n6] at this
    · rw [hz₆]; exact hrr
    · rw [hzz₆]; exact hrr
  · rw [ht6 _ (by simp), ht6 _ (by simp), ht6 _ (by simp), ht6 _ (by simp), h736, h784, zAt63]
    have e832 : tmv C 6 base t₆ 832 * ρP C = 1 := by
      show toM _ _ _ * _ = _; rw [hz₆]; exact hρ
    have e1408 : tmv C 6 base t₆ 1408 * ρP C = 1 := by
      show toM _ _ _ * _ = _; rw [hzz₆]; exact hρ
    have e5 : ∀ v : Nat, toM C.p (2 ^ (64 * 6)) v * tmv C 6 base t₅ 832 = Fin.ofNat C.p v := fun v => by
      show Fin.ofNat C.p v * ρP C * toM _ _ _ = _
      rw [hz₅]
      show Fin.ofNat C.p v * rinv C.p (2 ^ (64 * 6)) * (Fin.ofNat C.p rrP * rinv C.p (2 ^ (64 * 6))) = _
      have hρ' : Fin.ofNat C.p rrP * rinv C.p (2 ^ (64 * 6)) * rinv C.p (2 ^ (64 * 6)) = 1 := hρ
      revert hρ'
      generalize rinv C.p (2 ^ (64 * 6)) = ρ
      generalize Fin.ofNat C.p rrP = r
      generalize Fin.ofNat C.p v = w
      intro hρ'
      exact cancel_rho w r ρ hρ'
    rw [e832, e1408, show tmv C 6 base t₅ 1024 = toM C.p (2 ^ (64 * 6)) (wordsVal t₅.mem base 1024 6) from rfl,
      show tmv C 6 base t₅ 1072 = toM C.p (2 ^ (64 * 6)) (wordsVal t₅.mem base 1072 6) from rfl, e5, e5, hx₅, hy₅, v₂,
      y₁]
    have hR := entry_rep hF.law (hRows_of_hamb hF.hamb) (fun c hc m hm => (hF.hamb.lt c hc m hm).2) (B := B)
      (j := 63) (by decide)
    exact InvZ.of_rep1 hR
  · rw [St.at_.acc q hq]
    show _ = accW s₀.mem (T + BitVec.ofNat 64 ((63 - 1) % 16 * 3072)) (hIdx (planes B 4 (6 * 16)) 6 1 (63 - 1) 0 + 1)
      (fun _ _ => 0) 16 q l
    exact SV.acc q hq l hl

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

/-- What the comb's result needs: the registers but `powClob` (`rsi` back), the memory but `CW`, `p`, `A`
below `p`, and `A = [hHi 0]P` in projective coordinates where `g` holds. -/
structure CPost (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B : Nat) (s₀ t : State) (g : Prop) :
    Prop where
  keep : KeepRegs (powClob 6) s₀ t
  mem : ∀ x, ¬ CW (ofs base x) → t.mem x = s₀.mem x
  mod : ModOkW K.M size C.p t.mem base
  lt : ∀ x ∈ [736, 784, 832], wordsVal t.mem base x 6 < C.p
  rep : g → Rep C (tmv C 6 base t 736) (tmv C 6 base t 784) (tmv C 6 base t 832) (zmul (hHi B 6 4 16 0) P)
  syms : t.syms = s₀.syms

theorem pClob_sub : ∀ r ∈ pClob, r ∈ powClob 6 ∨ r = .rsi := by decide

theorem pClob_powClob (r : Reg) (hr : r ∉ powClob 6) (hs : r ≠ .rsi) : r ∉ pClob := fun h =>
  (pClob_sub r h).elim hr hs

/-- The end: `ZZ`, `ZZZ` unscaled, `A` in projective coordinates, `Y` one where `Z = 0`, `rsi` back. -/
theorem postP_ok (hk : PK K oneS) (hF : CFix K tsym C P base size B T tbl s₀) [NeZero C.p] {g : Prop} {s : State}
    (hI : CInv K C P base size B T s₀ s g (zAtT B 6 4 16 0) 0) :
    WP isa (.seq (.block (oneZero K tsym)) (.seq (pprog K.M [.mul2 K.A.z K.A.z K.E.y K.S.t5 K.S.t5 K.E.y,
        .mul2 K.A.x K.A.x K.S.t5 K.A.y K.A.y K.A.z, .mul2 K.A.z K.A.z K.S.t5 K.E.z K.zero K.zero]).inline
      (.block (K.outFix ++ ([.mov .rsi (.mem (sc RSIW))] : List Instr))))) s fun t => CPost K C P base size B s₀ t g := by
  have hn := hI.scr.nowrap
  have hsz4 := hF.ctx.sz
  have hp := hF.hp
  have hRS := hF.sz
  have hA := hk.A
  have hE := hk.E
  rw [oneZero, hk.E, hk.A, hk.t5, hk.zero]
  dsimp only
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (setConst_ok hI.scr (n := 6) (o := 1072) (x := 1) (by omega) (by decide))
    fun t₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_
  have hs₁ : Scr t₁ base size := ⟨(k₁.gpr _ (by decide)).trans hI.scr.rdi, k₁.wr ▸ hI.scr.wr, hn⟩
  refine WP.mono_syms (zeroSel_ok tsym hs₁ (by unfold CTR; omega) (T := T)
    (by rw [sy₁, hI.syms]; exact hF.hT)) fun t₂ ⟨a₂, f₂, _, y₂⟩ sy₂ => ?_
  have F₂ : Fr pClob base (fun y => (1072 ≤ y ∧ y < 1120) ∨ selW y) s t₂ :=
    (⟨fun r hr => k₁.gpr r (notIn (by decide) hr), fun x hx => O₁ x (by
      rcases Nat.lt_or_ge (ofs base x) 1072 with h | h
      · exact .inl h
      · right; by_contra hc; exact hx (.inl ⟨h, by omega⟩)), k₁.rd, k₁.wr⟩ :
        Fr pClob base (fun y => (1072 ≤ y ∧ y < 1120) ∨ selW y) s t₁).trans
      (f₂.mono (fun r hr => by revert r; decide) fun y h => .inr h)
  have W2 : ∀ y, ((1072 ≤ y ∧ y < 1120) ∨ selW y) → CW y := fun y h => by
    rcases h with h | h
    · exact .inl (.inr ⟨1072, by simp [cWr], h⟩)
    · exact .inl (.inl (tmp_selW h))
  have hM₂ : ∀ x, ¬ CW (ofs base x) → t₂.mem x = s₀.mem x := fun x hx =>
    (F₂.mem x fun h => hx (W2 _ h)).trans (hI.mem x hx)
  have hA2 : ∀ x ∈ [736, 784, 832, 1408], wordsVal t₂.mem base x 6 = wordsVal s.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wordsVal_fr F₂ (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega)
  have h12 : wordsVal t₂.mem base 1072 6 = 1 := by
    rw [wordsVal_fr f₂ (fun y h1 h2 h => by unfold selW COLP CTR at h; omega) (by omega)]; exact e₁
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
      · rw [h12, hp]; decide
      · rw [hz2, hp]; decide
  have hσ₂ := selOk_tbl (hF.tblAt hM₂ (F₂.rd.trans hI.rd) (F₂.wr.trans hI.wr)) hF.out (o := 0) (n := 0 + 9)
    (by simp only [hlen_cols hF.hamb]; decide) (hF.far hM₂) a₂ (by simp [sel0])
  refine WP.seq (WP.mono_syms (psteps_ok hF.ctx hp hF.unit endL (by decide)
    (fun st hst op hop x hx => by
      simp only [endL, List.mem_cons, List.not_mem_nil, or_false] at hst
      unfold cSl
      rcases hst with rfl | rfl | rfl <;>
      simp only [PStep.ops, List.mem_cons, List.not_mem_nil, or_false] at hop <;>
      rcases hop with rfl | rfl <;> simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> simp) (by decide) I₂ hσ₂) fun t₃ ⟨F₃, I₃, _, _⟩ sy₃ => ?_)
  have W3 : ∀ {y}, PW ((endL.flatMap PStep.ops).map FOp.out) y → CW y := fun h => PW_CW (by decide) h
  have nW3 : ∀ {y}, PW ((endL.flatMap PStep.ops).map FOp.out) y → ¬ (2608 ≤ y ∧ y < 2616) := by
    intro y h
    rcases h with h | ⟨o, ho, h⟩
    · unfold Tmp P1L P2L O1W CTR P2H at h; omega
    · simp only [endL, List.flatMap_cons, List.flatMap_nil, PStep.ops, List.append_nil, List.cons_append,
        List.nil_append, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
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
  rw [WP.block_append_iff]
  refine WP.mono_syms (outFix_ok K hs₃ (by rw [hk.n6]; decide) hone (by rw [hk.n6, hA]; dsimp only; omega)
      (by rw [hk.n6, hA]; dsimp only; omega) (by rw [hk.n6, hk.zero]; omega) (by rw [hk.n6, hA, hk.zero]; decide)
      (by rw [hk.n6, hk.zero]; exact hz3))
    fun t₄ ⟨ey₄, k₄, O₄⟩ sy₄ => ?_
  rw [hk.n6, hA] at ey₄ O₄
  dsimp only at ey₄ O₄
  have hs₄ : Scr t₄ base size := ⟨(k₄.gpr _ (by decide)).trans hs₃.rdi, k₄.wr ▸ hs₃.wr, hn⟩
  refine WP.mono_syms (movW_ok hs₄ .rsi (d := RSIW) (by omega)) fun t₅ ⟨r₅, _, k₅⟩ sy₅ => ?_
  have hm₅ : t₅.mem = t₄.mem := k₅.2.1
  have hrsi : word t₄.mem base RSIW = s₀.gpr .rsi := by
    rw [O₄.word (by unfold RSIW; omega) (by decide),
      F₃.word (fun i hi h => nW3 h (by unfold RSIW; omega)) (by decide),
      F₂.word (fun i hi h => by unfold selW COLP CTR RSIW at *; omega) (by decide)]
    exact hI.rsi
  have hx4 : wordsVal t₄.mem base 736 6 = wordsVal t₃.mem base 736 6 := O₄.wordsVal (by omega) (by omega)
  have hz4 : wordsVal t₄.mem base 832 6 = wordsVal t₃.mem base 832 6 := O₄.wordsVal (by omega) (by omega)
  have hM₄ : ∀ x, ¬ CW (ofs base x) → t₄.mem x = s₀.mem x := fun x hx => by
    rw [O₄ x (by
      rcases Nat.lt_or_ge (ofs base x) 784 with h | h
      · exact .inl h
      · right; by_contra hc; exact hx (.inl (.inr ⟨784, by simp [cWr], h, by omega⟩)))]
    exact hM₃ x hx
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, fun x hx => ?_, by rw [hm₅]; exact hF.modAt hk hM₄, fun x hx => ?_, fun hg => ?_,
    by rw [sy₅, sy₄, sy₃, sy₂, sy₁, hI.syms]⟩
  · by_cases hrs : r = .rsi
    · subst hrs; rw [r₅, hrsi]
    · have hp' := pClob_powClob r hr hrs
      rw [k₅.1 r (by simp [hrs]), k₄.gpr r (notIn (by decide) hp'), F₃.gpr r hp', F₂.gpr r hp', hI.gpr r hp']
  · rw [k₅.2.2.1, k₄.rd, F₃.rd, F₂.rd, hI.rd]
  · rw [k₅.2.2.2, k₄.wr, F₃.wr, F₂.wr, hI.wr]
  · rw [hm₅]; exact hM₄ x hx
  · rw [hm₅]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hx4]; exact hl3 _ (by simp)
    · rw [ey₄]; split
      · exact hF.one_lt
      · exact hl3 _ (by simp)
    · rw [hz4]; exact hl3 _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal t₅.mem base x 6 = wordsVal t₃.mem base y 6 →
        tmv C 6 base t₅ x = tmv C 6 base t₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    have hy5 : tmv C 6 base t₅ 784 = if tmv C 6 base t₃ 832 = 0 then 1 else tmv C 6 base t₃ 784 := by
      show toM _ _ _ = _
      rw [hm₅, ey₄]
      by_cases h : wordsVal t₃.mem base 832 6 = 0
      · have h' : tmv C 6 base t₃ 832 = 0 := by show toM _ _ _ = 0; rw [h]; exact toM_zero _ _
        simp only [h, h', ↓reduceIte]; exact hF.one
      · have h' : tmv C 6 base t₃ 832 ≠ 0 := fun h0 => h ((toM_eq_zero_iff hF.unit (hl3 _ (by simp))).mp h0)
        simp only [h, h', ↓reduceIte]
    rw [e (x := 736) (y := 736) (by rw [hm₅, hx4]), e (x := 832) (y := 832) (by rw [hm₅, hz4]), hy5, hv3 _ (by simp), hv3 _ (by simp), hv3 _ (by simp)]
    have hrun := endL_run (tmv C 6 base t₂)
    have k1 := congrArg Prod.fst hrun
    have k2 := congrArg (fun q => q.2.1) hrun
    have k3 := congrArg (fun q => q.2.2) hrun
    dsimp only at k1 k2 k3
    rw [k1, k2, k3]
    have e1 : tmv C 6 base t₂ 1072 = ρP C := by
      show toM _ _ _ = _; rw [h12]; show Fin.ofNat C.p 1 * _ = _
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
  show WP isa (.seq (.block _) (.seq selLoop (.seq (.block _) (.seq (.block _) (.seq (.block _)
    (.seq (pprog K.M _).inline (.seq (.block _) (.seq (.block _)
    (.seq selLoop (.seq (.loop (stepP K tsym oneS).inline .ne) (.seq (.block _) (.seq (pprog K.M _).inline
    (.block _))))))))))))) s₀ _
  have hA := preA_ok hk hF hs
  rw [WP.seq_iff] at hA
  rw [WP.seq_iff]
  refine WP.mono hA fun a ha => ?_
  rw [WP.seq_iff]
  refine WP.mono ha fun a ⟨hs', hb, hrsi, hF₀, hsy, hacc⟩ => ?_
  have hB := preB_ok hk hF (g := g) hs' hb hrsi hF₀ hsy hacc
  refine WP.seq_iff.mpr (WP.mono (WP.seq_iff.mp hB) fun _ h => ?_)
  refine WP.seq_iff.mpr (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
  refine WP.seq_iff.mpr (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
  refine WP.seq_iff.mpr (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
  refine WP.seq_iff.mpr (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
  refine WP.seq_iff.mpr (WP.mono (WP.seq_iff.mp h) fun _ h => ?_)
  refine WP.seq_iff.mpr (WP.mono h fun _ ⟨hI, hb'⟩ => ?_)
  refine WP.seq_iff.mpr (WP.mono (loopP_ok hk hF hsafe hI hb') fun _ hI' => ?_)
  have hP := postP_ok hk hF hI'
  refine WP.seq_iff.mpr (WP.mono (WP.seq_iff.mp hP) fun _ h => ?_)
  exact h

end

end VG.Proof.P384.X86_64.Pairs
