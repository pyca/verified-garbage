module

-- separate module: the selection from the column-stored tables, a leaf of the comb's point, whose proof need not rebuild with the comb's

public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4Avx2
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Fe48.X86_64.Comb
import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint

/-!
# P-384 on x86-64 with AVX2: the entry of a table stored by columns (`t4Sel`)

Comb `c`'s table is 12 columns of 32 quadwords, entry `e`'s word `j` at `256 j + 8 e`. With `r8 = a = e + 1`,
everything is a doubleword's (`dw`, doubleword `D < 8` of a register): mask `g` has doubleword `D` all ones iff
`a = 4 g + D / 2 + 1`; accumulator `j` after the groups `g' < g` has in doubleword `D` the doubleword `D mod 2` of
column `j`'s word `e` iff `e < 4 g` and `e mod 4 = D / 2`, else zero; `vpermd` by `2 (e mod 4) + D mod 2` puts that word
in every quadword; and the blends and the store put column `4 b + k`'s word in word `4 b + k` at `EN`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Avx2.SelT4

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384.Avx2 (yr bin)
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb4 (t4Pre t4Mask t4Idx t4Grp t4Blk t4Sel EN)

/-- Doubleword `D < 8` of a 256-bit register. -/
def dw (s : State) (r : XReg) (D : Nat) : BitVec 32 := dword (s.lane r (D / 4)) (D % 4)

/-- All ones or none. -/
def ones (b : Bool) : BitVec 32 := if b then 0xFFFFFFFF else 0

theorem dw_setV256 (s : State) (d r : XReg) (lo hi : BitVec 128) (D : Nat) :
    dw (s.setV .l256 d lo hi) r D = if r = d then dword (if D / 4 = 0 then lo else hi) (D % 4) else dw s r D := by
  unfold dw
  rw [State.lane_setV256]
  by_cases h : r = d <;> simp [h]

theorem dw_vbin256 (op : VBinOp) (d a b : XReg) (s : State) (r : XReg) (D : Nat) :
    dw ((VOp.vbin op .l256 d a b).exec s) r D =
      if r = d then dword (op.sse.eval (s.lane a (D / 4)) (s.lane b (D / 4))) (D % 4) else dw s r D := by
  unfold dw
  rw [lane_vbin256]
  by_cases h : r = d <;> simp [h]

theorem dword_pand (a b : BitVec 128) (i : Nat) :
    dword (XBinOp.eval .pand a b) i = dword a i &&& dword b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [XBinOp.eval, dword, hj]

theorem dword_pcmpeqd (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .pcmpeqd a b) i = ones (decide (dword a i = dword b i)) := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp only [XBinOp.eval, dword_ofDwords_0, dword_ofDwords_1,
    dword_ofDwords_2, dword_ofDwords_3, ones] <;> split <;> simp_all

theorem ones_and (b : Bool) (x : BitVec 32) : ones b &&& x = if b then x else 0 := by
  cases b
  · simp [ones]
  · simp only [ones, ↓reduceIte]; exact BitVec.allOnes_and (x := x)

theorem ones_andP (c : Prop) [Decidable c] (x : BitVec 32) : ones (decide c) &&& x = if c then x else 0 := by
  by_cases h : c
  · rw [ifT h, ones_and, decide_eq_true h, ifT rfl]
  · rw [ifF h, ones_and, decide_eq_false h]; rfl

theorem zor (x : BitVec 32) : 0 ||| x = x := by simp
theorem orz (x : BitVec 32) : x ||| 0 = x := by simp

theorem ofNat32_inj {a m : Nat} (ha : a < 2 ^ 32) (hm : m < 2 ^ 32) :
    (BitVec.ofNat 32 m = BitVec.ofNat 32 a) ↔ a = m := by
  have := ofNat32_eq ha hm
  simp only [decide_eq_decide] at this
  exact this

theorem yr12 : yr 12 = .xmm12 := rfl
theorem yr13 : yr 13 = .xmm13 := rfl
theorem yr14 : yr 14 = .xmm14 := rfl

/-! ## The masks -/

/-- The masks `g < n`, the counter `ymm14`, the magnitude `ymm13` and the step `ymm12`. -/
structure Masks (a n : Nat) (s t : State) : Prop where
  m : ∀ g < n, ∀ D < 8, dw t (yr g) D = ones (decide (a = 4 * g + D / 2 + 1))
  c : ∀ D < 8, dw t .xmm14 D = BitVec.ofNat 32 (4 * n + D / 2 + 1)
  a : ∀ D < 8, dw t .xmm13 D = BitVec.ofNat 32 a
  four : ∀ D < 8, dw t .xmm12 D = BitVec.ofNat 32 4
  keep : YKeep [] (fun r => r = .xmm14 ∨ ∃ g < n, r = yr g) s t

theorem yr_lt : ∀ g < 8, yr g ≠ .xmm12 ∧ yr g ≠ .xmm13 ∧ yr g ≠ .xmm14 ∧ ∀ g' < 8, yr g = yr g' → g = g' := by decide

theorem masks_ok {a : Nat} (ha : a < 2 ^ 31) : ∀ n ≤ 8, ∀ s : State,
    (∀ D < 8, dw s .xmm14 D = BitVec.ofNat 32 (D / 2 + 1)) → (∀ D < 8, dw s .xmm13 D = BitVec.ofNat 32 a) →
    (∀ D < 8, dw s .xmm12 D = BitVec.ofNat 32 4) →
    WP isa (.block ((List.range n).flatMap t4Mask)) s (Masks a n s)
  | 0, _, s, h14, h13, h12 => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun D hD => by rw [h14 D hD, Nat.mul_zero, Nat.zero_add],
      h13, h12, YKeep.refl _ _ _⟩
  | n + 1, hn, s, h14, h13, h12 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (masks_ok ha n (by omega) s h14 h13 h12) fun s₁ M => ?_
    obtain ⟨n12, n13, n14, ninj⟩ := yr_lt n (by omega)
    apply WP.of_runBlock
    simp only [t4Mask, bin, yr12, yr13, yr14, runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
    refine ⟨fun g hg D hD => ?_, fun D hD => ?_, fun D hD => ?_, fun D hD => ?_, ?_⟩
    · rw [dw_vbin256, ifF (yr_lt g (by omega)).2.2.1, dw_vbin256]
      by_cases hgn : g = n
      · subst hgn
        rw [ifT rfl]
        simp only [reduceVBinOpSse]
        rw [dword_pcmpeqd _ _ (Nat.mod_lt _ (by decide))]
        have c := M.c D hD
        have a' := M.a D hD
        unfold dw at c a'
        rw [c, a']
        exact congrArg _ (decide_eq_decide.mpr (ofNat32_inj (by omega) (by omega)))
      · rw [ifF fun h => hgn (ninj g (by omega) h.symm).symm]
        exact M.m g (by omega) D hD
    · rw [dw_vbin256, ifT rfl]
      simp only [reduceVBinOpSse]
      rw [dword_paddd _ _ (Nat.mod_lt _ (by decide)), lane_vbin256, lane_vbin256, ifF n14.symm, ifF n12.symm]
      have c := M.c D hD
      have f := M.four D hD
      unfold dw at c f
      rw [c, f, ← BitVec.ofNat_add]
      exact congrArg _ (by omega)
    · rw [dw_vbin256, ifF (by decide), dw_vbin256, ifF n13.symm]; exact M.a D hD
    · rw [dw_vbin256, ifF (by decide), dw_vbin256, ifF n12.symm]; exact M.four D hD
    · refine (M.keep.mono (fun _ h => h) fun r h => ?_).trans ⟨fun _ _ => rfl, rfl, rfl, rfl, fun r hr l => ?_⟩
      · rcases h with h | ⟨g, hg, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g, by omega, h⟩
      · simp only [not_or, not_exists, not_and] at hr
        rw [lane_vbin256, ifF hr.1, lane_vbin256, ifF fun h => hr.2 n (by omega) h]

/-! ## The groups -/

/-- Doubleword `D` of column `j` of block `b`'s word of entry `a - 1`. -/
def W (m : Mem) (X : Addr) (a b j D : Nat) : BitVec 32 :=
  m.readW (X + BitVec.ofNat 64 (1024 * b + 256 * j + 8 * (a - 1) + 4 * (D % 2))) 32

/-- Accumulator `j` after the groups `g' < g` of block `b`. -/
def accV (m : Mem) (X : Addr) (a b g j D : Nat) : BitVec 32 :=
  if a - 1 < 4 * g ∧ (a - 1) % 4 = D / 2 then W m X a b j D else 0

theorem dw_vbinLoad (op : VBinOp) (d a r : XReg) (s : State) (v : BitVec 256) {D : Nat} (hD : D < 8) :
    dw (s.setV .l256 d (op.sse.eval (s.lane a 0) (v.extractLsb' 0 128)) (op.sse.eval (s.lane a 1) (v.extractLsb' 128 128))) r D =
      if r = d then dword (op.sse.eval (s.lane a (D / 4)) (if D / 4 = 0 then v.extractLsb' 0 128 else v.extractLsb' 128 128)) (D % 4)
      else dw s r D := by
  rw [dw_setV256]
  by_cases h : D / 4 = 0
  · simp [h]
  · rw [show D / 4 = 1 by omega]; simp

/-- The masked doubleword of a load: entry `4 g + D / 2` if it is `a - 1`. -/
theorem masked {m : Mem} {X : Addr} {a b g j D : Nat} {M : BitVec 32} (ha : 1 ≤ a) (hD : D < 8) (hm : ones (decide (a = 4 * g + D / 2 + 1)) = M) :
    M &&& dword (if D / 4 = 0 then (m.readW (X + BitVec.ofNat 64 (1024 * b + 256 * j + 32 * g)) 256).extractLsb' 0 128
      else (m.readW (X + BitVec.ofNat 64 (1024 * b + 256 * j + 32 * g)) 256).extractLsb' 128 128) (D % 4) =
      if a = 4 * g + D / 2 + 1 then W m X a b j D else 0 := by
  rw [← hm, ones_andP, dword_load256 _ _ (Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by omega)) (Nat.mod_lt _ (by decide)),
    Offset.add_add]
  by_cases h : a = 4 * g + D / 2 + 1
  · rw [ifT h, ifT h, W]
    exact congrArg (fun x => m.readW (X + BitVec.ofNat 64 x) 32) (by omega)
  · rw [ifF h, ifF h]

theorem accV_zero (m : Mem) (X : Addr) (a b j D : Nat) (ha : 1 ≤ a) (hD : D < 8) :
    (if a = 4 * 0 + D / 2 + 1 then W m X a b j D else 0) = accV m X a b 1 j D := by
  unfold accV
  by_cases h : a = 4 * 0 + D / 2 + 1
  · rw [ifT h, ifT ⟨by omega, by omega⟩]
  · rw [ifF h, ifF fun ⟨h1, h2⟩ => h (by omega)]

theorem accV_succ (m : Mem) (X : Addr) (a b g j D : Nat) (ha : 1 ≤ a) (hD : D < 8) :
    accV m X a b g j D ||| (if a = 4 * g + D / 2 + 1 then W m X a b j D else 0) = accV m X a b (g + 1) j D := by
  unfold accV
  by_cases h : a = 4 * g + D / 2 + 1
  · rw [ifT h, ifF fun ⟨h1, _⟩ => by omega, ifT ⟨by omega, by omega⟩, zor]
  · rw [ifF h, orz]
    by_cases h2 : a - 1 < 4 * g ∧ (a - 1) % 4 = D / 2
    · rw [ifT h2, ifT ⟨by omega, h2.2⟩]
    · rw [ifF h2, ifF fun ⟨h3, h4⟩ => h2 ⟨by omega, h4⟩]

theorem yr8 : ∀ j < 4, yr (8 + j) ≠ yr 12 ∧ (∀ g < 8, yr (8 + j) ≠ yr g) ∧ ∀ j' < 4, yr (8 + j) = yr (8 + j') → j = j' := by decide

theorem yr0 : yr 0 = .xmm0 := rfl

/-- The masks, and the table at `rdx = X`. -/
structure GrpIn (X : Addr) (a : Nat) (s : State) : Prop where
  x : s.gpr .rdx = X
  reg : InRegions (s.rd ++ s.wr) X 3072
  m : ∀ g < 8, ∀ D < 8, dw s (yr g) D = ones (decide (a = 4 * g + D / 2 + 1))

theorem GrpIn.keep {X : Addr} {a : Nat} {s t : State} {xs : XReg → Prop} (h : GrpIn X a s) (k : YKeep [] xs s t)
    (hx : ∀ g < 8, ¬ xs (yr g)) : GrpIn X a t :=
  ⟨by rw [k.gpr _ List.not_mem_nil]; exact h.x, by rw [k.rd, k.wr]; exact h.reg, fun g hg D hD => by
    unfold dw; rw [k.lane _ (hx g hg)]; exact h.m g hg D hD⟩

/-- The first group of block `b`: the masked loads into the accumulators `j < k`. -/
theorem grp0_ok {X : Addr} {a b : Nat} (ha1 : 1 ≤ a) (hb : b < 3) : ∀ k ≤ 4, ∀ s : State, GrpIn X a s →
    WP isa (.block ((List.range k).flatMap fun j => [.vbinLoad .vpand .l256 (yr (8 + j)) (yr 0) (tblAt (1024 * b + 256 * j))])) s
      fun t => (∀ j < k, ∀ D < 8, dw t (yr (8 + j)) D = accV s.mem X a b 1 j D) ∧
        YKeep [] (fun r => ∃ j < k, r = yr (8 + j)) s t
  | 0, _, s, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), YKeep.refl _ _ _⟩
  | k + 1, hk, s, hI => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (grp0_ok ha1 hb k (by omega) s hI) fun s₁ ⟨A, K⟩ => ?_
    have hI₁ := hI.keep K fun g hg ⟨j, hj, h⟩ => (yr8 j (by omega)).2.1 g hg h.symm
    obtain ⟨n12, ng, ninj⟩ := yr8 k (by omega)
    have hr : InRegions (s₁.rd ++ s₁.wr) (X + BitVec.ofNat 64 (1024 * b + 256 * k)) 32 :=
      VG.Proof.Fe48.X86_64.Comb.sub_in hI₁.reg (by omega)
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, ea_tblAt, hI₁.x, State.load256, hr, ite_true,
      Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨fun j hj D hD => ?_, (K.mono (fun _ h => h) fun r ⟨j, hj, h⟩ => ⟨j, by omega, h⟩).trans
      ⟨fun _ _ => rfl, rfl, rfl, rfl, fun r hr l => ?_⟩⟩
    · rw [dw_vbinLoad _ _ _ _ _ _ hD]
      by_cases hjk : j = k
      · subst hjk
        rw [ifT rfl]
        simp only [reduceVBinOpSse]
        rw [dword_pand]
        have hm := hI₁.m 0 (by decide) D hD
        unfold dw at hm
        rw [K.mem]
        have := masked (m := s.mem) (X := X) (a := a) (b := b) (g := 0) (j := j) ha1 hD hm.symm
        rw [Nat.mul_zero, Nat.add_zero] at this
        rw [this, ← accV_zero _ _ _ _ _ _ ha1 hD]
      · rw [ifF fun h => hjk (ninj j (by omega) h.symm).symm]
        exact A j (by omega) D hD
    · rw [State.lane_setV256, ifF fun h => hr ⟨k, by omega, h⟩]

/-- Group `g ≥ 1` of block `b`, for the accumulators `j < k`. -/
theorem grpS_ok {X : Addr} {a b g : Nat} (ha1 : 1 ≤ a) (hb : b < 3) (hg1 : 1 ≤ g) (hg : g < 8) : ∀ k ≤ 4, ∀ s : State, GrpIn X a s →
    (∀ j < 4, ∀ D < 8, dw s (yr (8 + j)) D = accV s.mem X a b g j D) →
    WP isa (.block ((List.range k).flatMap fun j =>
      [.vbinLoad .vpand .l256 (yr 12) (yr g) (tblAt (1024 * b + 256 * j + 32 * g)), bin .vpor (8 + j) (8 + j) 12])) s
      fun t => (∀ j < 4, ∀ D < 8, dw t (yr (8 + j)) D = if j < k then accV s.mem X a b (g + 1) j D else accV s.mem X a b g j D) ∧
        YKeep [] (fun r => r = yr 12 ∨ ∃ j < k, r = yr (8 + j)) s t
  | 0, _, s, _, hA => WP.block_nil ⟨fun j hj D hD => by rw [ifF (Nat.not_lt_zero _)]; exact hA j hj D hD, YKeep.refl _ _ _⟩
  | k + 1, hk, s, hI, hA => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (grpS_ok ha1 hb hg1 hg k (by omega) s hI hA) fun s₁ ⟨A, K⟩ => ?_
    have hI₁ := hI.keep K fun g' hg' h => by
      rcases h with h | ⟨j, hj, h⟩
      · exact (yr_lt g' hg').1 (h.trans yr12)
      · exact (yr8 j (by omega)).2.1 g' hg' h.symm
    obtain ⟨n12, ng, ninj⟩ := yr8 k (by omega)
    have hr : InRegions (s₁.rd ++ s₁.wr) (X + BitVec.ofNat 64 (1024 * b + 256 * k + 32 * g)) 32 :=
      VG.Proof.Fe48.X86_64.Comb.sub_in hI₁.reg (by omega)
    have g12 : yr g ≠ yr 12 := by rw [yr12]; exact (yr_lt g hg).1
    apply WP.of_runBlock
    simp only [bin, runBlock_cons, runStep_some, runBlock_nil, exec, ea_tblAt, hI₁.x, State.load256, hr, ite_true,
      Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨fun j hj D hD => ?_, (K.mono (fun _ h => h) fun r h => ?_).trans ⟨fun _ _ => rfl, rfl, rfl, rfl, fun r hr l => ?_⟩⟩
    · rw [dw_vbin256]
      by_cases hjk : j = k
      · subst hjk
        rw [ifT rfl, ifT (by omega)]
        simp only [reduceVBinOpSse]
        rw [dword_por, State.lane_setV256, ifF n12, State.lane_setV256, ifT rfl]
        have a0 := A j hj D hD
        rw [ifF (by omega)] at a0
        unfold dw at a0
        rw [a0, K.mem]
        have e : dword (if D / 4 = 0 then XBinOp.pand.eval (s₁.lane (yr g) 0) ((s.mem.readW (X + BitVec.ofNat 64 (1024 * b + 256 * j + 32 * g)) 256).extractLsb' 0 128)
            else XBinOp.pand.eval (s₁.lane (yr g) 1) ((s.mem.readW (X + BitVec.ofNat 64 (1024 * b + 256 * j + 32 * g)) 256).extractLsb' 128 128)) (D % 4) =
            dw s₁ (yr g) D &&& dword (if D / 4 = 0 then (s.mem.readW (X + BitVec.ofNat 64 (1024 * b + 256 * j + 32 * g)) 256).extractLsb' 0 128
              else (s.mem.readW (X + BitVec.ofNat 64 (1024 * b + 256 * j + 32 * g)) 256).extractLsb' 128 128) (D % 4) := by
          unfold dw
          by_cases h : D / 4 = 0
          · simp only [h, ↓reduceIte, dword_pand]
          · rw [show D / 4 = 1 by omega]; simp only [Nat.one_ne_zero, ↓reduceIte, dword_pand]
        rw [e, masked (m := s.mem) ha1 hD (hI₁.m g hg D hD).symm, accV_succ _ _ _ _ _ _ _ ha1 hD]
      · rw [ifF fun h => hjk (ninj j (by omega) h.symm).symm]
        have a0 := A j hj D hD
        unfold dw at a0 ⊢
        rw [State.lane_setV256, ifF fun h => (yr8 j hj).1 h, a0]
        by_cases h : j < k
        · rw [ifT h, ifT (by omega)]
        · rw [ifF h, ifF (by omega)]
    · rcases h with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩
    · simp only [not_or, not_exists, not_and] at hr
      rw [lane_vbin256, ifF fun h => hr.2 k (by omega) h, State.lane_setV256, ifF hr.1]

/-! ## The broadcasts and the blends -/

theorem cases8 {D : Nat} (hD : D < 8) : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 := by omega

theorem ext_app_l {m n : Nat} (x : BitVec n) (y : BitVec m) {o : Nat} (h : o + 32 ≤ m) :
    (x ++ y).extractLsb' o 32 = y.extractLsb' o 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
  rw [BitVec.getLsbD_append, ite_eq_left (by omega)]

theorem ext_app_r {m n : Nat} (x : BitVec n) (y : BitVec m) {o : Nat} (h : m ≤ o) :
    (x ++ y).extractLsb' o 32 = x.extractLsb' (o - m) 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
  rw [BitVec.getLsbD_append, ite_eq_right (by omega)]
  exact congrArg _ (by omega)

theorem ext_full (x : BitVec 32) : x.extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- Doubleword `n` of a 256-bit register. -/
theorem ymm_dw (s : State) (r : XReg) {n : Nat} (hn : n < 8) : (s.ymm r).extractLsb' (32 * n) 32 = dw s r n := by
  unfold dw dword
  rw [State.ymm_eq]
  by_cases h : n < 4
  · rw [ext_app_l _ _ (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · rw [ext_app_r _ _ (by omega), show n / 4 = 1 by omega, show 32 * n - 128 = 32 * (n % 4) by omega]

theorem perm_dw (idx x : BitVec 256) {D : Nat} (hD : D < 8) :
    (permDwords idx x).extractLsb' (32 * D) 32 = x.extractLsb' (32 * (idx.extractLsb' (32 * D) 3).toNat) 32 := by
  simp only [permDwords]
  rcases cases8 hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [ext_app_l, ext_app_r, Nat.reduceMul, Nat.reduceSub, ext_full]

/-- Doubleword `D` of lane `D / 4` of a 256-bit value. -/
theorem lane_dw (v : BitVec 256) {D : Nat} (hD : D < 8) :
    dword (if D / 4 = 0 then v.extractLsb' 0 128 else v.extractLsb' 128 128) (D % 4) = v.extractLsb' (32 * D) 32 := by
  unfold dword
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases h4 : D / 4 = 0
  · rw [ifT h4]
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, decide_eq_true (show 32 * (D % 4) + j < 128 by omega)]
    exact congrArg _ (by omega)
  · rw [ifF h4]
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, decide_eq_true (show 32 * (D % 4) + j < 128 by omega)]
    exact congrArg _ (by omega)

theorem dw_vpermd (d i r x : XReg) (s : State) {D : Nat} (hD : D < 8) :
    dw ((VOp.vpermd d i r).exec s) x D =
      if x = d then (s.ymm r).extractLsb' (32 * ((s.ymm i).extractLsb' (32 * D) 3).toNat) 32 else dw s x D := by
  simp only [reduceVOpExec]
  rw [dw_setV256]
  by_cases h : x = d
  · rw [ifT h, ifT h, ← perm_dw _ _ hD, lane_dw _ hD]
  · rw [ifF h, ifF h]

theorem dw_vpblendd (d a b x : XReg) (n : BitVec 8) (s : State) {D : Nat} (hD : D < 8) :
    dw ((VOp.vpblendd .l256 d a b n).exec s) x D = if x = d then (if n.getLsbD D then dw s b D else dw s a D) else dw s x D := by
  simp only [reduceVOpExec]
  rw [dw_setV256]
  by_cases h : x = d
  · rw [ifT h, ifT h]
    unfold dw
    rcases cases8 hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [blendDwords]
  · rw [ifF h, ifF h]

theorem ext3 (s : State) (r : XReg) {D : Nat} (hD : D < 8) :
    (s.ymm r).extractLsb' (32 * D) 3 = (dw s r D).extractLsb' 0 3 := by
  rw [← ymm_dw s r hD]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, Nat.zero_add,
    decide_eq_true (show j < 32 by omega)]

theorem idx3 {v : Nat} (hv : v < 8) : ((BitVec.ofNat 32 v).extractLsb' 0 3).toNat = v := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega), Nat.mod_eq_of_lt hv]

/-- Accumulator `j`, of one quadword of the entry, broadcast to every quadword. -/
theorem perm_acc {m : Mem} {X : Addr} {a b j : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 32) {s : State}
    (hacc : ∀ D < 8, dw s (yr (8 + j)) D = accV m X a b 8 j D)
    (hidx : ∀ D < 8, dw s .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2)) {D : Nat} (hD : D < 8) :
    (s.ymm (yr (8 + j))).extractLsb' (32 * ((s.ymm .xmm13).extractLsb' (32 * D) 3).toNat) 32 = W m X a b j D := by
  rw [ext3 _ _ hD, hidx D hD, idx3 (by omega), ymm_dw _ _ (by omega), hacc _ (by omega), accV,
    ifT ⟨by omega, by omega⟩, W, W]
  exact congrArg (fun x => m.readW (X + BitVec.ofNat 64 x) 32) (by omega)

theorem yr8_13 : ∀ j < 4, yr (8 + j) ≠ .xmm13 := by decide

/-- The accumulators `j < k` broadcast. -/
theorem perms_ok {m : Mem} {X : Addr} {a b : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 32) : ∀ k ≤ 4, ∀ s : State,
    (∀ j < 4, ∀ D < 8, dw s (yr (8 + j)) D = accV m X a b 8 j D) →
    (∀ D < 8, dw s .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2)) →
    WP isa (.block ((List.range k).map fun j => .vop (.vpermd (yr (8 + j)) (yr 13) (yr (8 + j))))) s fun t =>
      (∀ j < 4, ∀ D < 8, dw t (yr (8 + j)) D = if j < k then W m X a b j D else accV m X a b 8 j D) ∧
      YKeep [] (fun r => ∃ j < k, r = yr (8 + j)) s t
  | 0, _, s, hacc, _ => WP.block_nil ⟨fun j hj D hD => by rw [ifF (Nat.not_lt_zero _)]; exact hacc j hj D hD, YKeep.refl _ _ _⟩
  | k + 1, hk, s, hacc, hidx => by
    rw [List.range_succ, List.map_append, List.map_singleton, WP.block_append_iff]
    refine WP.mono (perms_ok ha1 ha k (by omega) s hacc hidx) fun s₁ ⟨A, K⟩ => ?_
    obtain ⟨n12, ng, ninj⟩ := yr8 k (by omega)
    have h13 : ∀ D < 8, dw s₁ .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2) := fun D hD => by
      unfold dw; rw [K.lane _ fun ⟨j, hj, h⟩ => yr8_13 j (by omega) h.symm]
      exact hidx D hD
    have hk' : ∀ D < 8, dw s₁ (yr (8 + k)) D = accV m X a b 8 k D := fun D hD => by
      rw [A k (by omega) D hD, ifF (by omega)]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
    refine ⟨fun j hj D hD => ?_, (K.mono (fun _ h => h) fun r ⟨j, hj, h⟩ => ⟨j, by omega, h⟩).trans
      ⟨fun _ _ => rfl, rfl, rfl, rfl, fun r hr l => ?_⟩⟩
    · rw [dw_vpermd _ _ _ _ _ hD]
      by_cases hjk : j = k
      · subst hjk
        rw [ifT rfl, ifT (by omega), yr13]
        exact perm_acc ha1 ha hk' h13 hD
      · rw [ifF fun h => hjk (ninj j (by omega) h.symm).symm, A j hj D hD]
        by_cases h : j < k
        · rw [ifT h, ifT (by omega)]
        · rw [ifF h, ifF (by omega)]
    · simp only [reduceVOpExec]
      rw [State.lane_setV256, ifF fun h => hr ⟨k, by omega, h⟩]

theorem yr8' : yr 8 = .xmm8 := rfl
theorem yr9 : yr 9 = .xmm9 := rfl
theorem yr10 : yr 10 = .xmm10 := rfl
theorem yr11 : yr 11 = .xmm11 := rfl

/-- The three blends: doubleword `D` of `ymm14` from accumulator `D / 2`. -/
theorem blends_ok (s : State) :
    WP isa (.block [.vop (.vpblendd .l256 (yr 14) (yr 8) (yr 9) 12), .vop (.vpblendd .l256 (yr 14) (yr 14) (yr 10) 48),
      .vop (.vpblendd .l256 (yr 14) (yr 14) (yr 11) 192)]) s fun t =>
      (∀ D < 8, dw t .xmm14 D = dw s (yr (8 + D / 2)) D) ∧ YKeep [] (· = .xmm14) s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  refine ⟨fun D hD => ?_, ⟨fun _ _ => rfl, rfl, rfl, rfl, fun r hr l => ?_⟩⟩
  · have g12 : ∀ k < 8, (12 : BitVec 8).getLsbD k = decide (k = 2 ∨ k = 3) := by decide
    have g48 : ∀ k < 8, (48 : BitVec 8).getLsbD k = decide (k = 4 ∨ k = 5) := by decide
    have g192 : ∀ k < 8, (192 : BitVec 8).getLsbD k = decide (k = 6 ∨ k = 7) := by decide
    simp only [dw_vpblendd _ _ _ _ _ _ hD, yr8', yr9, yr10, yr11, yr14, g12 D hD, g48 D hD, g192 D hD, reduceCtorEq,
      ↓reduceIte]
    rcases cases8 hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceEqDiff, or_self, or_false,
      or_true, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · simp only [reduceVOpExec, State.lane_setV256, yr14, hr, ↓reduceIte]

/-! ## The rows -/

theorem ea_at (s : State) (d : Nat) : s.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi d) = off (s.gpr .rdi) d := by
  simp only [State.ea, VG.Impl.Rsa.X86_64.CrtIfma.at_, BitVec.ofInt_natCast]

theorem Outside.read32 {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') {d : Nat}
    (hd : d + 4 ≤ o ∨ o + n ≤ d) (hd' : d + 4 ≤ 2 ^ 64) : m'.readW (off base d) 32 = m.readW (off base d) 32 :=
  (Mem.readW_congr fun i hi => (h _ (by rw [ofs_off base (by omega_using [hd', hi])]; omega_using [hd, hi])).symm).symm

/-- `ymm14` stored as row `b` at `EN`. -/
theorem store_ok {base : Addr} {size : Nat} (s : State) (hs : Scr s base size) {b : Nat} (hE : EN + 32 * b + 32 ≤ size) :
    WP isa (.block [.vmovdquStore .l256 (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 32 * b)) (yr 14)]) s fun t =>
      (∀ D < 8, t.mem.readW (off base (EN + 32 * b + 4 * D)) 32 = dw s .xmm14 D) ∧
      Outside base (EN + 32 * b) 32 s.mem t.mem ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ (∀ r l, t.lane r l = s.lane r l) := by
  have hn := hs.nowrap
  have hw : InRegions s.wr (off base (EN + 32 * b)) 32 := ⟨_, hs.wr, hs.contains (by omega) (by decide)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, ea_at, hs.rdi, State.store256, hw, ite_true,
    Option.some.injEq, exists_eq_left']
  refine ⟨fun D hD => ?_, writeW256_out s.mem base _ (by omega), trivial, trivial, trivial, fun r l => ?_⟩
  have e : off base (EN + 32 * b + 4 * D) = off base (EN + 32 * b) + BitVec.ofNat 64 (4 * D) := by
    simp only [off]; rw [Offset.add_add]
  · have h := readW_writeW_inside s.mem (off base (EN + 32 * b)) (s.ymm (yr 14)) (k := 4 * D) (n := 4) (by omega) (by decide)
    rw [show 8 * (4 * D) = 32 * D by omega, yr14, ymm_dw _ _ hD] at h
    rw [e]
    exact h
  · rfl

theorem t4Grp_zero (b : Nat) : t4Grp b 0 =
    (List.range 4).flatMap fun j => [.vbinLoad .vpand .l256 (yr (8 + j)) (yr 0) (tblAt (1024 * b + 256 * j))] := by
  simp only [t4Grp, ↓reduceIte]

theorem t4Grp_succ (b g : Nat) : t4Grp b (g + 1) = (List.range 4).flatMap fun j =>
    [.vbinLoad .vpand .l256 (yr 12) (yr (g + 1)) (tblAt (1024 * b + 256 * j + 32 * (g + 1))), bin .vpor (8 + j) (8 + j) 12] := by
  simp only [t4Grp, Nat.add_one_ne_zero, ↓reduceIte]

/-- The vector registers that the groups change. -/
def grpX (r : XReg) : Prop := r = yr 12 ∨ ∃ j < 4, r = yr (8 + j)

theorem grpX_m : ∀ g < 8, ¬ grpX (yr g) := by
  intro g hg h
  rcases h with h | ⟨j, hj, h⟩
  · exact (yr_lt g hg).1 (h.trans yr12)
  · exact (yr8 j hj).2.1 g hg h.symm

theorem grpX_13 : ¬ grpX .xmm13 := by
  intro h
  rcases h with h | ⟨j, hj, h⟩
  · exact absurd (h.trans yr12) (by decide)
  · exact yr8_13 j hj h.symm

/-- The groups `g < n` of block `b`. -/
theorem grps_ok {X : Addr} {a b : Nat} (ha1 : 1 ≤ a) (hb : b < 3) : ∀ n, 1 ≤ n → n ≤ 8 → ∀ s : State, GrpIn X a s →
    WP isa (.block ((List.range n).flatMap (t4Grp b))) s fun t =>
      (∀ j < 4, ∀ D < 8, dw t (yr (8 + j)) D = accV s.mem X a b n j D) ∧ YKeep [] grpX s t
  | 0, h, _, _, _ => absurd h (by decide)
  | 1, _, _, s, hI => by
    rw [show List.range 1 = [0] from rfl, List.flatMap_singleton, t4Grp_zero]
    refine WP.mono (grp0_ok ha1 hb 4 (Nat.le_refl _) s hI) fun t ⟨A, K⟩ => ⟨A, K.mono (fun _ h => h) fun r h => Or.inr h⟩
  | n + 2, _, hn, s, hI => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (grps_ok ha1 hb (n + 1) (by omega) (by omega) s hI) fun s₁ ⟨A, K⟩ => ?_
    rw [t4Grp_succ]
    refine WP.mono (grpS_ok ha1 hb (by omega) (by omega) 4 (Nat.le_refl _) s₁ (hI.keep K grpX_m)
      fun j hj D hD => by rw [A j hj D hD, K.mem]) fun t ⟨A', K'⟩ => ⟨fun j hj D hD => ?_, K.trans (K'.mono (fun _ h => h) ?_)⟩
    · rw [A' j hj D hD, ifT hj, K.mem]
    · intro r h
      rcases h with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩

theorem accV8 (m : Mem) (X : Addr) (a b j D : Nat) (ha1 : 1 ≤ a) (ha : a ≤ 32) :
    accV m X a b 8 j D = if (a - 1) % 4 = D / 2 then W m X a b j D else 0 := by
  unfold accV
  by_cases h : (a - 1) % 4 = D / 2
  · rw [ifT ⟨by omega, h⟩, ifT h]
  · rw [ifF fun h' => h h'.2, ifF h]

/-- The block's tail after its groups. -/
theorem t4Blk_eq (b : Nat) : t4Blk b = (List.range 8).flatMap (t4Grp b) ++
    (((List.range 4).map fun j => .vop (.vpermd (yr (8 + j)) (yr 13) (yr (8 + j)))) ++
    (([.vop (.vpblendd .l256 (yr 14) (yr 8) (yr 9) 12), .vop (.vpblendd .l256 (yr 14) (yr 14) (yr 10) 48),
      .vop (.vpblendd .l256 (yr 14) (yr 14) (yr 11) 192)] : List Instr) ++
    ([.vmovdquStore .l256 (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 32 * b)) (yr 14)] : List Instr))) := rfl

/-- Row `b` of the entry: columns `4 b` to `4 b + 3`. -/
theorem blk_ok {base : Addr} {size : Nat} {X : Addr} {a b : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 32) (hb : b < 3) (s : State)
    (hs : Scr s base size) (hE : EN + 32 * b + 32 ≤ size) (hI : GrpIn X a s)
    (hidx : ∀ D < 8, dw s .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2)) :
    WP isa (.block (t4Blk b)) s fun t =>
      (∀ D < 8, t.mem.readW (off base (EN + 32 * b + 4 * D)) 32 = W s.mem X a b (D / 2) D) ∧
      Outside base (EN + 32 * b) 32 s.mem t.mem ∧ GrpIn X a t ∧
      (∀ D < 8, dw t .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2)) ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  rw [t4Blk_eq, WP.block_append_iff]
  refine WP.mono (grps_ok ha1 hb 8 (by decide) (Nat.le_refl _) s hI) fun s₁ ⟨A, K₁⟩ => ?_
  have h13₁ : ∀ D < 8, dw s₁ .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2) := fun D hD => by
    unfold dw; rw [K₁.lane _ grpX_13]; exact hidx D hD
  rw [WP.block_append_iff]
  refine WP.mono (perms_ok (m := s.mem) (X := X) (b := b) ha1 ha 4 (Nat.le_refl _) s₁ (fun j hj D hD => A j hj D hD) h13₁)
    fun s₂ ⟨P, K₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (blends_ok s₂) fun s₃ ⟨B, K₃⟩ => ?_
  have hs₃ : Scr s₃ base size :=
    ⟨by rw [K₃.gpr _ List.not_mem_nil, K₂.gpr _ List.not_mem_nil, K₁.gpr _ List.not_mem_nil]; exact hs.rdi,
      by rw [K₃.wr, K₂.wr, K₁.wr]; exact hs.wr, hs.nowrap⟩
  refine WP.mono (store_ok s₃ hs₃ hE) fun t ⟨St, O, g, rd, wr, ln⟩ => ⟨fun D hD => ?_, by rw [K₃.mem, K₂.mem, K₁.mem] at O; exact O, ?_, ?_, ?_⟩
  · rw [St D hD, B D hD, P _ (by omega) D hD, ifT (by omega)]
  · have K₂₃ : YKeep [] (fun r => r = .xmm14 ∨ ∃ j < 4, r = yr (8 + j)) s₁ s₃ :=
      (K₂.mono (fun _ h => h) fun r h => Or.inr h).trans (K₃.mono (fun _ h => h) fun r h => Or.inl h)
    have hI₃ := (hI.keep K₁ grpX_m).keep K₂₃ fun g hg h => by
      rcases h with h | ⟨j, hj, h⟩
      · exact (yr_lt g hg).2.2.1 h
      · exact (yr8 j hj).2.1 g hg h.symm
    exact ⟨by rw [g]; exact hI₃.x, by rw [rd, wr]; exact hI₃.reg, fun g' hg' D hD => by unfold dw; rw [ln]; exact hI₃.m g' hg' D hD⟩
  · intro D hD
    unfold dw; rw [ln, K₃.lane _ (by decide), K₂.lane _ fun ⟨j, hj, h⟩ => yr8_13 j hj h.symm]
    exact h13₁ D hD
  · exact ⟨by funext r; rw [g, K₃.gpr _ List.not_mem_nil, K₂.gpr _ List.not_mem_nil, K₁.gpr _ List.not_mem_nil],
      by rw [rd, K₃.rd, K₂.rd, K₁.rd], by rw [wr, K₃.wr, K₂.wr, K₁.wr]⟩

/-! ## The constants -/

theorem lane_setReg' (s : State) (r : Reg) (v : BitVec 64) (x : XReg) (l : Nat) : (s.setReg r v).lane x l = s.lane x l := rfl

/-- Two quadwords into the low lane of `d`, through `rax` and `t`. -/
theorem pair_ok (s : State) (d t : XReg) (hdt : d ≠ t) (c₁ c₂ : BitVec 64) :
    WP isa (.block [.movImm64 .rax c₁, .vop (.vmovq d .rax), .movImm64 .rax c₂, .vop (.vmovq t .rax),
      .vop (.vbin .vpunpcklqdq .l128 d d t)]) s fun u =>
      u.lane d 0 = c₂ ++ c₁ ∧ YKeep [.rax] (fun r => r = d ∨ r = t) s u := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, fun r hr l => ?_⟩⟩
  · rw [lane_vbin128, ifT rfl, ifT rfl]
    simp only [reduceVBinOpSse, XBinOp.eval, lane_vmovq, lane_setReg', ↓reduceIte, hdt, RegUpd.gpr_setReg]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [qword, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : j < 64 <;> simp [h] <;> omega
  · simp only [List.mem_singleton] at hr
    simp only [VOp.exec_gpr, RegUpd.gpr_setReg, hr, ↓reduceIte]
  · simp only [not_or] at hr
    simp only [lane_vbin128, lane_vmovq, lane_setReg', hr.1, hr.2, ↓reduceIte]

theorem lane_vinserti128_1 (d a b : XReg) (s : State) (r : XReg) (l : Nat) :
    ((VOp.vinserti128 d a b 1).exec s).lane r l = if r = d then (if l = 0 then s.lane a 0 else s.lane b 0) else s.lane r l := by
  simp only [reduceVOpExec, State.lane, State.setV]
  by_cases h : r = d <;> by_cases hl : l = 0 <;> simp [h, hl]

theorem dword_bcast (x : BitVec 32) {i : Nat} (hi : i < 4) : dword (bcast32 x) i = x := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp

theorem t4Pre_eq : t4Pre = ([.vop (.vmovq .xmm13 .r8), .vop (.vpbroadcastd .l256 .xmm13 .xmm13)] : List Instr) ++
    (([.mov32 .rcx (.imm 1)] : List Instr) ++
    (([.vop (.vmovq .xmm12 .rcx), .vop (.vpbroadcastd .l256 .xmm12 .xmm12)] : List Instr) ++
    (([.movImm64 .rax 0x100000001, .vop (.vmovq .xmm14 .rax), .movImm64 .rax 0x200000002, .vop (.vmovq .xmm9 .rax),
      .vop (.vbin .vpunpcklqdq .l128 .xmm14 .xmm14 .xmm9)] : List Instr) ++
    (([.movImm64 .rax 0x300000003, .vop (.vmovq .xmm10 .rax), .movImm64 .rax 0x400000004, .vop (.vmovq .xmm9 .rax),
      .vop (.vbin .vpunpcklqdq .l128 .xmm10 .xmm10 .xmm9)] : List Instr) ++
    ([.vop (.vinserti128 .xmm14 .xmm14 .xmm10 1), .vop (.vshift .pslld .l256 .xmm12 .xmm12 2)] : List Instr))))) := rfl

/-- The magnitude, the step 4 and the first counter. -/
theorem pre_ok (s : State) {a : Nat} (ha : a < 2 ^ 31) (h8 : s.gpr .r8 = BitVec.ofNat 64 a) :
    WP isa (.block t4Pre) s fun t =>
      (∀ D < 8, dw t .xmm14 D = BitVec.ofNat 32 (D / 2 + 1)) ∧ (∀ D < 8, dw t .xmm13 D = BitVec.ofNat 32 a) ∧
      (∀ D < 8, dw t .xmm12 D = BitVec.ofNat 32 4) ∧
      YKeep [.rax, .rcx] (fun r => r = .xmm9 ∨ r = .xmm10 ∨ r = .xmm12 ∨ r = .xmm13 ∨ r = .xmm14) s t := by
  rw [t4Pre_eq, WP.block_append_iff]
  refine WP.mono (bcastY_ok s .xmm13 .r8 (by omega) h8) fun s₁ ⟨b₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.mov32 .rcx (.imm 1)]) s₁ (fun s₂ =>
      s₂.gpr .rcx = BitVec.ofNat 64 1 ∧ YKeep [.rcx] (fun _ => False) s₁ s₂) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
      Option.some.injEq, exists_eq_left', State.setReg32, RegUpd.gpr_setReg, ite_true]
    refine ⟨by decide, fun r hr => ?_, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₂ ⟨c₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (bcastY_ok s₂ .xmm12 .rcx (by decide) c₂) fun s₃ ⟨b₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pair_ok s₃ .xmm14 .xmm9 (by decide) 0x100000001 0x200000002) fun s₄ ⟨p₄, k₄⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pair_ok s₄ .xmm10 .xmm9 (by decide) 0x300000003 0x400000004) fun s₅ ⟨p₅, k₅⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  have l14 : s₅.lane .xmm14 0 = (0x200000002 : BitVec 64) ++ (0x100000001 : BitVec 64) := by rw [k₅.lane _ (by decide)]; exact p₄
  refine ⟨fun D hD => ?_, fun D hD => ?_, fun D hD => ?_, ⟨fun r hr => ?_, ?_, ?_, ?_, fun r hr l => ?_⟩⟩
  · unfold dw
    rw [lane_vshift256, ifF (by decide), lane_vinserti128_1, ifT rfl]
    rcases cases8 hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [↓reduceIte, l14, p₅] <;> decide
  · unfold dw
    rw [lane_vshift256, ifF (by decide), lane_vinserti128_1, ifF (by decide), k₅.lane _ (by decide), k₄.lane _ (by decide),
      k₃.lane _ (by decide), k₂.lane _ id, b₁ _ (by omega), dword_bcast _ (Nat.mod_lt _ (by decide))]
  · unfold dw
    rw [lane_vshift256, ifT rfl, dword_pslld _ _ (by decide) (Nat.mod_lt _ (by decide)), lane_vinserti128_1, ifF (by decide),
      k₅.lane _ (by decide), k₄.lane _ (by decide), b₃ _ (by omega), dword_bcast _ (Nat.mod_lt _ (by decide))]
    decide
  · rw [VOp.exec_gpr, VOp.exec_gpr, k₅.gpr r (fun h => hr (by simp at h ⊢; exact Or.inl h)),
      k₄.gpr r (fun h => hr (by simp at h ⊢; exact Or.inl h)), k₃.gpr r List.not_mem_nil,
      k₂.gpr r (fun h => hr (by simp at h ⊢; exact Or.inr h)), k₁.gpr r List.not_mem_nil]
  · rw [VOp.exec_mem, VOp.exec_mem, k₅.mem, k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  · rw [VOp.exec_rd, VOp.exec_rd, k₅.rd, k₄.rd, k₃.rd, k₂.rd, k₁.rd]
  · rw [VOp.exec_wr, VOp.exec_wr, k₅.wr, k₄.wr, k₃.wr, k₂.wr, k₁.wr]
  · simp only [not_or] at hr
    rw [lane_vshift256, ifF hr.2.2.1, lane_vinserti128_1, ifF hr.2.2.2.2, k₅.lane _ (by simp [hr.1, hr.2.1]),
      k₄.lane _ (by simp [hr.1, hr.2.2.2.2]), k₃.lane _ hr.2.2.1, k₂.lane _ id, k₁.lane _ hr.2.2.2.1]

/-! ## The index of the quadword -/

theorem eA : ∀ a < 33, 1 ≤ a → (BitVec.ofNat 64 a - 1 &&& 3) = BitVec.ofNat 64 ((a - 1) % 4) := by decide

/-- `rax` the doublewords `2 L, 2 L + 1`. -/
def idxW (L : Nat) : BitVec 64 :=
  BitVec.ofNat 64 L + BitVec.ofNat 64 L ||| (BitVec.ofNat 64 L + BitVec.ofNat 64 L + 1) <<< 32

theorem idxW_dw : ∀ L < 4, ∀ D < 8, dword (idxW L ++ idxW L) (D % 4) = BitVec.ofNat 32 (2 * L + D % 2) := by decide

theorem qword_movq (x : BitVec 64) : qword ((0 : BitVec 64) ++ x) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hj]

theorem idx_ok (s : State) {a : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 32) (h8 : s.gpr .r8 = BitVec.ofNat 64 a) :
    WP isa (.block t4Idx) s fun t =>
      (∀ D < 8, dw t .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2)) ∧ YKeep [.rax, .rcx] (· = .xmm13) s t := by
  rw [show t4Idx = [.mov .rax (.reg .r8), .alu .sub .rax (.imm 1), .alu .and .rax (.imm 3), .alu .add .rax (.reg .rax),
    .mov .rcx (.reg .rax), .alu .add .rcx (.imm 1), .shift .shl .rcx 32, .alu .or .rax (.reg .rcx)] ++
    [.vop (.vmovq .xmm13 .rax), .vop (.vpbroadcastq .l256 .xmm13 .xmm13)] from rfl, WP.block_append_iff]
  refine WP.mono (wpk [.rax, .rcx] (show WP isa (.block [.mov .rax (.reg .r8), .alu .sub .rax (.imm 1), .alu .and .rax (.imm 3),
      .alu .add .rax (.reg .rax), .mov .rcx (.reg .rax), .alu .add .rcx (.imm 1), .shift .shl .rcx 32, .alu .or .rax (.reg .rcx)]) s
      fun t => t.gpr .rax = idxW ((a - 1) % 4) ∧ t.mem = s.mem ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi by
    xrun [h8, eA a (by omega) ha1, idxW, RegUpd.xmm_setFlags, RegUpd.ymmHi_setFlags, RegUpd.xmm_setReg, RegUpd.ymmHi_setReg]) rfl)
    fun s₁ ⟨⟨r₁, m₁, x₁, y₁⟩, k₁⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  refine ⟨fun D hD => ?_, ⟨fun r hr => ?_, ?_, ?_, ?_, fun r hr l => ?_⟩⟩
  · unfold dw
    simp only [reduceVOpExec, State.lane_setV256, ↓reduceIte]
    have e : (State.setV s₁ VLen.l128 XReg.xmm13 ((0 : BitVec 64) ++ s₁.gpr Reg.rax) 0).xmm .xmm13 = (0 : BitVec 64) ++ s₁.gpr .rax := by
      simp only [State.setV, ↓reduceIte]
    rw [e, qword_movq, r₁]
    have := idxW_dw ((a - 1) % 4) (Nat.mod_lt _ (by decide)) D hD
    by_cases h4 : D / 4 = 0 <;> simp only [h4, ↓reduceIte] <;> exact this
  · rw [VOp.exec_gpr, VOp.exec_gpr, k₁.gpr r hr]
  · rw [VOp.exec_mem, VOp.exec_mem, m₁]
  · rw [VOp.exec_rd, VOp.exec_rd, k₁.rd]
  · rw [VOp.exec_wr, VOp.exec_wr, k₁.wr]
  · simp only [reduceVOpExec, State.lane_setV256, hr, ↓reduceIte, State.lane_setV128]
    simp only [State.lane, x₁, y₁]

/-! ## The selection -/

theorem W_out {base X : Addr} {m m' : Mem} {n : Nat} (h : Outside base EN n m m') (hfar : ∀ i < 3072, EN + n ≤ ofs base (X + BitVec.ofNat 64 i))
    {a b j D : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 32) (hb : b < 3) (hj : j < 4) : W m' X a b j D = W m X a b j D := by
  unfold W
  refine Mem.readW_congr fun i hi => h _ (Or.inr ?_)
  have hi' : i < 4 := hi
  rw [Offset.add_add]
  exact hfar _ (by omega)

/-- The rows `b < n`. -/
theorem blks_ok {base : Addr} {size : Nat} {X : Addr} {a : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 32) (hE : EN + 96 ≤ size)
    (hfar : ∀ i < 3072, EN + 96 ≤ ofs base (X + BitVec.ofNat 64 i)) : ∀ n ≤ 3, ∀ s : State, Scr s base size → GrpIn X a s →
    (∀ D < 8, dw s .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2)) →
    WP isa (.block ((List.range n).flatMap t4Blk)) s fun t =>
      (∀ b < n, ∀ D < 8, t.mem.readW (off base (EN + 32 * b + 4 * D)) 32 = W s.mem X a b (D / 2) D) ∧
      Outside base EN (32 * n) s.mem t.mem ∧ GrpIn X a t ∧
      (∀ D < 8, dw t .xmm13 D = BitVec.ofNat 32 (2 * ((a - 1) % 4) + D % 2)) ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr
  | 0, _, s, _, hI, hidx => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _, hI, hidx, rfl, rfl, rfl⟩
  | n + 1, hn, s, hs, hI, hidx => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    have hnw := hs.nowrap
    refine WP.mono (blks_ok ha1 ha hE hfar n (by omega) s hs hI hidx) fun s₁ ⟨R, O, GI₁, i₁, g, rd, wr⟩ => ?_
    have hs₁ : Scr s₁ base size := ⟨by rw [g]; exact hs.rdi, by rw [wr]; exact hs.wr, hnw⟩
    refine WP.mono (blk_ok ha1 ha (b := n) (by omega) s₁ hs₁ (by omega) GI₁ i₁) fun t ⟨Rb, Ob, GIt, it, gt, rdt, wrt⟩ =>
      ⟨fun b hb D hD => ?_, (O.mono (Nat.le_refl _) (by omega)).trans (Ob.mono (by omega) (by omega)), GIt, it,
        gt.trans g, rdt.trans rd, wrt.trans wr⟩
    by_cases hbn : b = n
    · subst hbn
      rw [Rb D hD, W_out O (fun i hi => Nat.le_trans (by omega) (hfar i hi)) ha1 ha (by omega) (by omega)]
    · rw [Outside.read32 Ob (Or.inl (by omega)) (by omega), R b (by omega) D hD]

theorem readW64 (m : Mem) (A : Addr) : m.readW A 64 = m.readW (A + BitVec.ofNat 64 4) 32 ++ m.readW A 32 := by
  have h0 := readW_extract m A (w := 64) (k := 0) (n := 4) (by decide)
  have h1 := readW_extract m A (w := 64) (k := 4) (n := 4) (by decide)
  rw [show A + BitVec.ofNat 64 0 = A by simp] at h0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 32
  · rw [ifT h, ← show (8 * 4 : Nat) = 32 from rfl, ← h0, BitVec.getLsbD_extractLsb']
    simp [h]
  · rw [ifF h, ← show (8 * 4 : Nat) = 32 from rfl, ← h1, BitVec.getLsbD_extractLsb']
    simp only [show i - 32 < 8 * 4 by omega, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

/-- The selection of entry `a - 1` of the table at `rdx = X`, stored by columns, into the 12 words at `EN`. -/
theorem sel_ok {base : Addr} {size : Nat} {X : Addr} {a : Nat} (s : State) (hs : Scr s base size) (hE : EN + 96 ≤ size)
    (ha1 : 1 ≤ a) (ha : a ≤ 32) (h8 : s.gpr .r8 = BitVec.ofNat 64 a) (hx : s.gpr .rdx = X)
    (hreg : InRegions (s.rd ++ s.wr) X 3072) (hfar : ∀ i < 3072, EN + 96 ≤ ofs base (X + BitVec.ofNat 64 i)) :
    WP isa (.block t4Sel) s fun t =>
      (∀ w < 12, t.mem.readW (off base (EN + 8 * w)) 64 = s.mem.readW (X + BitVec.ofNat 64 (256 * w + 8 * (a - 1))) 64) ∧
      Outside base EN 96 s.mem t.mem ∧ KeepRegs [.rax, .rcx] s t := by
  unfold t4Sel
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (pre_ok s (by omega) h8) fun s₁ ⟨c₁, a₁, f₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (masks_ok (by omega) 8 (Nat.le_refl _) s₁ c₁ a₁ f₁) fun s₂ M => ?_
  have h8₂ : s₂.gpr .r8 = BitVec.ofNat 64 a := by
    rw [M.keep.gpr _ List.not_mem_nil, k₁.gpr _ (by decide)]; exact h8
  rw [WP.block_append_iff]
  refine WP.mono (idx_ok s₂ ha1 ha h8₂) fun s₃ ⟨i₃, k₃⟩ => ?_
  have GI : GrpIn X a s₃ := ⟨by rw [k₃.gpr _ (by decide), M.keep.gpr _ List.not_mem_nil, k₁.gpr _ (by decide)]; exact hx,
    by rw [k₃.rd, k₃.wr, M.keep.rd, M.keep.wr, k₁.rd, k₁.wr]; exact hreg,
    fun g hg D hD => by unfold dw; rw [k₃.lane _ fun h => (yr_lt g hg).2.1 h]; exact M.m g hg D hD⟩
  have hs₃ : Scr s₃ base size := ⟨by rw [k₃.gpr _ (by decide), M.keep.gpr _ List.not_mem_nil, k₁.gpr _ (by decide)]; exact hs.rdi,
    by rw [k₃.wr, M.keep.wr, k₁.wr]; exact hs.wr, hs.nowrap⟩
  have m₃ : s₃.mem = s.mem := by rw [k₃.mem, M.keep.mem, k₁.mem]
  refine WP.mono (blks_ok ha1 ha hE hfar 3 (Nat.le_refl _) s₃ hs₃ GI i₃) fun t ⟨R, O, _, _, g, rd, wr⟩ =>
    ⟨fun w hw => ?_, by rw [m₃] at O; exact O, ⟨fun r hr => ?_, by rw [rd, k₃.rd, M.keep.rd, k₁.rd], by rw [wr, k₃.wr, M.keep.wr, k₁.wr]⟩⟩
  · have e0 := R (w / 4) (by omega) (2 * (w % 4)) (by omega)
    have e1 := R (w / 4) (by omega) (2 * (w % 4) + 1) (by omega)
    rw [m₃] at e0 e1
    rw [readW64, readW64]
    unfold W at e0 e1
    have a0 : off base (EN + 8 * w) = off base (EN + 32 * (w / 4) + 4 * (2 * (w % 4))) := congrArg (off base) (by omega)
    have a1 : off base (EN + 8 * w) + BitVec.ofNat 64 4 = off base (EN + 32 * (w / 4) + 4 * (2 * (w % 4) + 1)) := by
      simp only [off]; rw [Offset.add_add]; exact congrArg (fun x => base + BitVec.ofNat 64 x) (by omega)
    rw [a1, a0, e0, e1, Offset.add_add,
      show 1024 * (w / 4) + 256 * ((2 * (w % 4) + 1) / 2) + 8 * (a - 1) + 4 * ((2 * (w % 4) + 1) % 2) = 256 * w + 8 * (a - 1) + 4 by omega,
      show 1024 * (w / 4) + 256 * (2 * (w % 4) / 2) + 8 * (a - 1) + 4 * (2 * (w % 4) % 2) = 256 * w + 8 * (a - 1) by omega]
  · rw [g, k₃.gpr r hr, M.keep.gpr _ List.not_mem_nil, k₁.gpr r hr]

/-! ## The limbs (`t4Conv`) -/

/-- Mask `q` of `vpshufb`, one lane. -/
def maskV (q : Nat) : BitVec 128 :=
  BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW 1) ++ BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW (4 * q))

theorem maskV_byte : ∀ q < 6, ∀ b < 16, byte (maskV q) b = if b < 6 then BitVec.ofNat 8 (2 * q + b) else 0x80 := by decide

/-- `vpshufb` by mask `q`: bytes `2 q` to `2 q + 5` of the lane, zero-extended. -/
theorem pshufb_mk (src : BitVec 128) {q : Nat} (hq : q < 6) :
    XBinOp.eval .pshufb src (maskV q) = (src.extractLsb' (16 * q) 48).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [XBinOp.eval]
  have hj' : j = 8 * (j / 8) + j % 8 := by omega
  rw [hj', getLsbD_ofBytes _ (by omega) (by omega), maskV_byte q hq _ (by omega), BitVec.getLsbD_setWidth]
  by_cases h6 : j / 8 < 6
  · rw [ifT h6]
    have hm : (BitVec.ofNat 8 (2 * q + j / 8)).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hi : ((BitVec.ofNat 8 (2 * q + j / 8)).extractLsb' 0 4).toNat = 2 * q + j / 8 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hm, Bool.false_eq_true, ↓reduceIte, hi, byte, BitVec.getLsbD_extractLsb',
      show j % 8 < 8 by omega, show 8 * (j / 8) + j % 8 < 48 by omega, decide_true, Bool.true_and,
      show 8 * (j / 8) + j % 8 < 128 by omega]
    exact congrArg _ (by omega)
  · rw [ifF h6, show (0x80 : BitVec 8).msb = true from rfl, ifT rfl]
    simp only [BitVec.getLsbD_extractLsb', show ¬ 8 * (j / 8) + j % 8 < 48 by omega, decide_false,
      Bool.false_and, Bool.and_false]
    exact BitVec.getLsbD_zero

section
open VG.Proof.Fe48.X86_64 (Q1 q1_wp q1v ql)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Impl.Fe48.X86_64 (v)

local notation "Y" => VG.Impl.Fe48.X86_64.yr

theorem yr_same : VG.Impl.Fe48.X86_64.P384.Avx2.yr = VG.Impl.Fe48.X86_64.yr := rfl

/-- A lane from its quadwords. -/
theorem lane_of_qv {s : State} {a : Nat} (ha : a < 16) {L : Nat → BitVec 128} (h : ∀ k < 4, qv s (v a) k = qword (L (k / 2)) (k % 2))
    {l : Nat} (hl : l < 2) : s.lane (Y a) l = L l := by
  have h0 := h (2 * l) (by omega)
  have h1 := h (2 * l + 1) (by omega)
  rw [← ql ha (by omega), show 2 * l / 2 = l by omega, show 2 * l % 2 = 0 by omega] at h0
  rw [← ql ha (by omega), show (2 * l + 1) / 2 = l by omega, show (2 * l + 1) % 2 = 1 by omega] at h1
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases hj6 : j < 64
  · have := congrArg (fun x : BitVec 64 => x.getLsbD j) h0
    simpa [qword, hj6] using this
  · have := congrArg (fun x : BitVec 64 => x.getLsbD (j - 64)) h1
    simp only [qword, BitVec.getLsbD_extractLsb', show j - 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 * 1 + (j - 64) = j by omega] at this
    exact this

/-- 32 bytes as two reads of 16. -/
theorem readW256 (m : Mem) (X : Addr) : m.readW X 256 = m.readW (X + BitVec.ofNat 64 16) 128 ++ m.readW X 128 := by
  have h0 := readW_extract m X (w := 256) (k := 0) (n := 16) (by decide)
  have h1 := readW_extract m X (w := 256) (k := 16) (n := 16) (by decide)
  rw [show X + BitVec.ofNat 64 0 = X by simp] at h0
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_append]
  by_cases h : j < 128
  · rw [ifT h, ← show (8 * 16 : Nat) = 128 from rfl, ← h0, BitVec.getLsbD_extractLsb']; simp [h]
  · rw [ifF h, ← show (8 * 16 : Nat) = 128 from rfl, ← h1, BitVec.getLsbD_extractLsb']
    simp only [show j - 128 < 8 * 16 by omega, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

/-- Bytes `n` to `n + 5` of two consecutive reads of 16, by `vpalignr`. -/
theorem align_rd (m : Mem) (X : Addr) {n : Nat} (hn : n ≤ 26) :
    (alignRight (m.readW (X + BitVec.ofNat 64 16) 128) (m.readW X 128) (BitVec.ofNat 8 n)).extractLsb' 0 48 = m.readW (X + BitVec.ofNat 64 n) 48 := by
  rw [alignRight, ← readW256, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h := readW_extract m X (w := 256) (k := n) (n := 6) (by omega)
  rw [← show (8 * 6 : Nat) = 48 from rfl, ← h]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and, Nat.zero_add,
    show j < 128 by omega, show 8 * 6 = 48 from rfl]
  exact congrArg _ (by omega)

/-- `vpshufb` by the mask `q` in memory. -/
theorem vshufb {s : State} {d a : Nat} {is : List Instr} {Q : State → Prop} (hd : d < 16) {m : MemOp}
    (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32) {q : Nat} (hq : q < 6) (hmk : s.mem.readW (s.ea m) 256 = maskV q ++ maskV q)
    (k : ∀ t, Q1 d (fun k => qword (((s.lane (Y a) (k / 2)).extractLsb' (16 * q) 48).zeroExtend 128) (k % 2)) s t →
      WP isa (.block is) t Q) :
    WP isa (.block (.vbinLoad .vpshufb .l256 (Y d) (Y a) m :: is)) s Q := by
  have e0 : (s.mem.readW (s.ea m) 256).extractLsb' 0 128 = maskV q := by
    rw [hmk]; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  have e1 : (s.mem.readW (s.ea m) 256).extractLsb' 128 128 = maskV q := by
    rw [hmk]; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and,
      show ¬ 128 + j < 128 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine q1_wp (t := s.setV .l256 (Y d) (XBinOp.eval .pshufb (s.lane (Y a) 0) (maskV q)) (XBinOp.eval .pshufb (s.lane (Y a) 1) (maskV q)))
    (by simp only [exec, State.load256, hr, ite_true, Option.map_some, e0, e1, reduceVBinOpSse])
    (q1v hd (fun l => XBinOp.eval .pshufb (s.lane (Y a) l) (maskV q)) fun k hk => by rw [pshufb_mk _ hq]) k

theorem valign {s : State} {d a b : Nat} {is : List Instr} {Q : State → Prop} (hd : d < 16) {n : BitVec 8}
    (k : ∀ t, Q1 d (fun k => qword (alignRight (s.lane (Y a) (k / 2)) (s.lane (Y b) (k / 2)) n) (k % 2)) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vpalignr .l256 (Y d) (Y a) (Y b) n) :: is)) s Q :=
  q1_wp rfl (q1v hd (fun l => alignRight (s.lane (Y a) l) (s.lane (Y b) l) n) fun _ _ => rfl) k


/-- Limb `i` of the words at `A + o`, masked: bytes `o + 6 i` to `o + 6 i + 5`. -/
theorem rawL_rd (m : Mem) (A : Addr) (o : Nat) {i : Nat} (hi : i < 8) :
    VG.Proof.Fe48.X86_64.P384.rawL m A o i &&& BitVec.ofNat 64 (2 ^ 48 - 1) = (m.readW (A + BitVec.ofNat 64 (o + 6 * i)) 48).zeroExtend 64 := by
  have tb : ∀ j < 64, (BitVec.ofNat 64 (2 ^ 48 - 1)).getLsbD j = decide (j < 48) := by decide
  unfold VG.Proof.Fe48.X86_64.P384.rawL
  by_cases h7 : i = 7
  · subst h7
    rw [ifT rfl]
    have h := readW_extract m (A + BitVec.ofNat 64 (o + 40)) (w := 64) (k := 2) (n := 6) (by decide)
    rw [Offset.add_add, show o + 40 + 2 = o + 6 * 7 by omega] at h
    rw [← show (8 * 6 : Nat) = 48 from rfl, ← h]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj,
      decide_true, Bool.true_and, tb j hj]
    by_cases h48 : j < 48
    · simp only [h48, decide_true, Bool.and_true, Bool.true_and]
    · simp only [h48, decide_false, Bool.and_false, Bool.false_and]
  · rw [ifF h7]
    have h := readW_extract m (A + BitVec.ofNat 64 (o + 6 * i)) (w := 64) (k := 0) (n := 6) (by decide)
    rw [show A + BitVec.ofNat 64 (o + 6 * i) + BitVec.ofNat 64 0 = A + BitVec.ofNat 64 (o + 6 * i) by simp] at h
    rw [← show (8 * 6 : Nat) = 48 from rfl, ← h]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
      tb j hj]
    by_cases h48 : j < 48
    · simp only [h48, decide_true, Bool.and_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
    · simp only [h48, decide_false, Bool.and_false, Bool.false_and]

theorem qword_zext0 (x : BitVec 48) : qword (x.zeroExtend 128) 0 = x.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [qword, hj]; omega

theorem qword_zext1 (x : BitVec 48) : qword (x.zeroExtend 128) 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_of_ge x _ (by omega), Bool.and_false]
  exact (BitVec.getLsbD_zero ..).symm

theorem xz64 (x : BitVec 64) : (x ^^^ 0) - 0 = x := by simp

theorem sel4_d8 : ∀ k < 4, VG.Proof.Poly1305.X86_64.Avx2.sel4 (216 : BitVec 8).toNat k = if k = 1 then 2 else if k = 2 then 1 else k := by
  decide

/-- Limb `i` from register `src`, its bytes `2 q` to `2 q + 5` those of the limb: `(x, ±y, 0, 0)`. -/
theorem limb_ok {s : State} {A : Addr} {i src q : Nat} {b : Bool} (hi : i < 8) (hq : q < 6)
    (hr : InRegions (s.rd ++ s.wr) (s.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)))) 32)
    (hmk : s.mem.readW (s.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)))) 256 = maskV q ++ maskV q)
    (hL : ∀ l < 2, (s.lane (Y src) l).extractLsb' (16 * q) 48 = s.mem.readW (A + BitVec.ofNat 64 (48 * l + 6 * i)) 48)
    (h10 : ∀ k < 4, qv s (v 10) k = if k = 1 then VG.Proof.Fe48.X86_64.sg b else 0) :
    WP isa (.block (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb i src (2 * q))) s fun t =>
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ k < 4, qv t (v i) k = VG.Proof.Fe48.X86_64.P384.limL s.mem A b i k) ∧ (∀ r < 32, r ≠ i → ∀ k, qv t (v r) k = qv s (v r) k) := by
  rw [show VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb i src (2 * q) =
    [.vbinLoad .vpshufb .l256 (Y i) (Y src) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q))),
      .vop (.vpermq (Y i) (Y i) 0xd8), .vop (.vbin .vpxor .l256 (Y i) (Y i) (Y 10)), .vop (.vbin .vpsubq .l256 (Y i) (Y i) (Y 10))] from rfl]
  refine vshufb (by omega) hr hq hmk fun t1 q1 => ?_
  refine VG.Proof.Fe48.X86_64.vprm (by omega) (by omega) fun t2 q2 => ?_
  refine VG.Proof.Fe48.X86_64.vxor (by omega) (by omega) (by decide) fun t3 q3 => ?_
  refine VG.Proof.Fe48.X86_64.vpsb (by omega) (by omega) (by decide) fun t4 q4 => WP.block_nil ?_
  have n10 : (10 : Nat) ≠ i := by omega
  have e10 : ∀ k, qv t3 (v 10) k = qv s (v 10) k := fun k => by
    rw [q3.old 10 (by decide) n10, q2.old 10 (by decide) n10, q1.old 10 (by decide) n10]
  have e2 : ∀ k, qv t2 (v 10) k = qv s (v 10) k := fun k => by
    rw [q2.old 10 (by decide) n10, q1.old 10 (by decide) n10]
  refine ⟨q4.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr)), q4.mem.trans (q3.mem.trans (q2.mem.trans q1.mem)),
    q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd)), q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr)), fun k hk => ?_,
    fun r hr hri k => by rw [q4.old r hr hri, q3.old r hr hri, q2.old r hr hri, q1.old r hr hri]⟩
  rw [q4.new k hk, q3.new k hk, q2.new k hk, e10, e2, q1.new _ (VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _), sel4_d8 k hk, h10 k hk]
  unfold VG.Proof.Fe48.X86_64.P384.limL
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl
  · simp only [show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte, Nat.zero_div, Nat.zero_mod]
    rw [qword_zext0, hL 0 (by decide), rawL_rd _ _ _ hi, xz64, Nat.mul_zero]
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    rw [show (2 : Nat) / 2 = 1 from rfl, show (2 : Nat) % 2 = 0 from rfl, qword_zext0, hL 1 (by decide), rawL_rd _ _ _ hi, Nat.mul_one]
  · simp only [show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [show (1 : Nat) / 2 = 0 from rfl, show (1 : Nat) % 2 = 1 from rfl, qword_zext1, xz64]
  · simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, show (3 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [show (3 : Nat) / 2 = 1 from rfl, show (3 : Nat) % 2 = 1 from rfl, qword_zext1, xz64]

theorem vp2i {s : State} {d a b : Nat} {is : List Instr} {Q : State → Prop} (hd : d < 16) {sel : BitVec 8}
    (k : ∀ t, Q1 d (fun k => qword (perm2Lanes (s.lane (Y a)) (s.lane (Y b)) sel (k / 2)) (k % 2)) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vperm2i128 (Y d) (Y a) (Y b) sel) :: is)) s Q :=
  q1_wp rfl (q1v hd (fun l => perm2Lanes (s.lane (Y a)) (s.lane (Y b)) sel l) fun _ _ => rfl) k

theorem rd128_q (m : Mem) (X : Addr) {k : Nat} (hk : k < 4) :
    qword (m.readW (X + BitVec.ofNat 64 (16 * (k / 2))) 128) (k % 2) = m.readW (X + BitVec.ofNat 64 (8 * k)) 64 := by
  have h := readW_extract m (X + BitVec.ofNat 64 (16 * (k / 2))) (w := 128) (k := 8 * (k % 2)) (n := 8) (by omega)
  rw [Offset.add_add, show 16 * (k / 2) + 8 * (k % 2) = 8 * k by omega] at h
  unfold qword
  rw [show 64 * (k % 2) = 8 * (8 * (k % 2)) by omega]
  exact h

theorem rd48 (m : Mem) (X : Addr) {o : Nat} (ho : o ≤ 10) :
    (m.readW X 128).extractLsb' (8 * o) 48 = m.readW (X + BitVec.ofNat 64 o) 48 :=
  readW_extract m X (w := 128) (k := o) (n := 6) (by omega)

/-- After the loads and lane moves: lane `l` of `ymm11`, `ymm12`, `ymm13` the bytes 0..15, 16..31 and 32..47 of coordinate
`l` at `A`, and the sign mask in quadword 1 of `ymm10`; and limbs `i < n` done. -/
structure CS (b : Bool) (A : Addr) (s₀ : State) (n : Nat) (t : State) : Prop where
  gpr : t.gpr = s₀.gpr
  mem : t.mem = s₀.mem
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  l11 : ∀ k < 4, qv t (v 11) k = qword (s₀.mem.readW (A + BitVec.ofNat 64 (48 * (k / 2))) 128) (k % 2)
  l12 : ∀ k < 4, qv t (v 12) k = qword (s₀.mem.readW (A + BitVec.ofNat 64 (48 * (k / 2) + 16)) 128) (k % 2)
  l13 : ∀ k < 4, qv t (v 13) k = qword (s₀.mem.readW (A + BitVec.ofNat 64 (48 * (k / 2) + 32)) 128) (k % 2)
  s10 : ∀ k < 4, qv t (v 10) k = if k = 1 then VG.Proof.Fe48.X86_64.sg b else 0
  lim : ∀ i < n, ∀ k < 4, qv t (v i) k = VG.Proof.Fe48.X86_64.P384.limL s₀.mem A b i k

theorem CS.next {b : Bool} {A : Addr} {s₀ t u : State} {n i : Nat} (h : CS b A s₀ n t) (hi : i < 8)
    (g : u.gpr = t.gpr) (m : u.mem = t.mem) (rd : u.rd = t.rd) (wr : u.wr = t.wr)
    (old : ∀ r < 32, r ≠ i → ∀ k, qv u (v r) k = qv t (v r) k) (hn : i = n)
    (new : ∀ k < 4, qv u (v i) k = VG.Proof.Fe48.X86_64.P384.limL s₀.mem A b i k) : CS b A s₀ (n + 1) u :=
  ⟨g.trans h.gpr, m.trans h.mem, rd.trans h.rd, wr.trans h.wr,
    fun k hk => by rw [old 11 (by decide) (by omega)]; exact h.l11 k hk,
    fun k hk => by rw [old 12 (by decide) (by omega)]; exact h.l12 k hk,
    fun k hk => by rw [old 13 (by decide) (by omega)]; exact h.l13 k hk,
    fun k hk => by rw [old 10 (by decide) (by omega)]; exact h.s10 k hk,
    fun j hj k hk => by
      by_cases hji : j = i
      · subst hji; exact new k hk
      · rw [old j (by omega) hji]; exact h.lim j (by omega) k hk⟩


theorem p30 (a b : Nat → BitVec 128) : perm2Lanes a b 0x30 0 = a 0 ∧ perm2Lanes a b 0x30 1 = b 1 := ⟨rfl, rfl⟩
theorem p21 (a b : Nat → BitVec 128) : perm2Lanes a b 0x21 0 = a 1 ∧ perm2Lanes a b 0x21 1 = b 0 := ⟨rfl, rfl⟩

theorem sel4_51 : ∀ k < 4, VG.Proof.Poly1305.X86_64.Avx2.sel4 (81 : BitVec 8).toNat k = if k = 1 then 0 else 1 := by decide

/-- The loads, the lane moves and the sign mask. -/
theorem prep_ok {base : Addr} {size : Nat} {b : Bool} (s : State) (hs : Scr s base size) (hE : EN + 96 ≤ size)
    (h9 : s.gpr .r9 = VG.Proof.Fe48.X86_64.sg b) :
    WP isa (.block [.vmovdquLoad .l256 (Y 0) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 0)),
    .vmovdquLoad .l256 (Y 1) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 32)), .vmovdquLoad .l256 (Y 2) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 64)),
    .vop (.vperm2i128 (Y 11) (Y 0) (Y 1) 0x30), .vop (.vperm2i128 (Y 12) (Y 0) (Y 2) 0x21), .vop (.vperm2i128 (Y 13) (Y 1) (Y 2) 0x30),
    .vop (.vmovq (Y 10) .r9), .vop (.vpermq (Y 10) (Y 10) 0x51)]) s (CS b (base + BitVec.ofNat 64 EN) s 0) := by
  have hn := hs.nowrap
  have ea (t : State) (g : t.gpr = s.gpr) (o : Nat) : t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi o) = base + BitVec.ofNat 64 o := by
    rw [VG.Proof.Fe48.X86_64.ea_at, g, hs.rdi]
  have rr (t : State) (g : t.gpr = s.gpr) (rd : t.rd = s.rd) (wr : t.wr = s.wr) (o : Nat) (ho : o + 32 ≤ 96) :
      InRegions (t.rd ++ t.wr) (t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + o))) 32 := by
    rw [ea t g, rd, wr]; exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  refine VG.Proof.Fe48.X86_64.vld (by decide) (rr s rfl rfl rfl 0 (by decide)) fun t1 q1 => ?_
  refine VG.Proof.Fe48.X86_64.vld (by decide) (rr t1 q1.gpr q1.rd q1.wr 32 (by decide)) fun t2 q2 => ?_
  have g2 := q2.gpr.trans q1.gpr
  refine VG.Proof.Fe48.X86_64.vld (by decide) (rr t2 g2 (q2.rd.trans q1.rd) (q2.wr.trans q1.wr) 64 (by decide)) fun t3 q3 => ?_
  have g3 := q3.gpr.trans g2
  have m3 : t3.mem = s.mem := q3.mem.trans (q2.mem.trans q1.mem)
  -- the loaded lanes
  have L (j : Nat) (hj : j < 3) (u : State) (hu : ∀ k < 4, qv u (v j) k = s.mem.readW (base + BitVec.ofNat 64 (EN + 32 * j) + BitVec.ofNat 64 (8 * k)) 64)
      {l : Nat} (hl : l < 2) : u.lane (Y j) l = s.mem.readW (base + BitVec.ofNat 64 (EN + 32 * j) + BitVec.ofNat 64 (16 * l)) 128 :=
    lane_of_qv (L := fun l => s.mem.readW (base + BitVec.ofNat 64 (EN + 32 * j) + BitVec.ofNat 64 (16 * l)) 128) (by omega)
      (fun k hk => (hu k hk).trans (rd128_q _ _ hk).symm) hl
  have u0 : ∀ k < 4, qv t3 (v 0) k = s.mem.readW (base + BitVec.ofNat 64 (EN + 32 * 0) + BitVec.ofNat 64 (8 * k)) 64 := fun k hk => by
    rw [q3.old 0 (by decide) (by decide), q2.old 0 (by decide) (by decide), q1.new k hk, ea s rfl]
  have u1 : ∀ k < 4, qv t3 (v 1) k = s.mem.readW (base + BitVec.ofNat 64 (EN + 32 * 1) + BitVec.ofNat 64 (8 * k)) 64 := fun k hk => by
    rw [q3.old 1 (by decide) (by decide), q2.new k hk, q1.mem, ea t1 q1.gpr]
  have u2 : ∀ k < 4, qv t3 (v 2) k = s.mem.readW (base + BitVec.ofNat 64 (EN + 32 * 2) + BitVec.ofNat 64 (8 * k)) 64 := fun k hk => by
    rw [q3.new k hk, q2.mem, q1.mem, ea t2 g2]
  refine vp2i (by decide) fun t4 q4 => ?_
  refine vp2i (by decide) fun t5 q5 => ?_
  refine vp2i (by decide) fun t6 q6 => ?_
  refine VG.Proof.Fe48.X86_64.vmvq (by decide) fun t7 q7 => ?_
  refine VG.Proof.Fe48.X86_64.vprm (by decide) (by decide) fun t8 q8 => WP.block_nil ?_
  have A3 : ∀ j < 3, ∀ l < 2, ∀ u : State, (∀ k, qv u (v j) k = qv t3 (v j) k) →
      u.lane (Y j) l = s.mem.readW (base + BitVec.ofNat 64 (EN + 32 * j) + BitVec.ofNat 64 (16 * l)) 128 := by
    intro j hj l hl u hu
    refine L j hj u (fun k hk => ?_) hl
    rw [hu k]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact u0 k hk
    · exact u1 k hk
    · exact u2 k hk
  have adr (j l : Nat) : base + BitVec.ofNat 64 (EN + 32 * j) + BitVec.ofNat 64 (16 * l) =
      base + BitVec.ofNat 64 EN + BitVec.ofNat 64 (32 * j + 16 * l) := by
    rw [Offset.add_add, Offset.add_add, Nat.add_assoc]
  have T3 : ∀ j < 3, ∀ l < 2, t3.lane (Y j) l = s.mem.readW (base + BitVec.ofNat 64 EN + BitVec.ofNat 64 (32 * j + 16 * l)) 128 :=
    fun j hj l hl => (A3 j hj l hl t3 fun _ => rfl).trans (by rw [adr])
  have T4 : ∀ j < 3, ∀ l < 2, t4.lane (Y j) l = s.mem.readW (base + BitVec.ofNat 64 EN + BitVec.ofNat 64 (32 * j + 16 * l)) 128 :=
    fun j hj l hl => (A3 j hj l hl t4 fun k => q4.old j (by omega) (by omega) k).trans (by rw [adr])
  have T5 : ∀ j < 3, ∀ l < 2, t5.lane (Y j) l = s.mem.readW (base + BitVec.ofNat 64 EN + BitVec.ofNat 64 (32 * j + 16 * l)) 128 :=
    fun j hj l hl => (A3 j hj l hl t5 fun k => by rw [q5.old j (by omega) (by omega), q4.old j (by omega) (by omega)]).trans (by rw [adr])
  have k2 : ∀ k < 4, k / 2 = 0 ∨ k / 2 = 1 := fun k hk => by omega
  refine ⟨q8.gpr.trans (q7.gpr.trans (q6.gpr.trans (q5.gpr.trans (q4.gpr.trans g3)))),
    q8.mem.trans (q7.mem.trans (q6.mem.trans (q5.mem.trans (q4.mem.trans m3)))),
    q8.rd.trans (q7.rd.trans (q6.rd.trans (q5.rd.trans (q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd)))))),
    q8.wr.trans (q7.wr.trans (q6.wr.trans (q5.wr.trans (q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr)))))),
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [q8.old 11 (by decide) (by decide), q7.old 11 (by decide) (by decide), q6.old 11 (by decide) (by decide),
      q5.old 11 (by decide) (by decide), q4.new k hk]
    rcases k2 k hk with h | h <;> rw [h]
    · rw [(p30 _ _).1, T3 0 (by decide) 0 (by decide)]
    · rw [(p30 _ _).2, T3 1 (by decide) 1 (by decide)]
  · rw [q8.old 12 (by decide) (by decide), q7.old 12 (by decide) (by decide), q6.old 12 (by decide) (by decide), q5.new k hk]
    rcases k2 k hk with h | h <;> rw [h]
    · rw [(p21 _ _).1, T4 0 (by decide) 1 (by decide)]
    · rw [(p21 _ _).2, T4 2 (by decide) 0 (by decide)]
  · rw [q8.old 13 (by decide) (by decide), q7.old 13 (by decide) (by decide), q6.new k hk]
    rcases k2 k hk with h | h <;> rw [h]
    · rw [(p30 _ _).1, T5 1 (by decide) 0 (by decide)]
    · rw [(p30 _ _).2, T5 2 (by decide) 1 (by decide)]
  · rw [q8.new k hk, q7.new _ (VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _), sel4_51 k hk]
    by_cases h1 : k = 1
    · rw [ifT h1, ifT h1, ifT rfl, q6.gpr, q5.gpr, q4.gpr, g3, h9]
    · rw [ifF h1, ifF h1, ifF (by decide)]

/-- One limb on the invariant. -/
theorem cs_limb {b : Bool} {A : Addr} {s₀ t : State} {n src q : Nat} (h : CS b A s₀ n t) (hn : n < 8) (hq : q < 6)
    (hr : InRegions (t.rd ++ t.wr) (t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)))) 32)
    (hmk : t.mem.readW (t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)))) 256 = maskV q ++ maskV q)
    (hL : ∀ l < 2, (t.lane (Y src) l).extractLsb' (16 * q) 48 = s₀.mem.readW (A + BitVec.ofNat 64 (48 * l + 6 * n)) 48) :
    WP isa (.block (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb n src (2 * q))) t (CS b A s₀ (n + 1)) :=
  WP.mono (limb_ok (A := A) (b := b) hn hq hr hmk (fun l hl => by rw [h.mem]; exact hL l hl) h.s10)
    fun _ ⟨g, m, rd, wr, new, old⟩ => h.next hn g m rd wr old rfl fun k hk => by rw [new k hk, h.mem]

/-- `vpalignr` into register `n`, then its limb. -/
theorem cs_alimb {b : Bool} {A : Addr} {s₀ t : State} {n a c : Nat} {sh : BitVec 8} (h : CS b A s₀ n t) (hn : n < 8)
    (hr : InRegions (t.rd ++ t.wr) (t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * 0)))) 32)
    (hmk : t.mem.readW (t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * 0)))) 256 = maskV 0 ++ maskV 0)
    (hL : ∀ l < 2, (alignRight (t.lane (Y a) l) (t.lane (Y c) l) sh).extractLsb' 0 48 = s₀.mem.readW (A + BitVec.ofNat 64 (48 * l + 6 * n)) 48) :
    WP isa (.block (.vop (.vpalignr .l256 (Y n) (Y a) (Y c) sh) :: VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb n n (2 * 0))) t (CS b A s₀ (n + 1)) := by
  refine valign (by omega) fun u qu => ?_
  have hu : CS b A s₀ n u := ⟨qu.gpr.trans h.gpr, qu.mem.trans h.mem, qu.rd.trans h.rd, qu.wr.trans h.wr,
    fun k hk => by rw [qu.old 11 (by decide) (by omega)]; exact h.l11 k hk,
    fun k hk => by rw [qu.old 12 (by decide) (by omega)]; exact h.l12 k hk,
    fun k hk => by rw [qu.old 13 (by decide) (by omega)]; exact h.l13 k hk,
    fun k hk => by rw [qu.old 10 (by decide) (by omega)]; exact h.s10 k hk,
    fun j hj k hk => by rw [qu.old j (by omega) (by omega)]; exact h.lim j hj k hk⟩
  have e : ∀ l < 2, u.lane (Y n) l = alignRight (t.lane (Y a) l) (t.lane (Y c) l) sh :=
    fun l hl => lane_of_qv (a := n) (L := fun l => alignRight (t.lane (Y a) l) (t.lane (Y c) l) sh) (by omega)
      (fun k hk => qu.new k hk) hl
  have eea : ∀ o, u.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi o) = t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi o) := fun o => by
    simp only [VG.Proof.Fe48.X86_64.ea_at, qu.gpr]
  exact cs_limb hu hn (q := 0) (src := n) (by decide) (by rw [qu.rd, qu.wr, eea]; exact hr) (by rw [qu.mem, eea]; exact hmk)
    (fun l hl => by rw [e l hl]; exact hL l hl)


theorem readW128 (m : Mem) (X : Addr) : m.readW X 128 = m.readW (X + BitVec.ofNat 64 8) 64 ++ m.readW X 64 := by
  have h0 := readW_extract m X (w := 128) (k := 0) (n := 8) (by decide)
  have h1 := readW_extract m X (w := 128) (k := 8) (n := 8) (by decide)
  rw [show X + BitVec.ofNat 64 0 = X by simp] at h0
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_append]
  by_cases h : j < 64
  · rw [ifT h, ← show (8 * 8 : Nat) = 64 from rfl, ← h0, BitVec.getLsbD_extractLsb']; simp [h]
  · have h1' : (m.readW X 128).extractLsb' 64 64 = m.readW (X + BitVec.ofNat 64 8) 64 := h1
    rw [ifF h, ← h1', BitVec.getLsbD_extractLsb']
    simp only [show j - 64 < 64 by omega, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

theorem mkW_odd : ∀ q < 6, VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW (4 * q + 1) = VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW 1 ∧
    VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW (4 * q + 3) = VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW 1 ∧
    VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW (4 * q + 2) = VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW (4 * q) := by decide

/-- Mask `q` in memory. -/
theorem mask_rd {base : Addr} {m : Mem} (hm : ∀ j < 24, m.readW (off base (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 8 * j)) 64 =
    BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW j)) {q : Nat} (hq : q < 6) :
    m.readW (base + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q))) 256 = maskV q ++ maskV q := by
  obtain ⟨o1, o3, o2⟩ := mkW_odd q hq
  have w (r : Nat) (hr : r < 4) : m.readW (base + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)) +
      BitVec.ofNat 64 (8 * r)) 64 = BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW (4 * q + r)) := by
    rw [Offset.add_add, show VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q) + 8 * r =
      VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 8 * (4 * q + r) by omega]
    exact hm _ (by omega)
  have w0 := w 0 (by decide)
  rw [show 8 * 0 = 0 from rfl, show base + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)) + BitVec.ofNat 64 0 =
    base + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)) by simp, Nat.add_zero] at w0
  have lo : m.readW (base + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q))) 128 = maskV q := by
    rw [readW128, w0, show (8 : Nat) = 8 * 1 from rfl, w 1 (by decide), o1, maskV, Nat.mul_comm 4 q]
  have hi : m.readW (base + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)) + BitVec.ofNat 64 16) 128 = maskV q := by
    rw [readW128, Offset.add_add, show (16 : Nat) = 8 * 2 from rfl, show 8 * 2 + 8 = 8 * 3 from rfl, w 2 (by decide), w 3 (by decide),
      o3, o2, maskV, Nat.mul_comm 4 q]
  rw [readW256, hi, lo]

theorem cs_lanes {b : Bool} {A : Addr} {s₀ t : State} {n : Nat} (h : CS b A s₀ n t) {l : Nat} (hl : l < 2) :
    t.lane (Y 11) l = s₀.mem.readW (A + BitVec.ofNat 64 (48 * l + 0)) 128 ∧
    t.lane (Y 12) l = s₀.mem.readW (A + BitVec.ofNat 64 (48 * l + 16)) 128 ∧
    t.lane (Y 13) l = s₀.mem.readW (A + BitVec.ofNat 64 (48 * l + 32)) 128 :=
  ⟨by rw [Nat.add_zero]; exact lane_of_qv (L := fun l => s₀.mem.readW (A + BitVec.ofNat 64 (48 * l)) 128) (by decide) h.l11 hl,
    lane_of_qv (L := fun l => s₀.mem.readW (A + BitVec.ofNat 64 (48 * l + 16)) 128) (by decide) h.l12 hl,
    lane_of_qv (L := fun l => s₀.mem.readW (A + BitVec.ofNat 64 (48 * l + 32)) 128) (by decide) h.l13 hl⟩

theorem hL_of {m : Mem} {A : Addr} {t : State} {r c : Nat} (hlane : ∀ l < 2, t.lane (Y r) l = m.readW (A + BitVec.ofNat 64 (48 * l + c)) 128)
    {q n : Nat} (hq : 2 * q ≤ 10) (he : c + 2 * q = 6 * n) :
    ∀ l < 2, (t.lane (Y r) l).extractLsb' (16 * q) 48 = m.readW (A + BitVec.ofNat 64 (48 * l + 6 * n)) 48 := fun l hl => by
  rw [hlane l hl, show 16 * q = 8 * (2 * q) by omega, rd48 _ _ hq, Offset.add_add, show 48 * l + c + 2 * q = 48 * l + 6 * n by omega]

theorem hA_of {m : Mem} {A : Addr} {t : State} {ra rc c : Nat}
    (ha : ∀ l < 2, t.lane (Y ra) l = m.readW (A + BitVec.ofNat 64 (48 * l + (c + 16))) 128)
    (hc : ∀ l < 2, t.lane (Y rc) l = m.readW (A + BitVec.ofNat 64 (48 * l + c)) 128) {sh n : Nat} (hsh : sh ≤ 26) (he : c + sh = 6 * n) :
    ∀ l < 2, (alignRight (t.lane (Y ra) l) (t.lane (Y rc) l) (BitVec.ofNat 8 sh)).extractLsb' 0 48 =
      m.readW (A + BitVec.ofNat 64 (48 * l + 6 * n)) 48 := fun l hl => by
  rw [ha l hl, hc l hl, show 48 * l + (c + 16) = 48 * l + c + 16 by omega, ← Offset.add_add, align_rd _ _ hsh, Offset.add_add,
    show 48 * l + c + sh = 48 * l + 6 * n by omega]

theorem t4Conv_eq : VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.t4Conv =
    ([.vmovdquLoad .l256 (Y 0) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 0)),
    .vmovdquLoad .l256 (Y 1) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 32)), .vmovdquLoad .l256 (Y 2) (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (EN + 64)),
    .vop (.vperm2i128 (Y 11) (Y 0) (Y 1) 0x30), .vop (.vperm2i128 (Y 12) (Y 0) (Y 2) 0x21), .vop (.vperm2i128 (Y 13) (Y 1) (Y 2) 0x30),
    .vop (.vmovq (Y 10) .r9), .vop (.vpermq (Y 10) (Y 10) 0x51)] : List Instr) ++
    (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 0 11 (2 * 0) ++ (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 1 11 (2 * 3) ++
    ((.vop (.vpalignr .l256 (Y 2) (Y 12) (Y 11) (BitVec.ofNat 8 12)) :: VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 2 2 (2 * 0)) ++
    (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 3 12 (2 * 1) ++ (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 4 12 (2 * 4) ++
    ((.vop (.vpalignr .l256 (Y 5) (Y 13) (Y 12) (BitVec.ofNat 8 14)) :: VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 5 5 (2 * 0)) ++
    (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 6 13 (2 * 2) ++ VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.cLimb 7 13 (2 * 5)))))))) := rfl

/-- The 12 words at `EN` as the limbs of `(x, ±y)` in `ymm0` to `ymm7`. -/
theorem conv_ok {base : Addr} {size : Nat} {b : Bool} (s : State) (hs : Scr s base size) (hE : EN + 96 ≤ size)
    (hM : VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 192 ≤ size) (h9 : s.gpr .r9 = VG.Proof.Fe48.X86_64.sg b)
    (hm : ∀ j < 24, s.mem.readW (off base (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 8 * j)) 64 =
      BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.mkW j)) :
    WP isa (.block VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.t4Conv) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      ∀ i < 8, ∀ k < 4, qv t (v i) k = VG.Proof.Fe48.X86_64.P384.limL s.mem (base + BitVec.ofNat 64 EN) b i k := by
  have hn := hs.nowrap
  have MR : ∀ n (t : State), CS b (base + BitVec.ofNat 64 EN) s n t → ∀ q < 6,
      InRegions (t.rd ++ t.wr) (t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)))) 32 ∧
      t.mem.readW (t.ea (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi (VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK + 16 * (2 * q)))) 256 = maskV q ++ maskV q := by
    intro n t h q hq
    rw [VG.Proof.Fe48.X86_64.ea_at, h.gpr, hs.rdi, h.rd, h.wr, h.mem]
    exact ⟨⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by unfold VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK at hM ⊢; omega)
      (by unfold VG.Impl.Fe48.X86_64.P384.Avx2.HComb4.MK at hM ⊢; omega)⟩, mask_rd hm hq⟩
  rw [t4Conv_eq, WP.block_append_iff]
  refine WP.mono (prep_ok s hs hE h9) fun t0 c0 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cs_limb c0 (by decide) (by decide) (MR _ _ c0 0 (by decide)).1 (MR _ _ c0 0 (by decide)).2
    (hL_of (fun l hl => (cs_lanes c0 hl).1) (by decide) (by decide))) fun t1 c1 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cs_limb c1 (by decide) (by decide) (MR _ _ c1 3 (by decide)).1 (MR _ _ c1 3 (by decide)).2
    (hL_of (fun l hl => (cs_lanes c1 hl).1) (by decide) (by decide))) fun t2 c2 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cs_alimb c2 (by decide) (MR _ _ c2 0 (by decide)).1 (MR _ _ c2 0 (by decide)).2
    (hA_of (c := 0) (fun l hl => (cs_lanes c2 hl).2.1) (fun l hl => (cs_lanes c2 hl).1) (by decide) (by decide))) fun t3 c3 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cs_limb c3 (by decide) (by decide) (MR _ _ c3 1 (by decide)).1 (MR _ _ c3 1 (by decide)).2
    (hL_of (fun l hl => (cs_lanes c3 hl).2.1) (by decide) (by decide))) fun t4 c4 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cs_limb c4 (by decide) (by decide) (MR _ _ c4 4 (by decide)).1 (MR _ _ c4 4 (by decide)).2
    (hL_of (fun l hl => (cs_lanes c4 hl).2.1) (by decide) (by decide))) fun t5 c5 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cs_alimb c5 (by decide) (MR _ _ c5 0 (by decide)).1 (MR _ _ c5 0 (by decide)).2
    (hA_of (c := 16) (fun l hl => (cs_lanes c5 hl).2.2) (fun l hl => (cs_lanes c5 hl).2.1) (by decide) (by decide))) fun t6 c6 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cs_limb c6 (by decide) (by decide) (MR _ _ c6 2 (by decide)).1 (MR _ _ c6 2 (by decide)).2
    (hL_of (fun l hl => (cs_lanes c6 hl).2.2) (by decide) (by decide))) fun t7 c7 => ?_
  refine WP.mono (cs_limb c7 (by decide) (by decide) (MR _ _ c7 5 (by decide)).1 (MR _ _ c7 5 (by decide)).2
    (hL_of (fun l hl => (cs_lanes c7 hl).2.2) (by decide) (by decide))) fun t8 c8 =>
    ⟨⟨c8.gpr, c8.mem, c8.rd, c8.wr⟩, fun i hi k hk => c8.lim i hi k hk⟩

end

end VG.Proof.Fe48.X86_64.P384.Avx2.SelT4
