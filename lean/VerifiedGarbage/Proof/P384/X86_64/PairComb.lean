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

end VG.Proof.P384.X86_64.Pairs
