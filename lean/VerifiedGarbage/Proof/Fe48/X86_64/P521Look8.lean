module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Fe48.X86_64.P521DuoRun
public import VerifiedGarbage.Proof.Fe48.X86_64.P521DuoColVal
public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
import VerifiedGarbage.Proof.Fe48.X86_64.P384CombSel
import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ZSym
import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Fe48.X86_64.Slots
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.Sha3.X86_64.Lines.Rounds
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: it builds alongside the chain's column steps

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's lookup, eight columns at a time

`P521Duo.lookCode` leaves, in quadword `i` of the planes, the table's entry that the digit of column `rbx - 1 + i`
(for `x`) or `rbx + i` (for `n`) chooses (`look_ok`), by a constant-time selection.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Duo

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.Duo VG.Impl.Fe48.X86_64.P521Duo
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Fe48.X86_64.Duo
open VG.Proof.Fe48.X86_64.P384.CombSel (vreg_inj qword_ternlog ternW ternW_bit)
open VG.Proof.Sha3.X86_64.Lines (vzqword_setVz qword_qwordLane)
open VG.Proof.Poly1305.X86_64.Avx2 (qword256_eq)
open VG.Proof.Mont (word)
open VG.Proof.P256.X86_64.Ifma (vm)
open VG.Proof.Weierstrass (Unch)

/-! ## Vector instructions, one at a time -/

/-- What a vector instruction leaves as it was: all but the vector registers. -/
structure VK (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  kreg : t.kreg = s.kreg

theorem VK.refl (s : State) : VK s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem VK.trans {s t u : State} (h : VK s t) (h' : VK t u) : VK s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.kreg.trans h.kreg⟩

theorem VK.ea {s t : State} (h : VK s t) (m : MemOp) : t.ea m = s.ea m := by simp only [State.ea, h.gpr]

theorem vk_setVz (s : State) (d : VReg) (a b c e : BitVec 128) : VK s (s.setVz d a b c e) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vk_setVy (s : State) (d : VReg) (v : BitVec 256) : VK s (s.setVy d v) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `zmm n` holds the quadwords `E n`. -/
def RZ (s : State) (E : Nat → Nat → BitVec 64) : Prop := ∀ n < 32, ∀ j < 8, s.vzqword (vreg n) j = E n j

/-- Every bit is `b`. -/
def allB (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

section Ops
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {d a b : Nat} {is : List Instr} {P : State → Prop}

theorem m2 (j : Nat) : j % 2 < 2 := Nat.mod_lt _ (by decide)

/-- An instruction that writes the lanes `f` to `vreg d`. -/
theorem stZ {i : Instr} (hd : d < 32) (f : Nat → BitVec 128) (hx : exec i s = some (s.setVz (vreg d) (f 0) (f 1) (f 2) (f 3)))
    {v : Nat → BitVec 64} (hv : ∀ j < 8, qword (f (j / 2)) (j % 2) = v j) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d v) → WP isa (.block is) t P) : WP isa (.block (i :: is)) s P :=
  WP.block_cons_iff.2 ⟨_, hx, k _ (h0.trans (vk_setVz ..)) fun n hn j hj => by
    rw [vzqword_setVz _ _ _ _ hj, upd]
    by_cases e : n = d
    · rw [ite_eq_left ((vreg_inj hn hd).2 e), ite_eq_left e]; exact hv j hj
    · rw [ite_eq_right (fun h => e ((vreg_inj hn hd).1 h)), ite_eq_right e]; exact h n hn j hj⟩

theorem stShr (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d fun j => E a j >>> (E b j).toNat) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vvar .vpsrlvq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  stZ hd (fun i => VVarOp.eval .vpsrlvq (s.vz (vreg a) i) (s.vz (vreg b) i)) rfl (fun j hj => by
    refine (qword_vvar (· >>> ·) (fun x n hn => BitVec.ushiftRight_eq_zero hn) _ _ (m2 j)).trans ?_
    exact congr (congrArg _ (h a ha j hj)) (congrArg _ (h b hb j hj))) h0 h k

theorem stShl (n : BitVec 8) (hn : n.toNat ≤ 63) (hd : d < 32) (ha : a < 32) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d fun j => E a j <<< n.toNat) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.shift .vpsllq (vreg d) (vreg a) n) :: is)) s P :=
  stZ hd (fun i => XShiftOp.eval .psllq (s.vz (vreg a) i) n) rfl (fun j hj => by
    rw [VG.X86_64.StraightY.qword_psllq _ hn (m2 j)]
    exact congrArg (fun x : BitVec 64 => x <<< n.toNat) (h a ha j hj)) h0 h k

theorem stSra (hd : d < 32) (ha : a < 32) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d fun j => (E a j).sshiftRight 63) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vpsraq (vreg d) (vreg a) 63) :: is)) s P :=
  stZ hd (fun i => sraQwords (s.vz (vreg a) i) 63) rfl (fun j hj => by
    rw [VG.Proof.P256.X86_64.Ifma.qword_sraq _ (by decide) (m2 j)]
    exact congrArg (BitVec.sshiftRight · 63) (h a ha j hj)) h0 h k

theorem stMov (hd : d < 32) (ha : a < 32) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d (E a)) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vmovdqa64 (vreg d) (vreg a)) :: is)) s P :=
  stZ hd (fun i => s.vz (vreg a) i) rfl (fun j hj => h a ha j hj) h0 h k

theorem stSub (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d fun j => E a j - E b j) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.bin .vpsubq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  stZ hd (fun i => XBinOp.eval .psubq (s.vz (vreg a) i) (s.vz (vreg b) i)) rfl (fun j hj => by
    rw [VG.Proof.X25519.X86_64.Ifma.qword_psubq _ _ (m2 j)]
    exact congr (congrArg _ (h a ha j hj)) (h b hb j hj)) h0 h k

private theorem mux_eq (a b c : BitVec 64) (g : Bool) (hc : c = allB g) : ternW a b c 0xD8 = if g then b else a := by
  subst hc
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ternW_bit _ _ _ _ hi]
  cases g
  · rw [show (allB false).getLsbD i = false from BitVec.getLsbD_zero, ite_eq_right (by decide)]
    cases a.getLsbD i <;> cases b.getLsbD i <;> decide
  · rw [show (allB true).getLsbD i = true by rw [allB, ite_eq_left rfl, BitVec.getLsbD_allOnes]; exact decide_eq_true hi,
      ite_eq_left rfl]
    cases a.getLsbD i <;> cases b.getLsbD i <;> decide

/-- `vpternlogq` as a choice by the mask in `vreg b`. -/
theorem stMux (hd : d < 32) (ha : a < 32) (hb : b < 32) (g : Nat → Bool) (hg : ∀ j < 8, E b j = allB (g j)) (h0 : VK s₀ s)
    (h : RZ s E) (k : ∀ t, VK s₀ t → RZ t (upd E d fun j => if g j then E a j else E d j) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vpternlogq (vreg d) (vreg a) (vreg b) 0xD8) :: is)) s P :=
  stZ hd (fun i => ternlog (s.vz (vreg d) i) (s.vz (vreg a) i) (s.vz (vreg b) i) 0xD8) rfl (fun j hj => by
    have ed : qword (s.vz (vreg d) (j / 2)) (j % 2) = E d j := h d hd j hj
    have ea : qword (s.vz (vreg a) (j / 2)) (j % 2) = E a j := h a ha j hj
    have eb : qword (s.vz (vreg b) (j / 2)) (j % 2) = E b j := h b hb j hj
    rw [qword_ternlog _ _ _ _ (m2 j), ed, ea, eb, mux_eq _ _ _ _ (hg j hj)]) h0 h k

theorem stPerm2 (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d fun j =>
      if (E d j).toNat % 16 < 8 then E a ((E d j).toNat % 16) else E b ((E d j).toNat % 16 - 8)) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vpermi2q (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  stZ hd (qwordLane (s.vperm2Qword (vreg d) (vreg a) (vreg b))) rfl (fun j hj => by
    rw [qword_qwordLane]
    simp only [State.vperm2Qword, h d hd j hj]
    have := Nat.mod_lt (E d j).toNat (show 16 > 0 by decide)
    split
    · exact h _ ha _ ‹_›
    · exact h _ hb _ (by omega)) h0 h k

theorem stLd {m : MemOp} (hd : d < 32) (hr : InRegions (s.rd ++ s.wr) (s.ea m) 64) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d fun j => s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * j)) 64) → WP isa (.block is) t P) :
    WP isa (.block (.e5Load (vreg d) m :: is)) s P :=
  stZ hd (fun i => (s.mem.readW (s.ea m) 512).extractLsb' (128 * i) 128)
    (by simp only [exec, State.load512, hr, ite_true, Option.map_some]) (fun j hj => qword_load _ _ hj) h0 h k

theorem stBc {m : MemOp} (hd : d < 32) (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ t, VK s₀ t → RZ t (upd E d fun _ => s.mem.readW (s.ea m) 64) → WP isa (.block is) t P) :
    WP isa (.block (.emem .vpbroadcastq (vreg d) m :: is)) s P :=
  stZ hd (EMemOp.lane .vpbroadcastq s (vreg d) ((s.mem.readW (s.ea m) 64).setWidth 512))
    (by simp only [exec, EMemOp.align, EMemOp.bytes, State.loadZ, Nat.mod_one, hr, ite_true, Option.map_some])
    (fun j _ => by
      simp only [EMemOp.lane, BitVec.setWidth_setWidth_of_le _ (show 64 ≤ 512 by decide), BitVec.setWidth_eq]
      rw [VG.X86_64.StraightY.qword_app _ _ (m2 j), ite_self]) h0 h k

/-- 32 bytes loaded to each half of a register. -/
theorem stLd2 {m n : MemOp} (hd : d < 32) (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32) (hr' : InRegions (s.rd ++ s.wr) (s.ea n) 32)
    (h0 : VK s₀ s) (h : RZ s E) (k : ∀ t, VK s₀ t → RZ t (upd E d fun j => if j < 4 then
      s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * j)) 64 else s.mem.readW (s.ea n + BitVec.ofNat 64 (8 * (j - 4))) 64) →
      WP isa (.block is) t P) :
    WP isa (.block (.evLoad (vreg d) m :: .e5InsertLoad (vreg d) (vreg d) n 1 :: is)) s P := by
  have K := vk_setVy s (vreg d) (s.mem.readW (s.ea m) 256)
  refine WP.block_cons_iff.2 ⟨s.setVy (vreg d) (s.mem.readW (s.ea m) 256),
    by simp only [exec, State.load256, hr, ite_true, Option.map_some], ?_⟩
  refine stZ (E := upd E d fun j => if j < 4 then s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * j)) 64 else 0)
    (v := fun j => if j < 4 then s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * j)) 64 else
      s.mem.readW (s.ea n + BitVec.ofNat 64 (8 * (j - 4))) 64) hd
    (insert64x4 ((s.setVy (vreg d) (s.mem.readW (s.ea m) 256)).vz (vreg d)) (s.mem.readW (s.ea n) 256) 1) ?_ (fun j hj => ?_)
    (h0.trans K) (fun r hr j hj => ?_) fun t h1 h2 => k t h1 fun r hr j hj => ?_
  · generalize s.setVy (vreg d) (s.mem.readW (s.ea m) 256) = u at K ⊢
    simp only [exec, State.load256, K.ea, K.mem, K.rd, K.wr, hr', ite_true, Option.map_some]
  · rw [insert64x4, ite_eq_left (by decide)]
    by_cases h4 : j < 4
    · rw [ite_eq_left (by omega), vz_setVy _ _ _ _ (by omega), ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left h4,
        ← VG.Proof.Fe48.X86_64.qword256_readW _ _ h4, qword256_eq]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h4, ← VG.Proof.Fe48.X86_64.qword256_readW _ _ (by omega), qword256_eq,
        show j / 2 - 2 = (j - 4) / 2 by omega, show j % 2 = (j - 4) % 2 by omega]; rfl
  · simp only [State.vzqword, zqwordOf, upd]
    rw [vz_setVy _ _ _ _ (by omega)]
    by_cases e : r = d
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases h4 : j < 4
      · rw [ite_eq_left (by omega), ite_eq_left h4, ← VG.Proof.Fe48.X86_64.qword256_readW _ _ h4, qword256_eq]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right h4]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [qword]
    · rw [ite_eq_right (fun h => e ((vreg_inj hr hd).1 h)), ite_eq_right e]; exact h r hr j hj
  · rw [h2 r hr j hj]; simp only [upd]; split <;> rfl

theorem stSt {m : MemOp} (hw : InRegions s.wr (s.ea m) 64)
    (k : ∀ v : BitVec 512, (∀ j < 8, v.extractLsb' (8 * (8 * j)) (8 * 8) = s.vzqword (vreg a) j) →
      WP isa (.block is) { s with mem := s.mem.writeW (s.ea m) v } P) :
    WP isa (.block (.e5Store m (vreg a) :: is)) s P :=
  WP.block_cons_iff.2 ⟨_, by simp only [exec, State.store512, hw, ite_true],
    k _ fun j hj => qword_cat4 (s.vz (vreg a)) hj⟩

end Ops

/-! ## One limb -/

theorem pick8 {α : Type} (R : Nat → Nat → α) (x : Nat) :
    (if x.testBit 4 then
      (if x % 16 < 8 then (if x % 16 < 4 then R 4 (x % 16) else R 5 (x % 16 - 4))
        else (if x % 16 - 8 < 4 then R 6 (x % 16 - 8) else R 7 (x % 16 - 8 - 4)))
      else (if x % 16 < 8 then (if x % 16 < 4 then R 0 (x % 16) else R 1 (x % 16 - 4))
        else (if x % 16 - 8 < 4 then R 2 (x % 16 - 8) else R 3 (x % 16 - 8 - 4)))) = R (x % 32 / 4) (x % 32 % 4) := by
  have hb : x.testBit 4 = true ↔ x / 16 % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true_iff
  repeat' split
  all_goals
    rename_i h1 h2 h3
    rw [hb] at h1
    exact congr (congrArg R (by omega)) (by omega)

/-- `lookSel`: quadword `j` of `vreg d` is the entry that `I j` chooses. -/
theorem sel_ok {t : List Nat} {ix sg d : Nat} {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}
    (hix : 27 ≤ ix ∧ ix < 32) (hsg : 27 ≤ sg ∧ sg < 32) (hd : 20 ≤ d ∧ d < 22) (I : Nat → BitVec 64)
    (hI : ∀ j < 8, E ix j = I j) (hS : ∀ j < 8, E sg j = allB ((I j).toNat.testBit 4))
    (hr : ∀ i < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .r11 + BitVec.ofNat 64 (t.getD i 0)) 32) (h0 : VK s₀ s) (h : RZ s E)
    (k : ∀ u E', VK s₀ u → RZ u E' → (∀ n, n < 16 ∨ 20 ≤ n → n ≠ 22 → n ≠ d → E' n = E n) →
      (∀ j < 8, E' d j = s₀.mem.readW (s₀.gpr .r11 + BitVec.ofNat 64 (t.getD ((I j).toNat % 32 / 4) 0) +
        BitVec.ofNat 64 (8 * ((I j).toNat % 32 % 4))) 64) → WP isa (.block is) u P) :
    WP isa (.block (lookSel t ix sg d ++ is)) s P := by
  have hr' : ∀ {u : State}, VK s₀ u → ∀ i < 8, InRegions (u.rd ++ u.wr) (u.ea (at_ .r11 (t.getD i 0))) 32 := fun hu i hi => by
    rw [hu.rd, hu.wr, hu.ea]; exact hr i hi
  refine stLd2 (d := 16) (by decide) (hr' h0 0 (by decide)) (hr' h0 1 (by decide)) h0 h fun s1 h1 r1 => ?_
  refine stLd2 (d := 17) (by decide) (hr' h1 2 (by decide)) (hr' h1 3 (by decide)) h1 r1 fun s2 h2 r2 => ?_
  refine stLd2 (d := 18) (by decide) (hr' h2 4 (by decide)) (hr' h2 5 (by decide)) h2 r2 fun s3 h3 r3 => ?_
  refine stLd2 (d := 19) (by decide) (hr' h3 6 (by decide)) (hr' h3 7 (by decide)) h3 r3 fun s4 h4 r4 => ?_
  refine stMov (d := d) (a := ix) (by omega) hix.2 h4 r4 fun s5 h5 r5 => ?_
  refine stMov (d := 22) (a := ix) (by decide) hix.2 h5 r5 fun s6 h6 r6 => ?_
  refine stPerm2 (d := d) (a := 16) (b := 17) (by omega) (by decide) (by decide) h6 r6 fun s7 h7 r7 => ?_
  refine stPerm2 (d := 22) (a := 18) (b := 19) (by decide) (by decide) (by decide) h7 r7 fun s8 h8 r8 => ?_
  refine stMux (d := d) (a := 22) (b := sg) (by omega) (by decide) hsg.2 (fun j => (I j).toNat.testBit 4) (fun j hj => ?_)
    h8 r8 fun s9 h9 r9 => ?_
  · simp only [upd, show sg ≠ d by omega, show sg ≠ 22 by omega, show sg ≠ 16 by omega, show sg ≠ 17 by omega,
      show sg ≠ 18 by omega, show sg ≠ 19 by omega, ↓reduceIte]
    exact hS j hj
  refine k s9 _ h9 r9 (fun n a b c => ?_) fun j hj => ?_
  · simp only [upd, b, c, show n ≠ 16 by omega, show n ≠ 17 by omega, show n ≠ 18 by omega, show n ≠ 19 by omega, ↓reduceIte]
  · refine Eq.trans ?_ (pick8 (fun a b => s₀.mem.readW (s₀.gpr .r11 + BitVec.ofNat 64 (t.getD a 0) + BitVec.ofNat 64 (8 * b)) 64)
      (I j).toNat)
    simp only [upd, show ix ≠ d by omega, show ix ≠ 16 by omega, show ix ≠ 17 by omega,
      show ix ≠ 18 by omega, show ix ≠ 19 by omega, show d ≠ 22 by omega, show (22 : Nat) ≠ d by omega, show (16 : Nat) ≠ d by omega,
      show (17 : Nat) ≠ d by omega, show (18 : Nat) ≠ d by omega, show (19 : Nat) ≠ d by omega, ↓reduceIte, hI j hj,
      Nat.reduceEqDiff, h0.mem, h0.ea, h1.mem, h1.ea, h2.mem, h2.ea, h3.mem, h3.ea]
    rfl

/-! ## The eleven limbs -/

/-- What the lookup writes: the planes. -/
def zL : List (Nat × Nat) := [(NB, 704), (XB, 704)]

/-- A slot is in the working space and apart from the planes. -/
def SlOk (a : Nat) : Prop := a + 352 ≤ 16384 ∧ (a + 352 ≤ NB ∨ NB + 704 ≤ a) ∧ (a + 352 ≤ XB ∨ XB + 704 ≤ a)

instance (a : Nat) : Decidable (SlOk a) := by unfold SlOk; infer_instance

/-- The table's slots are. -/
def TOk (tab : List (Nat × Nat)) : Prop := ∀ i < 8, SlOk (tab.getD i (0, 0)).1 ∧ SlOk (tab.getD i (0, 0)).2

/-- Limb `l` of the entry that the digit `v` chooses, in the slots `f`. -/
def entW (m : Mem) (W : Addr) (tab : List (Nat × Nat)) (f : Nat × Nat → Nat) (v l : Nat) : BitVec 64 :=
  word m W (f (tab.getD (v % 32 / 4) (0, 0)) + 32 * l + 8 * (v % 32 % 4))

/-- What the lookup leaves for `n`. -/
def nW (m : Mem) (W : Addr) (tab : List (Nat × Nat)) (cs v l : Nat) : BitVec 64 :=
  if v.testBit 5 then entW m W tab (·.2) v l else word m W (cs + 8 + 32 * l) - entW m W tab (·.2) v l

theorem getD_map (tab : List (Nat × Nat)) (f : Nat × Nat → Nat) (hf : f (0, 0) = 0) (i : Nat) :
    (tab.map f).getD i 0 = f (tab.getD i (0, 0)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tab[i]? <;> simp [hf]

/-- After the lookup of `11 - n` limbs, for the digits `I` (for `x`) and `J` (for `n`). -/
structure LkI (s₀ : State) (tab : List (Nat × Nat)) (cs : Nat) (I J : Nat → BitVec 64) (n : Nat) (t : State) : Prop where
  gpr : ∀ r, r ≠ .rcx → r ≠ .r9 → r ≠ .r11 → t.gpr r = s₀.gpr r
  r11 : t.gpr .r11 = s₀.gpr .rdi + BitVec.ofNat 64 (32 * (11 - n))
  r9 : t.gpr .r9 = s₀.gpr .rdi + BitVec.ofNat 64 (XB + 64 * (11 - n))
  rcx : t.gpr .rcx = BitVec.ofNat 64 n
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  kreg : t.kreg = s₀.kreg
  mem : Unch (s₀.gpr .rdi) zL s₀.mem t.mem
  low : ∀ r < 16, ∀ j < 8, t.vzqword (vreg r) j = s₀.vzqword (vreg r) j
  z30 : ∀ j < 8, t.vzqword (vreg 30) j = I j
  z28 : ∀ j < 8, t.vzqword (vreg 28) j = allB ((I j).toNat.testBit 4)
  z31 : ∀ j < 8, t.vzqword (vreg 31) j = J j
  z29 : ∀ j < 8, t.vzqword (vreg 29) j = allB ((J j).toNat.testBit 4)
  z27 : ∀ j < 8, t.vzqword (vreg 27) j = allB ((J j).toNat.testBit 5)
  x : ∀ l < 11 - n, ∀ j < 8, word t.mem (s₀.gpr .rdi) (XB + 64 * l + 8 * j) =
    entW s₀.mem (s₀.gpr .rdi) tab (·.1) (I j).toNat l
  n : ∀ l < 11 - n, ∀ j < 8, word t.mem (s₀.gpr .rdi) (NB + 64 * l + 8 * j) =
    nW s₀.mem (s₀.gpr .rdi) tab cs (J j).toNat l

/-- The pointers' and the count's steps. -/
theorem lkAlu_ok (s : State) {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 11) (hc : s.gpr .rcx = BitVec.ofNat 64 n) :
    WP isa (.block [.alu .add .r11 (.imm 32), .alu .add .r9 (.imm 64), .alu .sub .rcx (.imm 1)]) s fun t =>
      t.gpr .r11 = s.gpr .r11 + 32 ∧ t.gpr .r9 = s.gpr .r9 + 64 ∧ t.gpr .rcx = BitVec.ofNat 64 (n - 1) ∧
      t.zf = some (decide (n - 1 = 0)) ∧ (∀ r, r ≠ .rcx → r ≠ .r9 → r ≠ .r11 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧ ∀ r k, t.vzqword r k = s.vzqword r k := by
  have e1 : BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]; omega
  have e2 : (BitVec.ofNat 64 (n - 1) == 0) = decide (n - 1 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this; omega
    · intro h; rw [h]; rfl
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩⟩
  refine ⟨rfl, rfl, ?_, ?_, fun r h1 h2 h3 => ?_, rfl, rfl, rfl, rfl, fun r k => by cases r <;> rfl⟩
  · show s.gpr .rcx - 1 = _
    rw [hc, e1]
  · show some (s.gpr .rcx - 1 == 0) = _
    rw [hc, e1, e2]
  · cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3

theorem wd (m : Mem) (W : Addr) (d : Nat) : word m W d = m.readW (W + BitVec.ofNat 64 d) 64 := rfl

theorem vzq_mem (s : State) (m : Mem) (r : VReg) (j : Nat) : State.vzqword { s with mem := m } r j = s.vzqword r j := by
  cases r <;> rfl

theorem ea_n : ∀ i < 11, BitVec.ofNat 64 (XB + 64 * i) + BitVec.ofInt 64 (-((XB - NB : Nat) : Int)) = BitVec.ofNat 64 (NB + 64 * i) := by
  decide

theorem in32 {rs ws : List Region} {W : Addr} (hw : ∀ d, d + 64 ≤ 16384 → InRegions ws (W + BitVec.ofNat 64 d) 64) {d n : Nat}
    (h : d + n ≤ 16384) (hn : 0 < n) (hn' : n ≤ 64) : InRegions (rs ++ ws) (W + BitVec.ofNat 64 d) n := by
  refine inReg_right ?_
  by_cases h' : d + 64 ≤ 16384
  · have := inside (d := 0) (hw d h') (show 0 + n ≤ 64 by omega) hn
    rwa [BitVec.add_zero] at this
  · have := inside (d := d - 16320) (n := n) (hw 16320 (by decide)) (by omega) hn
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16320 + (d - 16320) = d by omega] at this

theorem limb_ok {tab : List (Nat × Nat)} {cs : Nat} (hT : TOk tab) (hcs : SlOk cs) {I J : Nat → BitVec 64} {s₀ t : State}
    (hw : ∀ d, d + 64 ≤ 16384 → InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofNat 64 d) 64) {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 11)
    (h : LkI s₀ tab cs I J n t) :
    WP isa (.block (lookLimb tab (cs + 8) ++ ([.alu .add .r11 (.imm 32), .alu .add .r9 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr))) t
      fun u => LkI s₀ tab cs I J (n - 1) u ∧ u.zf = some (decide (n - 1 = 0)) := by
  generalize hW : s₀.gpr .rdi = W at hw
  obtain ⟨i, rfl⟩ : ∃ i, n = 11 - i := ⟨11 - n, by omega⟩
  have hi : i < 11 := by omega
  have ei : 11 - (11 - i) = i := by omega
  have h11 : t.gpr .r11 = W + BitVec.ofNat 64 (32 * i) := by rw [h.r11, hW, ei]
  have h9 : t.gpr .r9 = W + BitVec.ofNat 64 (XB + 64 * i) := by rw [h.r9, hW, ei]
  have hm := h.mem
  rw [hW] at hm
  have rd8 : ∀ {a : Nat}, SlOk a → ∀ {j : Nat}, j < 4 → word t.mem W (a + 32 * i + 8 * j) = word s₀.mem W (a + 32 * i + 8 * j) :=
    fun {a} ha {j} hj => hm.word (fun w hw' => by
      obtain ⟨h1, h2, h3⟩ := ha
      simp only [zL, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp only <;> omega) (by have := ha.1; omega)
  have ein : ∀ {a : Nat}, SlOk a → InRegions (t.rd ++ t.wr) (t.gpr .r11 + BitVec.ofNat 64 a) 32 := fun {a} ha => by
    rw [h11, BitVec.add_assoc, ← BitVec.ofNat_add, h.rd, h.wr]
    exact in32 hw (by have := ha.1; omega) (by decide) (by decide)
  have rdE : ∀ (a j : Nat), t.mem.readW (t.gpr .r11 + BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) 64 = word t.mem W (a + 32 * i + 8 * j) :=
    fun a j => by
      rw [h11, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, wd]
      exact congrArg (fun n => t.mem.readW (W + BitVec.ofNat 64 n) 64) (by omega)
  simp only [lookLimb, List.append_assoc]
  refine sel_ok (ix := 30) (sg := 28) (d := 20) (E := fun n j => t.vzqword (vreg n) j) (by decide) (by decide) (by decide) I h.z30
    h.z28 (fun j hj => by rw [getD_map _ _ rfl]; exact ein (hT j hj).1) (VK.refl _) (fun _ _ _ _ => rfl) fun s1 E1 h1 r1 f1 x1 => ?_
  refine sel_ok (ix := 31) (sg := 29) (d := 21) (by decide) (by decide) (by decide) J
    (fun j hj => by rw [f1 31 (.inr (by decide)) (by decide) (by decide)]; exact h.z31 j hj)
    (fun j hj => by rw [f1 29 (.inr (by decide)) (by decide) (by decide)]; exact h.z29 j hj)
    (fun j hj => by rw [getD_map _ _ rfl]; exact ein (hT j hj).2) h1 r1 fun s2 E2 h2 r2 f2 x2 => ?_
  simp only [List.cons_append, List.nil_append]
  have hbias : t.ea (at_ .r11 (cs + 8)) = W + BitVec.ofNat 64 (cs + 8 + 32 * i) := by
    show t.gpr .r11 + BitVec.ofNat 64 (cs + 8) = _
    rw [h11, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  refine stBc (d := 23) (by decide) (by
    rw [h2.rd, h2.wr, h2.ea, hbias, h.rd, h.wr]; exact in32 hw (by have := hcs.1; omega) (by decide) (by decide)) h2 r2 fun s3 h3 r3 => ?_
  refine stSub (d := 23) (a := 23) (b := 21) (by decide) (by decide) (by decide) h3 r3 fun s4 h4 r4 => ?_
  refine stMux (d := 23) (a := 21) (b := 27) (by decide) (by decide) (by decide) (fun j => (J j).toNat.testBit 5) (fun j hj => ?_)
    h4 r4 fun s5 h5 r5 => ?_
  · simp only [upd, Nat.reduceEqDiff, ↓reduceIte]
    rw [f2 27 (.inr (by decide)) (by decide) (by decide), f1 27 (.inr (by decide)) (by decide) (by decide)]; exact h.z27 j hj
  have a1 : s5.ea (at_ .r9 0) = W + BitVec.ofNat 64 (XB + 64 * i) := by
    show s5.gpr .r9 + BitVec.ofNat 64 0 = _
    rw [h5.gpr, h9, BitVec.add_zero]
  have a2 : s5.ea { base := .r9, disp := -((XB - NB : Nat) : Int) } = W + BitVec.ofNat 64 (NB + 64 * i) := by
    show s5.gpr .r9 + BitVec.ofInt 64 (-((XB - NB : Nat) : Int)) = _
    rw [h5.gpr, h9, BitVec.add_assoc, ea_n i hi]
  have w5 : s5.wr = s₀.wr := h5.wr.trans h.wr
  refine stSt (by rw [a1, w5]; exact hw _ (by unfold XB; omega)) fun v1 hv1 => ?_
  have a3 : InRegions s5.wr (s5.ea { base := .r9, disp := -((XB - NB : Nat) : Int) }) 64 := by
    rw [a2, w5]; exact hw _ (by unfold NB; omega)
  refine stSt a3 fun v2 hv2 => ?_
  generalize hM : Mem.writeW _ _ v2 = M
  have hM' : M = (t.mem.writeW (W + BitVec.ofNat 64 (XB + 64 * i)) v1).writeW (W + BitVec.ofNat 64 (NB + 64 * i)) v2 := by
    rw [← hM, ← a1, ← a2, ← h5.mem]; rfl
  refine WP.mono (lkAlu_ok _ (n := 11 - i) (by omega) (by omega) (show s5.gpr .rcx = _ by rw [h5.gpr, h.rcx]))
    fun u ⟨u11, u9, uc, uz, ug, um, ud, uw, uk, uv⟩ => ⟨?_, uz⟩
  have hz : ∀ r, r < 16 ∨ 20 ≤ r → r < 32 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → ∀ j < 8, u.vzqword (vreg r) j = t.vzqword (vreg r) j :=
    fun r h20 h32 n20 n21 n22 n23 j hj => by
      rw [uv]
      refine (show _ = s5.vzqword (vreg r) j from vzq_mem _ _ _ _).trans ?_
      rw [r5 r h32 j hj]
      simp only [upd, n23, ↓reduceIte]
      rw [f2 r h20 n22 n21, f1 r h20 n22 n20]
  have bd : ∀ {b l j : Nat}, b = XB ∨ b = NB → l < 11 → j < 8 → b + 64 * l + 8 * j + 8 ≤ 16384 := fun hb _ _ => by
    rcases hb with rfl | rfl <;> simp only [XB, NB] <;> omega
  have w1 : ∀ j < 8, word M W (XB + 64 * i + 8 * j) = s5.vzqword (vreg 20) j := fun j hj => by
    rw [hM', wd, Mem.readW_writeW_sep (Offset.sep W (by unfold XB NB; omega) (by unfold XB; omega) (by unfold NB; omega)) (by decide),
      BitVec.ofNat_add _ (8 * j), ← BitVec.add_assoc]
    exact (readW_writeW_inside _ _ _ (k := 8 * j) (n := 8) (by omega) (by decide)).trans (hv1 j hj)
  have w2 : ∀ j < 8, word M W (NB + 64 * i + 8 * j) = s5.vzqword (vreg 23) j := fun j hj => by
    rw [hM', wd, BitVec.ofNat_add _ (8 * j), ← BitVec.add_assoc]
    refine (readW_writeW_inside _ _ _ (k := 8 * j) (n := 8) (by omega) (by decide)).trans ((hv2 j hj).trans (vzq_mem _ _ _ _))
  have w3 : ∀ b l j : Nat, b = XB ∨ b = NB → l < i → j < 8 → word M W (b + 64 * l + 8 * j) = word t.mem W (b + 64 * l + 8 * j) :=
    fun b l j hb hl hj => by
      have := bd hb (show l < 11 by omega) hj
      rw [hM', wd, Mem.readW_writeW_sep (Offset.sep W (by rcases hb with rfl | rfl <;> simp only [XB, NB] <;> omega) (by omega)
        (by unfold NB; omega)) (by decide), Mem.readW_writeW_sep (Offset.sep W (by rcases hb with rfl | rfl <;> simp only [XB, NB] <;> omega)
        (by omega) (by unfold XB; omega)) (by decide)]
  have um' : u.mem = M := um
  have e' : 11 - (11 - i - 1) = i + 1 := by omega
  refine ⟨fun r a b c => (ug r a b c).trans ((congrFun h5.gpr r).trans (h.gpr r a b c)), ?_, ?_, uc, ud.trans (h5.rd.trans h.rd),
    uw.trans w5, uk.trans (h5.kreg.trans h.kreg), ?_,
    fun r hr j hj => (hz r (.inl hr) (by omega) (by omega) (by omega) (by omega) (by omega) j hj).trans (h.low r hr j hj), fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun l hl j hj => ?_, fun l hl j hj => ?_⟩
  · rw [u11]
    show s5.gpr .r11 + _ = _
    rw [h5.gpr, h11, hW, e', BitVec.add_assoc]
    exact congrArg (W + ·) (BitVec.ofNat_add (32 * i) 32).symm
  · rw [u9]
    show s5.gpr .r9 + _ = _
    rw [h5.gpr, h9, hW, e', BitVec.add_assoc]
    exact congrArg (W + ·) (BitVec.ofNat_add (XB + 64 * i) 64).symm
  · rw [hW, um', hM']
    intro x hx
    have h1 := hx (NB, 704) (by decide)
    have h2 := hx (XB, 704) (by decide)
    refine (Mem.write_apply (n := 64) fun h => ?_).trans ((Mem.write_apply (n := 64) fun h => ?_).trans (hm x hx))
    · rw [Offset.lt_iff x W (by unfold NB; omega)] at h
      simp only [VG.Proof.Mont.ofs] at h1; omega
    · rw [Offset.lt_iff x W (by unfold XB; omega)] at h
      simp only [VG.Proof.Mont.ofs] at h2; omega
  · rw [hz 30 (.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) j hj]; exact h.z30 j hj
  · rw [hz 28 (.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) j hj]; exact h.z28 j hj
  · rw [hz 31 (.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) j hj]; exact h.z31 j hj
  · rw [hz 29 (.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) j hj]; exact h.z29 j hj
  · rw [hz 27 (.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) j hj]; exact h.z27 j hj
  · rw [e'] at hl
    rw [hW, um']
    by_cases e : l = i
    · subst e
      rw [w1 j hj, r5 20 (by decide) j hj]
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte]
      rw [f2 20 (.inr (by decide)) (by decide) (by decide), x1 j hj, getD_map _ _ rfl, rdE, rd8 (hT _ (by omega)).1 (by omega)]
      rfl
    · rw [w3 _ _ _ (.inl rfl) (by omega) hj, ← hW]; exact h.x l (by omega) j hj
  · rw [e'] at hl
    rw [hW, um']
    by_cases e : l = i
    · subst e
      rw [w2 j hj, r5 23 (by decide) j hj]
      have en : E2 21 j = entW s₀.mem W tab (·.2) (J j).toNat l := by
        rw [x2 j hj, getD_map _ _ rfl, rdE, rd8 (hT _ (by omega)).2 (by omega)]; rfl
      have eb : s2.mem.readW (s2.ea (at_ .r11 (cs + 8))) 64 = word s₀.mem W (cs + 8 + 32 * l) := by
        rw [h2.mem, h2.ea, hbias]
        have := rd8 hcs (j := 1) (by decide)
        rwa [show cs + 32 * l + 8 * 1 = cs + 8 + 32 * l by omega] at this
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte, en, eb]
      rfl
    · rw [w3 _ _ _ (.inr rfl) (by omega) hj, ← hW]; exact h.n l (by omega) j hj

/-! ## The digits -/

theorem bit_mask (x : BitVec 64) (k n : Nat) (hk : n + k = 63) : (x <<< n).sshiftRight 63 = allB (x.toNat.testBit k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hmsb : (x <<< n).msb = x.toNat.testBit k := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    rw [decide_eq_true (by decide : 64 - 1 < 64), Bool.true_and, show decide (64 - 1 < n) = false from decide_eq_false (by omega),
      show 64 - 1 - n = k by omega]
    rfl
  have hr : (allB (x.toNat.testBit k)).getLsbD i = x.toNat.testBit k := by
    cases x.toNat.testBit k
    · exact BitVec.getLsbD_zero
    · rw [allB, ite_eq_left rfl, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  rw [hr, show (!decide (64 ≤ i)) = true by rw [decide_eq_false (by omega)]; rfl, Bool.true_and]
  split
  · rename_i h
    rw [show 63 + i = 64 - 1 by omega, ← BitVec.msb_eq_getLsbD_last]; exact hmsb
  · exact hmsb

/-- The digit byte `j` of the quadword at `a`, shifted down. -/
theorem dig_eq (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    (m.readW a 64 >>> (duoC 41 j).toNat).toNat % 256 = (m (a + BitVec.ofNat 64 j)).toNat := by
  have e : ∀ j < 8, (duoC 41 j).toNat = 8 * j := by decide +kernel
  have h := congrArg BitVec.toNat (Mem.extractLsb'_read m a (n := 8) hj)
  rw [← h, e j hj, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  rfl

theorem bit5_mod (x y : Nat) (h : x % 256 = y) : x % 32 = y % 32 ∧ x.testBit 5 = y.testBit 5 := by
  subst h
  refine ⟨by omega, ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.2 (by omega)

theorem entW_cg {m : Mem} {W : Addr} {tab : List (Nat × Nat)} {f : Nat × Nat → Nat} {x y l : Nat} (h : x % 32 = y % 32) :
    entW m W tab f x l = entW m W tab f y l := by unfold entW; rw [h]

theorem nW_cg {m : Mem} {W : Addr} {tab : List (Nat × Nat)} {cs x y l : Nat} (h : x % 32 = y % 32) (h5 : x.testBit 5 = y.testBit 5) :
    nW m W tab cs x l = nW m W tab cs y l := by unfold nW; rw [h5, entW_cg h]

theorem ea_dig (s : State) {b d : Nat} (hb : s.gpr .rbx = BitVec.ofNat 64 b) :
    s.ea { base := .rdi, index := some .rbx, disp := (d : Int) } = s.gpr .rdi + BitVec.ofNat 64 (d + b) := by
  simp only [State.ea, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- The pointers and the count. -/
theorem lkPtr_ok (s : State) :
    WP isa (.block [.lea .r11 (at_ .rdi 0), .lea .r9 (at_ .rdi XB), .mov32 .rcx (.imm 11)]) s fun t =>
      t.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 0 ∧ t.gpr .r9 = s.gpr .rdi + BitVec.ofNat 64 XB ∧ t.gpr .rcx = BitVec.ofNat 64 11 ∧
      (∀ r, r ≠ .rcx → r ≠ .r9 → r ≠ .r11 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧ ∀ r k, t.vzqword r k = s.vzqword r k := by
  have e : BitVec.ofInt 64 ((XB : Nat) : Int) = BitVec.ofNat 64 XB := rfl
  refine WP.block_cons_iff.2 ⟨s.setReg .r11 (s.ea (at_ .rdi 0)), rfl, ?_⟩
  generalize hu : s.setReg .r11 (s.ea (at_ .rdi 0)) = u
  have hu1 : u.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 0 := by rw [← hu]; rfl
  have hu2 : ∀ r, r ≠ .r11 → u.gpr r = s.gpr r := fun r h => by
    rw [← hu]; cases r <;> first | rfl | exact absurd rfl h
  have hu3 : u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.kreg = s.kreg ∧ ∀ r k, u.vzqword r k = s.vzqword r k := by
    rw [← hu]; exact ⟨rfl, rfl, rfl, rfl, fun r k => by cases r <;> rfl⟩
  clear hu
  refine WP.block_cons_iff.2 ⟨u.setReg .r9 (u.ea (at_ .rdi XB)), rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  refine ⟨hu1, ?_, rfl, fun r h1 h2 h3 => ?_, hu3.1, hu3.2.1, hu3.2.2.1, hu3.2.2.2.1, fun r k => ?_⟩
  · show u.gpr .rdi + BitVec.ofInt 64 ((XB : Nat) : Int) = _
    rw [e, hu2 _ (by decide)]
  · rw [← hu2 r h3]
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
  · rw [← hu3.2.2.2.2 r k]; cases r <;> rfl

/-- What the lookup leaves: the planes, and the rest of the state. -/
structure LkO (s₀ : State) (tab : List (Nat × Nat)) (cs mk b : Nat) (t : State) : Prop where
  gpr : ∀ r, r ≠ .rcx → r ≠ .r9 → r ≠ .r11 → t.gpr r = s₀.gpr r
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  kreg : t.kreg = s₀.kreg
  mem : Unch (s₀.gpr .rdi) zL s₀.mem t.mem
  low : ∀ r < 16, ∀ j < 8, t.vzqword (vreg r) j = s₀.vzqword (vreg r) j
  x : ∀ l < 11, ∀ j < 8, word t.mem (s₀.gpr .rdi) (XB + 64 * l + 8 * j) =
    entW s₀.mem (s₀.gpr .rdi) tab (·.1) (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk - 1 + (b + j)))).toNat l
  n : ∀ l < 11, ∀ j < 8, word t.mem (s₀.gpr .rdi) (NB + 64 * l + 8 * j) =
    nW s₀.mem (s₀.gpr .rdi) tab cs (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + (b + j)))).toNat l

theorem lookCode_ok {tab : List (Nat × Nat)} {cs mk b : Nat} (hT : TOk tab) (hcs : SlOk cs) {s : State}
    (hw : ∀ d, d + 64 ≤ 16384 → InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 d) 64)
    (hc : InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * 41)) 64)
    (hC : ∀ j < 8, s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * 41) + BitVec.ofNat 64 (8 * j)) 64 = duoC 41 j)
    (hb : s.gpr .rbx = BitVec.ofNat 64 b) (hmk : 1 ≤ mk) (hmk' : mk + b + 8 ≤ 16384) :
    WP isa (lookCode tab (cs + 8) mk) s (LkO s tab cs mk b) := by
  let I (j : Nat) : BitVec 64 := s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (mk - 1 + b)) 64 >>> (duoC 41 j).toNat
  let J (j : Nat) : BitVec 64 := s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (mk + b)) 64 >>> (duoC 41 j).toNat
  have hI : ∀ j < 8, (I j).toNat % 256 = (s.mem (s.gpr .rdi + BitVec.ofNat 64 (mk - 1 + (b + j)))).toNat := fun j hj => by
    refine (dig_eq _ _ hj).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have hJ : ∀ j < 8, (J j).toNat % 256 = (s.mem (s.gpr .rdi + BitVec.ofNat 64 (mk + (b + j)))).toNat := fun j hj => by
    refine (dig_eq _ _ hj).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show mk + b + j = mk + (b + j) by omega]
  refine WP.seq (WP.mono (Q := LkI s tab cs I J 11) ?_ fun t ht => ?_)
  · unfold lookPre
    refine stBc (d := 30) (E := fun n j => s.vzqword (vreg n) j) (by decide) (by
      rw [ea_dig s hb]; exact in32 hw (by omega) (by decide) (by decide)) (VK.refl s) (fun _ _ _ _ => rfl) fun s1 h1 r1 => ?_
    refine stBc (d := 31) (by decide) (by
      rw [h1.rd, h1.wr, h1.ea, ea_dig s hb]; exact in32 hw (by omega) (by decide) (by decide)) h1 r1 fun s2 h2 r2 => ?_
    refine stLd (d := 26) (by decide) (by rw [h2.rd, h2.wr, h2.ea]; exact hc) h2 r2 fun s3 h3 r3 => ?_
    refine stShr (d := 30) (a := 30) (b := 26) (by decide) (by decide) (by decide) h3 r3 fun s4 h4 r4 => ?_
    refine stShr (d := 31) (a := 31) (b := 26) (by decide) (by decide) (by decide) h4 r4 fun s5 h5 r5 => ?_
    refine stShl (d := 28) (a := 30) 59 (by decide) (by decide) (by decide) h5 r5 fun s6 h6 r6 => ?_
    refine stSra (d := 28) (a := 28) (by decide) (by decide) h6 r6 fun s7 h7 r7 => ?_
    refine stShl (d := 29) (a := 31) 59 (by decide) (by decide) (by decide) h7 r7 fun s8 h8 r8 => ?_
    refine stSra (d := 29) (a := 29) (by decide) (by decide) h8 r8 fun s9 h9 r9 => ?_
    refine stShl (d := 27) (a := 31) 58 (by decide) (by decide) (by decide) h9 r9 fun s10 h10 r10 => ?_
    refine stSra (d := 27) (a := 27) (by decide) (by decide) h10 r10 fun s11 h11 r11 => ?_
    refine WP.mono (lkPtr_ok s11) fun t ⟨t11, t9, tc, tg, tm, td, tw, tk, key⟩ => ?_
    have eC : ∀ j < 8, s2.mem.readW (s2.ea (at_ .r10 (CB + 64 * 41)) + BitVec.ofNat 64 (8 * j)) 64 = duoC 41 j := fun j hj => by
      rw [h2.mem, h2.ea]; exact hC j hj
    have e30 : ∀ j < 8, s11.vzqword (vreg 30) j = I j := fun j hj => by
      rw [r11 30 (by decide) j hj]
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte, eC j hj, ea_dig s hb]; rfl
    have e31 : ∀ j < 8, s11.vzqword (vreg 31) j = J j := fun j hj => by
      rw [r11 31 (by decide) j hj]
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte, eC j hj, h1.ea, h1.mem, ea_dig s hb]; rfl
    refine ⟨fun r a b c => (tg r a b c).trans (congrFun h11.gpr r), ?_, ?_, tc, td.trans h11.rd, tw.trans h11.wr, tk.trans h11.kreg, ?_,
      fun r hr j hj => ?_, fun j hj => (key _ _).trans (e30 j hj),
      fun j hj => (key _ _).trans ?_, fun j hj => (key _ _).trans (e31 j hj), fun j hj => (key _ _).trans ?_,
      fun j hj => (key _ _).trans ?_, fun l hl => absurd hl (by omega), fun l hl => absurd hl (by omega)⟩
    · rw [t11, h11.gpr]
    · rw [t9, h11.gpr]; rfl
    · intro x _; rw [tm, h11.mem]
    · rw [key, r11 r (by omega) j hj]
      simp only [upd, show r ≠ 26 by omega, show r ≠ 27 by omega, show r ≠ 28 by omega, show r ≠ 29 by omega,
        show r ≠ 30 by omega, show r ≠ 31 by omega, ↓reduceIte]
    · rw [r11 28 (by decide) j hj, ← bit_mask (I j) 4 59 rfl]
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte, eC j hj, ea_dig s hb]; rfl
    · rw [r11 29 (by decide) j hj, ← bit_mask (J j) 4 59 rfl]
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte, eC j hj, h1.ea, h1.mem, ea_dig s hb]; rfl
    · rw [r11 27 (by decide) j hj, ← bit_mask (J j) 5 58 rfl]
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte, eC j hj, h1.ea, h1.mem, ea_dig s hb]; rfl
  · refine VG.Proof.Weierstrass.X86_64.countLoop_ok (Inv := LkI s tab cs I J) (fun n u h1 h2 hu => limb_ok hT hcs hw h1 h2 hu)
      (fun u h => ⟨h.gpr, h.rd, h.wr, h.kreg, h.mem, h.low, fun l hl j hj => ?_, fun l hl j hj => ?_⟩) (by decide) ht
    · rw [h.x l hl j hj]; exact entW_cg (bit5_mod _ _ (hI j hj)).1
    · rw [h.n l hl j hj]; exact nW_cg (bit5_mod _ _ (hJ j hj)).1 (bit5_mod _ _ (hJ j hj)).2

end VG.Proof.Fe48.X86_64.P521Duo

/-! ## The table and the digits -/

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64 VG.Impl.Fe48.X86_64.P521C6
open VG.Proof.Fe48.X86_64.P521W
open VG.Proof.Weierstrass (Unch)

variable {m : Nat} [NeZero m]

/-- Entry `i`'s `x`: lane `i % 4` of row `i / 4`'s first slot, limbs in `[0, Yo UW j]`. -/
def tX (i : Nat) : EntS := ⟨32 + (tab.getD (i / 4) (0, 0)).1 / 32, i % 4, 16777217, 0⟩

/-- Entry `i`'s `n`: lane `i % 4` of row `i / 4`'s second slot, limbs in `[0, Yo UW j]`. -/
def tN (i : Nat) : EntS := ⟨32 + (tab.getD (i / 4) (0, 0)).2 / 32, i % 4, 16777217, 0⟩

/-- The table holds the entries `(X i, N i)`. -/
def Tab (s : State) (X N : Nat → Fin m) : Prop :=
  ∀ i < 32, HdW UW 0 11 s (tX i) (X i) ∧ HdW UW 0 11 s (tN i) (N i)

/-- Column `c`'s digit byte. -/
def dg (s : State) (c : Nat) : Nat := (s.mem (s.gpr .rdi + BitVec.ofNat 64 (MK + c))).toNat

open Fin.CommRing in
/-- The entry a digit `v` chooses: entry `v % 32`, negated below 32. -/
def entOf (X N : Nat → Fin m) (v : Nat) : Fin m × Fin m :=
  (X (v % 32), if v < 32 then -N (v % 32) else N (v % 32))

theorem toInt_sub_sm {a b : BitVec 64} (ha : -2 ^ 60 ≤ a.toInt ∧ a.toInt ≤ 2 ^ 60)
    (hb : -2 ^ 60 ≤ b.toInt ∧ b.toInt ≤ 2 ^ 60) : (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

open Fin.CommRing in
theorem fin_zero_sub {m : Nat} [NeZero m] (x : Fin m) : 0 - x = -x := zero_sub x

theorem UW_le : ∀ j < 11, UW j ≤ 2 ^ 24 := by decide

/-- A limb outside the parts `zs` keeps its value. -/
theorem pl_unch {s u : State} {zs : List (Nat × Nat)} (hd : u.gpr .rdi = s.gpr .rdi)
    (hm : Unch (s.gpr .rdi) zs s.mem u.mem) {p k : Nat} (hp : 32 ≤ p)
    (hz : ∀ w ∈ zs, 32 * (p - 32) + 8 * k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (p - 32) + 8 * k)
    (hb : 32 * (p - 32) + 8 * k + 8 ≤ 2 ^ 64) : pl 0 u p k = pl 0 s p k := by
  rw [pl_slotA 0 u hp, pl_slotA 0 s hp, hd, Nat.zero_add]
  exact congrArg _ (hm.word (d := 32 * (p - 32) + 8 * k) hz hb)

/-- An element outside the parts `zs`. -/
def OutZ (zs : List (Nat × Nat)) (e : EntS) : Prop :=
  32 ≤ e.b ∧ e.k < 4 ∧ e.b < 2 ^ 20 ∧ ∀ w ∈ zs, 32 * (e.b + 11 - 32) ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (e.b - 32)

instance (zs : List (Nat × Nat)) (e : EntS) : Decidable (OutZ zs e) := by unfold OutZ; infer_instance

theorem hdW_unch {s u : State} {zs : List (Nat × Nat)} (hd : u.gpr .rdi = s.gpr .rdi)
    (hm : Unch (s.gpr .rdi) zs s.mem u.mem) {e : EntS} (he : OutZ zs e) {x : Fin m}
    (H : HdW UW 0 11 s e x) : HdW UW 0 11 u e x := by
  obtain ⟨hb, hk, hl, hz⟩ := he
  refine hdW_mv (fun j hj => pl_unch hd hm (by omega) (fun w hw => ?_) (by omega)) (Int.le_refl _) (Int.le_refl _) H
  have := hz w hw
  omega

end VG.Proof.Fe48.X86_64.P521C6

namespace VG.Proof.Fe48.X86_64.P521Duo

open VG VG.X86_64 VG.Impl.Fe48.X86_64.P521Duo
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)
open VG.Impl.Fe48.X86_64.P521C6 (tab CS MK)
open VG.Proof.Fe48.X86_64.P521C6 (tX tN Tab dg entOf toInt_sub_sm fin_zero_sub UW_le)
open VG.Proof.Mont (word)
open VG.Proof.P256.X86_64.Ifma (ofI ofI_sub)
open VG.Proof.Fe48.X86_64.Duo
open VG.Proof.Fe48.X86_64.P521W (UW)
open VG.Spec.P521 (p)
open Fin.CommRing

/-! ## The planes' elements -/

/-- The planes at `b`. -/
def plF (m : Mem) (W : Addr) (b l j : Nat) : BitVec 64 := word m W (b + 64 * l + 8 * j)

/-- An element of the planes, from its limbs as integers. -/
theorem isP_of {f : Nat → Nat → BitVec 64} {b j a c : Nat} (hb : b < 100) (hj : j < 8) {g : Nat → Int} {x : Fin p}
    (hg : ∀ l < 11, (f (b + l) j).toInt = g l ∧ 0 ≤ g l ∧ g l ≤ (bndL a c l : Int)) (hv : ofI p (numL g 11) = x) : IsP f b j a c x := by
  have hp : ∀ l < 11, g l = ((f (b + l) j).toNat : Int) := fun l hl => by
    obtain ⟨h1, h2, -⟩ := hg l hl
    rw [← h1] at h2 ⊢
    exact toInt_nn h2
  refine ⟨fun l hl => ?_, ?_⟩
  · have h := (hg l hl).2.2
    rw [hp l hl] at h; exact Int.ofNat_le.1 h
  · rw [← hv, numL_cg hp]
    refine (ofI_num (a := fun l => (f (b + l) j).toNat) fun i hi => ?_).symm
    have hr := slotRow_lt11 i
    rw [planes_at _ _ _ hi]
    refine ⟨?_, by unfold one; omega⟩
    rw [show (8 * b + 8 * slotRow i + j) / 8 = b + slotRow i by omega, show (8 * b + 8 * slotRow i + j) % 8 = j by omega]

theorem tab_ok : TOk tab := by unfold TOk; decide
theorem cs_ok : SlOk CS := by decide
theorem tab_al : ∀ t < 8, (tab.getD t (0, 0)).1 % 32 = 0 ∧ (tab.getD t (0, 0)).2 % 32 = 0 := by decide
theorem bnd_x : ∀ l < 11, 16777217 * UW l ≤ bndL XA XC l := by decide
theorem bnd_n : ∀ l < 11, 134217728 * UW l ≤ bndL NA NC l := by decide

/-- The byte before column `i`'s digit. -/
def bt (s : State) (i : Nat) : Nat := (s.mem (s.gpr .rdi + BitVec.ofNat 64 (MK - 1 + i))).toNat

theorem bt_succ (s : State) (c : Nat) : bt s (c + 1) = dg s c :=
  congrArg (fun n => (s.mem (s.gpr .rdi + BitVec.ofNat 64 n)).toNat) (by unfold MK; omega)

/-- What the lookup keeps, and the elements that it leaves in the planes: columns `b + j - 1` and `b + j`. -/
structure LkP (s : State) (X N : Nat → Fin p) (b : Nat) (t : State) : Prop where
  gpr : ∀ r, r ≠ .rcx → r ≠ .r9 → r ≠ .r11 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  kreg : t.kreg = s.kreg
  mem : Weierstrass.Unch (s.gpr .rdi) zL s.mem t.mem
  low : ∀ r < 16, ∀ j < 8, t.vzqword (vreg r) j = s.vzqword (vreg r) j
  x : ∀ j < 8, IsP (plF t.mem (s.gpr .rdi) XB) 0 j XA XC (X (bt s (b + j) % 32))
  n : ∀ j < 8, dg s (b + j) < 64 → IsP (plF t.mem (s.gpr .rdi) NB) 0 j NA NC (entOf X N (dg s (b + j))).2

theorem look_ok {X N : Nat → Fin p} {zs : List (Nat × Nat)} {s : State} (hc : DCtx zs s) (hT : Tab s X N)
    (hB : HdW UW 0 11 s ⟨147, 1, 134217728, -134217727⟩ (0 : Fin p)) {b : Nat} (hb : s.gpr .rbx = BitVec.ofNat 64 b)
    (hb2 : b ≤ 87) : WP isa (lookCode tab (CS + 8) MK) s (LkP s X N b) := by
  refine WP.mono (lookCode_ok tab_ok cs_ok hc.wr (hc.rd 41 (by decide)) (hc.cst 41 (by decide)) hb (by decide)
    (by unfold VG.Impl.Fe48.X86_64.P521C6.MK; omega)) fun t h => ⟨h.gpr, h.rd, h.wr, h.kreg, h.mem, h.low, fun j hj => ?_, fun j hj hv => ?_⟩
  · obtain ⟨tx, -⟩ := hT (bt s (b + j) % 32) (Nat.mod_lt _ (by decide))
    obtain ⟨a1, -⟩ := tab_al (bt s (b + j) % 32 / 4) (by omega)
    refine isP_of (by decide) hj (g := fun l => pl 0 s ((tX (bt s (b + j) % 32)).b + l) (tX (bt s (b + j) % 32)).k) (fun l hl => ?_) tx.val
    obtain ⟨b1, b2⟩ := tx.bd l hl
    simp only [tX] at b1 b2
    refine ⟨?_, by simp only [tX]; omega, Int.le_trans b2 (Int.ofNat_le.2 (bnd_x l hl))⟩
    rw [Nat.zero_add, plF, h.x l hl j hj, pl_slot rfl (by simp only [tX]; omega)]
    simp only [tX]
    refine congrArg (fun n => (word s.mem (s.gpr .rdi) n).toInt) ?_
    show (tab.getD (bt s (b + j) % 32 / 4) (0, 0)).1 + 32 * l + 8 * (bt s (b + j) % 32 % 4) = _
    omega
  · generalize hv' : dg s (b + j) = v at hv ⊢
    obtain ⟨-, tn⟩ := hT (v % 32) (Nat.mod_lt _ (by decide))
    obtain ⟨-, a2⟩ := tab_al (v % 32 / 4) (by omega)
    have en : ∀ l, entW s.mem (s.gpr .rdi) tab (·.2) v l = word s.mem (s.gpr .rdi) (32 * ((tN (v % 32)).b + l - 32) + 8 * (tN (v % 32)).k) :=
      fun l => congrArg (word s.mem (s.gpr .rdi)) (by
        show (tab.getD (v % 32 / 4) (0, 0)).2 + 32 * l + 8 * (v % 32 % 4) = _
        simp only [tN]; omega)
    have e5 : v.testBit 5 = decide (¬ v < 32) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_decide.2 (by omega)
    have hw : ∀ l < 11, plF t.mem (s.gpr .rdi) NB (0 + l) j = nW s.mem (s.gpr .rdi) tab CS v l := fun l hl => by
      rw [Nat.zero_add, plF, h.n l hl j hj, ← hv']; rfl
    have pN : ∀ l < 11, pl 0 s ((tN (v % 32)).b + l) (tN (v % 32)).k = (entW s.mem (s.gpr .rdi) tab (·.2) v l).toInt := fun l _ => by
      rw [pl_slot rfl (by simp only [tN]; omega), en]
    by_cases hn : v < 32
    · refine isP_of (by decide) hj (g := fun l => pl 0 s (147 + l) 1 - pl 0 s ((tN (v % 32)).b + l) (tN (v % 32)).k) (fun l hl => ?_) ?_
      · obtain ⟨b1, b2⟩ : -((-134217727 : Int) * UW l) ≤ pl 0 s (147 + l) 1 ∧ pl 0 s (147 + l) 1 ≤ 134217728 * UW l := hB.bd l hl
        obtain ⟨n1, n2⟩ : -((0 : Int) * UW l) ≤ pl 0 s ((tN (v % 32)).b + l) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + l) (tN (v % 32)).k ≤ 16777217 * UW l := tn.bd l hl
        have hU := UW_le l hl
        have hU' := Int.ofNat_le.2 (bnd_n l hl)
        refine ⟨?_, by omega, by omega⟩
        have eb : pl 0 s (147 + l) 1 = (word s.mem (s.gpr .rdi) (CS + 8 + 32 * l)).toInt := by
          rw [pl_slot rfl (by omega)]
          exact congrArg (fun n => (word s.mem (s.gpr .rdi) n).toInt) (by simp only [CS]; omega)
        rw [hw l hl, nW, e5, ite_eq_right (by simp [hn]), pN l hl, eb]
        rw [eb] at b1 b2
        rw [pN l hl] at n1 n2
        exact toInt_sub_sm (by omega) (by omega)
      · rw [numL_sub, ofI_sub, hB.val, tn.val, fin_zero_sub]
        simp only [entOf, hn, ↓reduceIte]
    · refine isP_of (by decide) hj (g := fun l => pl 0 s ((tN (v % 32)).b + l) (tN (v % 32)).k) (fun l hl => ?_)
        (tn.val.trans (by simp only [entOf, hn, ↓reduceIte]))
      obtain ⟨n1, n2⟩ : -((0 : Int) * UW l) ≤ pl 0 s ((tN (v % 32)).b + l) (tN (v % 32)).k ∧
        pl 0 s ((tN (v % 32)).b + l) (tN (v % 32)).k ≤ 16777217 * UW l := tn.bd l hl
      have hU' := Int.ofNat_le.2 (bnd_n l hl)
      refine ⟨?_, by omega, by omega⟩
      rw [hw l hl, nW, e5, ite_eq_left (by simp [hn]), pN l hl]

end VG.Proof.Fe48.X86_64.P521Duo
