module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairOf
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.GSlot
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairOf
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.GSlot
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
meta import VerifiedGarbage.TCB.Axioms

/-!
# The pair of the matrix computing `G` in its third state

`sqG`, the main squeezes of `Kem16P.pairG`: `G(m ‖ H(ek))` from the `H(ek)` that
the pairs hashing `ek` left in the third state, then the first two PRF outputs
from its `r`. What a squeeze does (`sqG_ok`) and that it leaks only public
pointers (`sqG_relCT`), as `Kem16P.pairOf_ok` and `Kem16P.pairOf_relCT` ask of it.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR)
open VG.Proof.Sha3.AArch64.Neon.X2 (callR)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Paired (rateR21 Rate21 blockAt)
open VG.Proof.MlKem.AArch64.Noise (rateR Rate128)
open VG.Proof.MlKem.AArch64.Hybrid (stepRegs step3Writes frame startWrites SqLay clobbered x3call_relCT blockAt_eq)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Proof.Sha3 (iterF)
open VG.Spec.Sha3 (stateAt bytesAt keccakF)

/-! ## `G` in the third state -/

/-- The bytes 64 to 200 of the third state hold each of its words from the eighth. -/
theorem tail_contains (st : Addr) {o : Nat} (h1 : 64 ≤ o) (h2 : o + 8 ≤ 200) :
    (⟨st + BitVec.ofNat 64 64, 136⟩ : Region).Contains (st + BitVec.ofNat 64 o) 8 := by
  obtain e : st + BitVec.ofNat 64 o = st + BitVec.ofNat 64 64 + BitVec.ofNat 64 (o - 64) := by
    rw [ptr_add, Nat.add_sub_cancel' h1]
  rw [e]
  exact Offset.contains_base _ (by omega_using [h1, h2]) (by omega_using [h2])

/-- Words 9 to 24 of the third state zeroed, from a zero `x9`. -/
theorem gZero3_ok {s : State} {st : Addr} (h27 : s.gpr .x27 = st) (h9 : s.gpr .x9 = 0)
    (hWin : Covers [stR st] s.wr) {w : BitVec 64} (hw : s.mem.readW (st + BitVec.ofNat 64 64) 64 = w) :
    WP isa (.block ((List.range 16).flatMap fun k => [.str .x .x9 .x27 (KEM.ST + (72 + 8 * k))])) s fun t =>
      Keep [] s t ∧ Frame [⟨st + BitVec.ofNat 64 64, 136⟩] s.mem t.mem ∧
        t.mem.readW (st + BitVec.ofNat 64 64) 64 = w ∧
        ∀ j < 16, t.mem.readW (st + BitVec.ofNat 64 (72 + 8 * j)) 64 = 0 := by
  refine wp_range_flatMap (M := isa) (N := 16) (fun k (t : State) => Keep [] s t ∧
      Frame [⟨st + BitVec.ofNat 64 64, 136⟩] s.mem t.mem ∧ t.mem.readW (st + BitVec.ofNat 64 64) 64 = w ∧
        ∀ j < k, t.mem.readW (st + BitVec.ofNat 64 (72 + 8 * j)) 64 = 0)
    (fun k t hk ⟨kt, ft, w8, wt⟩ => ?_) 16 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, hw, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  refine wp_strx (a := st + BitVec.ofNat 64 (72 + 8 * k))
    ⟨by simp only [KEM.ST]; omega_using [], by simp only [KEM.ST]; omega_using [hk]⟩
    (by rw [kt.get .x27 (by decide), h27]; simp only [KEM.ST, Nat.zero_add])
    (by rw [kt.wr]; exact hWin _ _ ⟨_, List.mem_singleton_self _,
      Offset.contains_base st (by omega_using [hk]) (by omega_using [hk])⟩) fun u hu => WP.block_nil ?_
  obtain hm : u.mem = t.mem.writeW (st + BitVec.ofNat 64 (72 + 8 * k)) (0 : BitVec 64) := by
    rw [hu.mem, kt.get .x9 (by decide), h9]
  refine ⟨(kt.trans hu.keep).mono (by simp), ?_, ?_, fun j hj => ?_⟩
  · rw [hm]
    exact ft.writeW (List.mem_singleton_self _) _ (tail_contains st (by omega_using []) (by omega_using [hk]))
  · rw [hm, Mem.readW_writeW_sep (sep_off st (.inl (by omega_using [])) (by omega_using []) (by omega_using [hk]))
      (by decide)]
    exact w8
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Mem.readW_writeW_sep (sep_off st (.inl (by omega_using [hj])) (by omega_using [hj, hk])
        (by omega_using [hk])) (by decide)]
      exact wt j hj
    · rw [Mem.readW_writeW_self64]

/-- Words 8 to 24 of `G`'s padded block, whose first 64 bytes are in place, into the third state. -/
theorem gTail3_ok {s : State} {st : Addr} (h27 : s.gpr .x27 = st) (hWin : Covers [stR st] s.wr) :
    WP isa (.block (([.movz .x .x9 6 0, .movk .x .x9 0x8000 3, .str .x .x9 .x27 (KEM.ST + 64), .movz .x .x9 0 0] :
      List Instr) ++ (List.range 16).flatMap fun k => [.str .x .x9 .x27 (KEM.ST + (72 + 8 * k))])) s fun t =>
      Keep [.x9] s t ∧ Frame [⟨st + BitVec.ofNat 64 64, 136⟩] s.mem t.mem ∧
        t.mem.readW (st + BitVec.ofNat 64 64) 64 = 0x8000000000000006 ∧
        ∀ j < 16, t.mem.readW (st + BitVec.ofNat 64 (72 + 8 * j)) 64 = 0 := by
  rw [WP.block_append_iff]
  refine wp_movz fun s₁ h₁ e₁ => wp_movk3 fun s₂ h₂ e₂ => wp_strx (a := st + BitVec.ofNat 64 64) (by decide)
    (by rw [h₂.keep.get .x27 (by decide), h₁.keep.get .x27 (by decide), h27]; simp only [KEM.ST, Nat.zero_add])
    (by rw [h₂.wr, h₁.wr]; exact hWin _ _ ⟨_, List.mem_singleton_self _,
      Offset.contains_base st (by decide) (by decide)⟩)
    fun s₃ h₃ => wp_movz fun s₄ h₄ e₄ => WP.block_nil ?_
  obtain k₄ : Keep [.x9] s s₄ := (((h₁.keep.trans h₂.keep).trans h₃.keep).trans h₄.keep).mono (by simp)
  obtain e2 : s₂.gpr .x9 = (0x8000000000000006 : BitVec 64) := by rw [e₂, e₁]; decide
  obtain m₄ : s₄.mem = s.mem.writeW (st + BitVec.ofNat 64 64) (0x8000000000000006 : BitVec 64) := by
    rw [h₄.mem, h₃.mem, h₂.mem, h₁.mem, e2]
  refine WP.mono (gZero3_ok (w := 0x8000000000000006) (by rw [k₄.get .x27 (by decide), h27]) (by rw [e₄]; decide)
    (by rw [k₄.wr]; exact hWin) (by rw [m₄, Mem.readW_writeW_self64])) fun t ⟨kt, ft, w8, wt⟩ =>
      ⟨(k₄.trans kt).mono (by simp), Frame.trans ?_ ft, w8, wt⟩
  rw [m₄]
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (tail_contains st (by decide) (by decide))

/-- **`G`'s padded block into the third state** at `st`, whose first 32 bytes are `H(ek)`. -/
theorem gBlock3_ok {s : State} {st : Addr} (h27 : s.gpr .x27 = st) (hWin : Covers [stR st] s.wr)
    (hMB : Covers [⟨st + BitVec.ofNat 64 KEM.MB, 32⟩] (s.rd ++ s.wr)) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.gBlock3) s fun t =>
      Keep [.x9] s t ∧ Frame [stR st] s.mem t.mem ∧
      stateAt t.mem st = GSeed.A0 (bytesAt s.mem (st + BitVec.ofNat 64 KEM.MB) 32 ++ bytesAt s.mem st 32) := by
  obtain e0 : st + BitVec.ofNat 64 KEM.ST = st := BitVec.add_zero st
  obtain cov : ∀ {o n : Nat}, o + n ≤ 200 → Covers [⟨st + BitVec.ofNat 64 o, n⟩] s.wr := fun h => cov_off hWin h
  obtain c0 : Covers [⟨st, 32⟩] s.wr := by simpa only [BitVec.add_zero] using cov (o := 0) (n := 32) (by decide)
  obtain sub : ∀ {o n : Nat}, o + n ≤ 200 → Region.Sub ⟨st + BitVec.ofNat 64 o, n⟩ (stR st) := fun h =>
    Offset.sub_base st h
  obtain d0 : ∀ {o n : Nat}, 32 ≤ o → o + n ≤ 2 ^ 63 → (Region.mk st 32).Disjoint ⟨st + BitVec.ofNat 64 o, n⟩ :=
    fun h1 h2 => Offset.base_disjoint st h1 (by omega_using [h1, h2])
  unfold Impl.MlKem.AArch64.Kem16P.gBlock3
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (KeyGen.copy_ok (S := st) (D := st) (so := KEM.ST) (dO := KEM.ST + 32) (by decide) (by decide)
    (by decide) (by decide) (by rw [e0]; exact d0 (by decide) (by decide)) h27 h27 (by rw [e0]; exact Covers.right c0)
    (cov (by decide))) fun u ⟨ku, fu, bu⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (KeyGen.copy_ok (S := st) (D := st) (so := KEM.MB) (dO := KEM.ST) (by decide) (by decide)
    (by decide) (by decide) (by rw [e0]; exact (d0 (by decide) (by decide)).symm)
    (by rw [ku.get .x27 (by decide), h27]) (by rw [ku.get .x27 (by decide), h27]) (by rw [ku.rd, ku.wr]; exact hMB)
    (by rw [e0, ku.wr]; exact c0)) fun v ⟨kv, fv, bv⟩ => ?_
  have kuv := ku.trans kv
  refine WP.mono (gTail3_ok (st := st) (by rw [kuv.get .x27 (by decide), h27]) (by rw [kuv.wr]; exact hWin))
    fun t ⟨kt, ft, w8, wt⟩ => ⟨(kuv.trans kt).mono (by simp), ?_, ?_⟩
  · refine ((fu.sub fun r hr => ?_).trans (fv.sub fun r hr => ?_)).trans (ft.sub fun r hr => ?_)
    · rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, sub (o := 32) (by decide)⟩
    · rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, sub (o := 0) (by decide)⟩
    · rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, sub (by decide)⟩
  · rw [e0] at fv bv bu
    rw [show KEM.ST + 32 = 32 from rfl] at fu bu
    have b1 : bytesAt t.mem st 32 = bytesAt s.mem (st + BitVec.ofNat 64 KEM.MB) 32 := by
      rw [bytesAt_frame ft (fun r hr => by rw [List.mem_singleton.mp hr]; exact d0 (by decide) (by decide)) (by decide),
        bv, bytesAt_frame fu (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint st (by decide) (by decide) (by decide)) (by decide)]
    have b2 : bytesAt t.mem (st + BitVec.ofNat 64 32) 32 = bytesAt s.mem st 32 := by
      rw [bytesAt_frame ft (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint st (by decide) (by decide) (by decide)) (by decide),
        bytesAt_frame fv (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact (d0 (by decide) (by decide)).symm) (by decide), bu]
    rw [← b1, ← b2, ← gState_eq]
    apply Vector.ext; intro i hi
    have hg := gState_get t.mem st (st + BitVec.ofNat 64 32) hi
    rw [getElem!_pos _ i hi] at hg
    rw [hg]
    simp only [stateAt, Vector.getElem_ofFn]
    by_cases h4 : i < 4
    · rw [ite_eq_left h4]
    · rw [ite_eq_right h4]
      by_cases h8 : i < 8
      · rw [ite_eq_left h8, ptr_add, show 32 + 8 * (i - 4) = 8 * i by omega_using [h4]]
      · rw [ite_eq_right h8]
        by_cases e8 : i = 8
        · subst e8; rw [ite_eq_left rfl]; exact w8
        · rw [ite_eq_right e8, show 8 * i = 72 + 8 * (i - 9) by omega_using [h8, e8]]
          exact wt (i - 9) (by omega_using [hi])

/-- **`G`'s output** from the third state `S` to the key at `K` and to `RB`. -/
theorem gOut3_ok {s : State} {st K : Addr} {S : Spec.Sha3.State}
    (h27 : s.gpr .x27 = st) (h26 : s.gpr .x26 = K) (hS : stateAt s.mem st = S) (hin : Covers [stR st] (s.rd ++ s.wr))
    (hK : Covers [⟨K, 32⟩] s.wr) (hR : Covers [⟨st + BitVec.ofNat 64 KEM.RB, 32⟩] s.wr)
    (dSK : (stR st).Disjoint ⟨K, 32⟩) (dKR : (Region.mk K 32).Disjoint ⟨st + BitVec.ofNat 64 KEM.RB, 32⟩) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.gOut3) s fun t =>
      Keep [.x9] s t ∧ Frame [⟨K, 32⟩, ⟨st + BitVec.ofNat 64 KEM.RB, 32⟩] s.mem t.mem ∧
      bytesAt t.mem K 32 = Spec.Sha3.squeezeFrom 72 S 0 32 ∧
      bytesAt t.mem (st + BitVec.ofNat 64 KEM.RB) 32 = Spec.Sha3.squeezeFrom 72 S 32 32 := by
  obtain k0 : K + BitVec.ofNat 64 0 = K := BitVec.add_zero K
  obtain sub : ∀ {o : Nat}, o + 32 ≤ 200 → Region.Sub ⟨st + BitVec.ofNat 64 o, 32⟩ (stR st) :=
    fun h => Offset.sub_base st h
  obtain w8 : ∀ i < 8, s.mem.readW (st + BitVec.ofNat 64 (8 * i)) 64 = S[i]! := fun i hi => by
    rw [← hS]; simp only [stateAt]
    rw [getElem!_pos _ i (by omega_using [hi]), Vector.getElem_ofFn]
  unfold Impl.MlKem.AArch64.Kem16P.gOut3
  rw [WP.block_append_iff]
  refine WP.mono (KeyGen.copy_ok (S := st) (D := K) (so := KEM.ST) (dO := 0) (by decide) (by decide) (by decide)
    (by decide) (by rw [k0]; exact dSK.sub_left (sub (o := KEM.ST) (by decide))) h27 h26
    (cov_off hin (o := KEM.ST) (by decide)) (by rw [k0]; exact hK)) fun u ⟨ku, fu, bu⟩ => ?_
  rw [k0] at fu bu
  rw [bytesAt_rate72 w8 (o := KEM.ST) (by decide)] at bu
  refine WP.mono (KeyGen.copy_ok (S := st) (D := st) (so := KEM.ST + 32) (dO := KEM.RB) (by decide) (by decide)
    (by decide) (by decide) (Offset.disjoint st (by decide) (by decide) (by decide))
    (by rw [ku.get .x27 (by decide), h27]) (by rw [ku.get .x27 (by decide), h27])
    (by rw [ku.rd, ku.wr]; exact cov_off hin (o := KEM.ST + 32) (by decide)) (by rw [ku.wr]; exact hR))
    fun t ⟨kt, ft, bt⟩ => ?_
  rw [bytesAt_frame fu (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact dSK.sub_left (sub (o := KEM.ST + 32) (by decide))) (by decide),
    bytesAt_rate72 w8 (o := KEM.ST + 32) (by decide)] at bt
  refine ⟨(ku.trans kt).mono (by simp), (fu.mono (by simp)).trans (ft.mono (by simp)), ?_, bt⟩
  rw [bytesAt_frame ft (fun r hr => by rw [List.mem_singleton.mp hr]; exact dKR) (by decide), bu]
  rfl

/-- What the main squeeze computing `G` needs beyond `SlotLay`: the key at `K`, `r` at `R`. -/
structure SlotLayG (p a b st K R : Addr) (s : State) : Prop where
  min : Covers [⟨st + BitVec.ofNat 64 KEM.MB, 32⟩] (s.rd ++ s.wr)
  kout : Covers [⟨K, 32⟩] s.wr
  rout : Covers [⟨R, 32⟩] s.wr
  dKR : (Region.mk K 32).Disjoint ⟨R, 32⟩
  dS : ∀ r ∈ [⟨K, 32⟩, ⟨R, 32⟩], (stR st).Disjoint r
  dP : ∀ r ∈ [⟨K, 32⟩, ⟨R, 32⟩], (pairR p).Disjoint r
  dA : ∀ r ∈ [⟨K, 32⟩, ⟨R, 32⟩], (rateR21 a).Disjoint r
  dB : ∀ r ∈ [⟨K, 32⟩, ⟨R, 32⟩], (rateR21 b).Disjoint r

/-- **A main squeeze computing `G` in the third state**, `H(ek)` its first 32 bytes. -/
theorem slotG_ok {s : State} {p a b st K R Bf : Addr} {A B : Spec.Sha3.State}
    (h19 : s.gpr .x19 = p) (h20 : s.gpr .x20 = a) (h21 : s.gpr .x21 = b) (h27 : s.gpr .x27 = st)
    (h26 : s.gpr .x26 = K) (hR : st + BitVec.ofNat 64 KEM.RB = R)
    (pair : PairAt s.mem p A B) (hl : SlotLay p a b st R Bf s) (hg : SlotLayG p a b st K R s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.slotG sha3) s fun t =>
      Keep stepRegs s t ∧
      Frame (step3Writes p a b st s.sp ++ [⟨K, 32⟩, ⟨R, 32⟩]) s.mem t.mem ∧
      PairAt t.mem p (keccakF A) (keccakF B) ∧
      Rate21 t.mem a (keccakF A) ∧ Rate21 t.mem b (keccakF B) ∧
      t.gpr .x20 = a + 168 ∧ t.gpr .x21 = b + 168 ∧
      bytesAt t.mem K 32 =
        (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 KEM.MB) 32 ++ bytesAt s.mem st 32)).1 ∧
      bytesAt t.mem R 32 =
        (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 KEM.MB) 32 ++ bytesAt s.mem st 32)).2 := by
  subst hR
  unfold Impl.MlKem.AArch64.Kem16P.slotG
  have cst : Covers [stR st] s.wr := Hybrid.covers_mono hl.cov (by simp)
  refine WP.seq (WP.mono (gBlock3_ok h27 cst hg.min) fun u ⟨ku, fu, su⟩ => ?_)
  have pu : PairAt u.mem p A B := VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pair fu (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact hl.dPS)
  refine WP.seq (WP.mono (Hybrid.x3call_ok (sha3 := sha3) (q := p + 1536) ((ku.get .x19).trans h19) rfl
    ((ku.get .x27).trans h27) pu su hl.dPS hl.dPC hl.dSC (by rw [ku.sp]; exact hl.fC) (by rw [ku.wr]; exact hl.cov)
    (by rw [ku.sp]; exact hl.sp) (by rw [ku.sp]; exact hl.fP) (by rw [ku.sp]; exact hl.fS))
    fun v ⟨kv, fv, pv, sv⟩ => ?_)
  rw [ku.sp] at fv
  have kuv := ku.trans kv
  refine WP.seq (WP.mono (Paired.squeezeTailCall_ok (by rw [kuv.get .x19, h19]) (by rw [kuv.get .x20, h20])
    (by rw [kuv.get .x21, h21]) pv
    (fun i hi => by rw [kuv.rd, kuv.wr]; exact hl.hin i hi)
    (fun i hi => by rw [kuv.wr]; exact hl.hwa i hi) (fun i hi => by rw [kuv.wr]; exact hl.hwb i hi)
    hl.dAB hl.dPA hl.dPB hl.dPC hl.dCA hl.dCB (by rw [kuv.wr]; exact Hybrid.covers_mono hl.cov (by simp)))
    fun w ⟨kw, fw, aw, bw, w20, w21⟩ => ?_)
  have sw := (VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fw (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl; exact hl.dSA; exact hl.dSB; exact hl.dSC)).trans sv
  have kw' := kuv.trans kw
  refine WP.mono (gOut3_ok (by rw [kw'.get .x27, h27]) (by rw [kw'.get .x26, h26]) sw
    (by rw [kw'.rd, kw'.wr]; exact Covers.right cst) (by rw [kw'.wr]; exact hg.kout) (by rw [kw'.wr]; exact hg.rout)
    (hg.dS _ (by simp)) hg.dKR) fun t ⟨kt, ft, bk, br⟩ => ?_
  obtain ⟨g1, g2⟩ := Prod.ext_iff.mp (GSeed.G_A0 (Bs := bytesAt s.mem (st + BitVec.ofNat 64 KEM.MB) 32 ++
    bytesAt s.mem st 32) (by rw [List.length_append, Proof.Sha3.bytesAt_length, Proof.Sha3.bytesAt_length]))
  refine ⟨(kw'.trans kt).mono (by simp [stepRegs, clobbered]), ?_, ?_, rate21_frame aw ft hg.dA,
    rate21_frame bw ft hg.dB, by rw [kt.get .x20 (by decide), w20], by rw [kt.get .x21 (by decide), w21],
    by rw [bk, g1], by rw [br, g2]⟩
  · exact (((fu.mono (by simp [step3Writes])).trans (fv.mono (by simp [step3Writes]))).trans
      (fw.mono (by simp [step3Writes]))).trans (ft.mono (by simp))
  · exact VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame
      (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pv fw (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl; exact hl.dPA; exact hl.dPB; exact hl.dPC)) ft hg.dP

/-- **That main squeeze** leaks only its public pointers. -/
theorem slotG_relCT {σ₁ σ₂ : State} {p a b st K R Bf : Addr} {A₁ B₁ A₂ B₂ : Spec.Sha3.State}
    (h19₁ : σ₁.gpr .x19 = p) (h20₁ : σ₁.gpr .x20 = a) (h21₁ : σ₁.gpr .x21 = b) (h27₁ : σ₁.gpr .x27 = st)
    (h26₁ : σ₁.gpr .x26 = K)
    (h19₂ : σ₂.gpr .x19 = p) (h20₂ : σ₂.gpr .x20 = a) (h21₂ : σ₂.gpr .x21 = b) (h27₂ : σ₂.gpr .x27 = st)
    (h26₂ : σ₂.gpr .x26 = K)
    (sp : σ₁.sp = σ₂.sp) (pair₁ : PairAt σ₁.mem p A₁ B₁) (pair₂ : PairAt σ₂.mem p A₂ B₂)
    (hl₁ : SlotLay p a b st R Bf σ₁) (hl₂ : SlotLay p a b st R Bf σ₂)
    (hg₁ : SlotLayG p a b st K R σ₁) (hg₂ : SlotLayG p a b st K R σ₂) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Kem16P.slotG sha3) TT := by
  unfold Impl.MlKem.AArch64.Kem16P.slotG
  refine rel_seq (rel_taint [.x27] sp (fun r hr => by rw [List.mem_singleton.mp hr]; exact h27₁.trans h27₂.symm)
      ⟨_, by taint_decide⟩)
    (gBlock3_ok h27₁ (Hybrid.covers_mono hl₁.cov (by simp)) hg₁.min)
    (gBlock3_ok h27₂ (Hybrid.covers_mono hl₂.cov (by simp)) hg₂.min)
    fun u₁ u₂ ⟨ku₁, fu₁, _⟩ ⟨ku₂, fu₂, _⟩ => ?_
  have pu₁ : PairAt u₁.mem p A₁ B₁ := VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pair₁ fu₁ (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact hl₁.dPS)
  have pu₂ : PairAt u₂.mem p A₂ B₂ := VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pair₂ fu₂ (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact hl₂.dPS)
  have c₁ := hl₁.callLay.frame ku₁.wr ku₁.sp
  have c₂ := hl₂.callLay.frame ku₂.wr ku₂.sp
  have u19₁ : u₁.gpr .x19 = p := (ku₁.get .x19).trans h19₁
  have u19₂ : u₂.gpr .x19 = p := (ku₂.get .x19).trans h19₂
  have u27₁ : u₁.gpr .x27 = st := (ku₁.get .x27).trans h27₁
  have u27₂ : u₂.gpr .x27 = st := (ku₂.get .x27).trans h27₂
  refine rel_seq (x3call_relCT (sha3 := sha3) c₁ c₂ u19₁ u19₂ u27₁ u27₂ (by rw [ku₁.sp, ku₂.sp, sp]))
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt u₁.mem st) u19₁ c₁.hq u27₁ pu₁ rfl c₁.d01 c₁.d02 c₁.d12 c₁.f2 c₁.cov
      c₁.sp c₁.f0 c₁.f1)
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt u₂.mem st) u19₂ c₂.hq u27₂ pu₂ rfl c₂.d01 c₂.d02 c₂.d12 c₂.f2 c₂.cov
      c₂.sp c₂.f0 c₂.f1)
    fun v₁ v₂ ⟨kv₁, _, pv₁, _⟩ ⟨kv₂, _, pv₂, _⟩ => ?_
  have k₁ := ku₁.trans kv₁
  have k₂ := ku₂.trans kv₂
  refine rel_seq (Hybrid.squeezeTailCall_relCT (by rw [k₁.sp, k₂.sp, sp])
      (by rw [k₁.get .x19 (by simp [clobbered]), k₂.get .x19 (by simp [clobbered]), h19₁, h19₂])
      (by rw [k₁.get .x20 (by simp [clobbered]), k₂.get .x20 (by simp [clobbered]), h20₁, h20₂])
      (by rw [k₁.get .x21 (by simp [clobbered]), k₂.get .x21 (by simp [clobbered]), h21₁, h21₂]))
    (Paired.squeezeTailCall_ok (by rw [k₁.get .x19, h19₁]) (by rw [k₁.get .x20, h20₁])
      (by rw [k₁.get .x21, h21₁]) pv₁ (fun i hi => by rw [k₁.rd, k₁.wr]; exact hl₁.hin i hi)
      (fun i hi => by rw [k₁.wr]; exact hl₁.hwa i hi) (fun i hi => by rw [k₁.wr]; exact hl₁.hwb i hi)
      hl₁.dAB hl₁.dPA hl₁.dPB hl₁.dPC hl₁.dCA hl₁.dCB
      (by rw [k₁.wr]; exact Hybrid.covers_mono hl₁.cov (by simp)))
    (Paired.squeezeTailCall_ok (by rw [k₂.get .x19, h19₂]) (by rw [k₂.get .x20, h20₂])
      (by rw [k₂.get .x21, h21₂]) pv₂ (fun i hi => by rw [k₂.rd, k₂.wr]; exact hl₂.hin i hi)
      (fun i hi => by rw [k₂.wr]; exact hl₂.hwa i hi) (fun i hi => by rw [k₂.wr]; exact hl₂.hwb i hi)
      hl₂.dAB hl₂.dPA hl₂.dPB hl₂.dPC hl₂.dCA hl₂.dCB
      (by rw [k₂.wr]; exact Hybrid.covers_mono hl₂.cov (by simp)))
    fun w₁ w₂ ⟨kw₁, _⟩ ⟨kw₂, _⟩ => ?_
  have kk₁ := k₁.trans kw₁
  have kk₂ := k₂.trans kw₂
  exact rel_taint [.x26, .x27] (by rw [kk₁.sp, kk₂.sp, sp]) (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [kk₁.get .x26, kk₂.get .x26, h26₁, h26₂]
    · rw [kk₁.get .x27, kk₂.get .x27, h27₁, h27₂]) ⟨_, by taint_decide⟩

/-! ## The main squeezes -/

/-- The main squeezes of the pair computing `G`, its PRF outputs from `bt`. -/
def sqG (sha3 : Impl.Sha3.AArch64.PairKernel) (bt b : Nat) : Prog isa :=
  if b = 0 then Impl.MlKem.AArch64.Kem16P.slotG sha3 else Impl.MlKem.AArch64.Kem16P.slotPrf sha3 KEM.RB bt (b - 1)

/-- What the pair writes beside its own: the key, `r` and two PRF outputs from `B₀`. -/
abbrev gX3 (K R B₀ : Addr) : List Region := [⟨K, 32⟩, ⟨R, 32⟩, ⟨B₀, 336⟩]

/-- After `k` of its main squeezes: `G`'s input `Bs`, or its output and the PRF outputs from its `r`. -/
def PairGJ (st K R B₀ : Addr) (Bs : List Byte) (k : Nat) (m : Mem) : Prop :=
  (k = 0 → bytesAt m (st + BitVec.ofNat 64 KEM.MB) 32 ++ bytesAt m st 32 = Bs) ∧
  (1 ≤ k → bytesAt m K 32 = (Spec.MlKem.G Bs).1 ∧ bytesAt m R 32 = (Spec.MlKem.G Bs).2) ∧
  ∀ N, N + 1 < k → Rate128 m (bufAt B₀ N) (keccakF (Noise.seedState m R N))

/-- What the pair needs of its memory. The message `e` of `S` is not read. -/
structure PairGLay (S : Impl.MlKem.AArch64.Hybrid.HSrc) (p e st K R B₀ : Addr) (s : State) : Prop where
  lay : LayX p st (gX3 K R B₀) s
  sq : SqLay S p e st s
  x27 : s.gpr .x27 = st
  x26 : s.gpr .x26 = K
  hR : st + BitVec.ofNat 64 KEM.RB = R
  min : Covers [⟨st + BitVec.ofNat 64 KEM.MB, 32⟩] (s.rd ++ s.wr)
  out : Covers (gX3 K R B₀) s.wr
  dSX : ∀ r ∈ gX3 K R B₀, (stR st).Disjoint r
  fX : ∀ r ∈ gX3 K R B₀, (frame s.sp).Disjoint r
  dKR : (Region.mk K 32).Disjoint ⟨R, 32⟩
  dKB : (Region.mk K 32).Disjoint ⟨B₀, 336⟩
  dRB : (Region.mk R 32).Disjoint ⟨B₀, 336⟩

theorem PairGLay.slotLay {S : Impl.MlKem.AArch64.Hybrid.HSrc} {p e st K R B₀ : Addr} {s v : State}
    (h : PairGLay S p e st K R B₀ s) {rs : List Reg} (kv : Keep rs s v) {k N : Nat} (hk : k < 3) (hN : N < 2) :
    SlotLay p (blockAt (p + 400) k) (blockAt (p + 904) k) st R (bufAt B₀ N) v ∧
      SlotLayG p (blockAt (p + 400) k) (blockAt (p + 904) k) st K R v := by
  have sl := (h.sq.frame kv.rd kv.wr kv.sp).stepLay hk
  have ea : blockAt (p + 400) k = p + BitVec.ofNat 64 (400 + 168 * k) := blockAt_eq p 400 k
  have eb : blockAt (p + 904) k = p + BitVec.ofNat 64 (904 + 168 * k) := blockAt_eq p 904 k
  have sB : Region.Sub (rateR (bufAt B₀ N)) ⟨B₀, 336⟩ := Offset.sub_base B₀ (by omega_using [hN])
  have mB : (⟨B₀, 336⟩ : Region) ∈ gX3 K R B₀ := by simp
  have mR : (⟨R, 32⟩ : Region) ∈ gX3 K R B₀ := by simp
  have two : ∀ {r}, r ∈ [(⟨K, 32⟩ : Region), ⟨R, 32⟩] → r ∈ gX3 K R B₀ := fun {r} hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr.elim .inl fun h => .inr (.inl h)
  have dpx : ∀ {o n : Nat}, o + n ≤ 2048 → ∀ r ∈ gX3 K R B₀, (Region.mk (p + BitVec.ofNat 64 o) n).Disjoint r :=
    fun ho r hr => (h.lay.dPX r hr).sub_left (Offset.sub_base p ho)
  have dP : ∀ r ∈ gX3 K R B₀, (pairR p).Disjoint r := fun r hr =>
    (h.lay.dPX r hr).sub_left (Region.sub_prefix (by decide : 400 ≤ 2048))
  have cB : Covers [⟨B₀, 336⟩] v.wr := by rw [kv.wr]; exact Hybrid.covers_mono h.out (by simp)
  have cR : Covers [⟨R, 32⟩] v.wr := by rw [kv.wr]; exact Hybrid.covers_mono h.out (by simp)
  exact ⟨⟨sl.cov, sl.hin, sl.hwa, sl.hwb, sl.sp, sl.dAB, sl.dPA, sl.dPB, sl.dPS, sl.dPC, sl.dSC, sl.dSA, sl.dSB,
      sl.dCA, sl.dCB, sl.fP, sl.fS, sl.fC, Covers.right cR, h.dSX _ mR, cov_off cB (by omega_using [hN]),
      (h.dSX _ mB).sub_right sB, by rw [ea]; exact (dpx (by omega_using [hk]) _ mB).sub_right sB,
      by rw [eb]; exact (dpx (by omega_using [hk]) _ mB).sub_right sB, (dP _ mB).sub_right sB,
      dpx (o := 1536) (n := 136) (by decide) _ mR, (dpx (o := 1536) (n := 136) (by decide) _ mB).sub_right sB⟩,
    ⟨by rw [kv.rd, kv.wr]; exact h.min, by rw [kv.wr]; exact Hybrid.covers_mono h.out (by simp), cR, h.dKR,
      fun r hr => h.dSX r (two hr), fun r hr => dP r (two hr),
      fun r hr => by rw [ea]; exact dpx (by omega_using [hk]) r (two hr),
      fun r hr => by rw [eb]; exact dpx (by omega_using [hk]) r (two hr)⟩⟩

/-- **The main squeezes with `G` and two PRF outputs.** -/
theorem sqG_ok {bt : Nat} (hbo : Impl.MlKem.AArch64.Kem16P.bufOff bt 1 < 65536)
    {S : Impl.MlKem.AArch64.Hybrid.HSrc} {s₀ v : State} {p e st K R B₀ : Addr} {A B : Spec.Sha3.State}
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt 0) = B₀) (hl : PairGLay S p e st K R B₀ s₀)
    {Bs : List Byte} {k : Nat} (hk : k < 3) (h : SInvX s₀ p st (gX3 K R B₀) A B (PairGJ st K R B₀ Bs) k v) :
    WP isa (sqG sha3 bt k) v (SqPost p st (gX3 K R B₀) A B (PairGJ st K R B₀ Bs) k v) := by
  have h27 : v.gpr .x27 = st := (h.keep.get .x27 (by decide)).trans hl.x27
  have h26 : v.gpr .x26 = K := (h.keep.get .x26 (by decide)).trans hl.x26
  have fv : ∀ r ∈ gX3 K R B₀, (frame v.sp).Disjoint r := by rw [h.keep.sp]; exact hl.fX
  have ea : blockAt (p + 400) k = p + BitVec.ofNat 64 (400 + 168 * k) := blockAt_eq p 400 k
  have eb : blockAt (p + 904) k = p + BitVec.ofNat 64 (904 + 168 * k) := blockAt_eq p 904 k
  have dpx : ∀ {o n : Nat}, o + n ≤ 2048 → ∀ r ∈ gX3 K R B₀, (Region.mk (p + BitVec.ofNat 64 o) n).Disjoint r :=
    fun ho r hr => (hl.lay.dPX r hr).sub_left (Offset.sub_base p ho)
  unfold sqG
  split
  · rename_i h0
    subst h0
    obtain ⟨l1, l2⟩ := hl.slotLay h.keep (k := 0) (N := 0) (by decide) (by decide)
    refine WP.mono (slotG_ok (sha3 := sha3) h.ptr h.pa h.pb h27 h26 hl.hR h.pair l1 l2)
      fun t ⟨kt, ft, pt, at', bt', t20, t21, bk, br⟩ => ⟨kt, ft.mono ?_, pt, at', bt', t20, t21,
        fun h => absurd h (by decide), fun _ => ?_, fun N hN => absurd hN (by omega_using [])⟩
    · intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with hr | hr | hr
      · exact .inl hr
      · exact .inr (.inl hr)
      · exact .inr (.inr (.inl hr))
    · rw [h.extra.1 rfl] at bk br; exact ⟨bk, br⟩
  · rename_i h0
    obtain h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
    obtain hN : k - 1 < 2 := by omega_using [hk]
    obtain ⟨l1, -⟩ := hl.slotLay h.keep hk hN
    obtain eB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt (k - 1)) = bufAt B₀ (k - 1) := by
      rw [← hB, bufAt, ptr_add]; rfl
    refine WP.mono (slotPrf_ok (sha3 := sha3) KEM.RB bt (N := k - 1) (by omega_using [hN])
      (by simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at hbo ⊢; omega_using [hbo, hN]) h.ptr h.pa h.pb h27 hl.hR
      (by decide) eB h.pair l1) fun t ⟨kt, ft, pt, at', bt', t20, t21, rt⟩ => ?_
    have sB : Region.Sub (rateR (bufAt B₀ (k - 1))) ⟨B₀, 336⟩ := Offset.sub_base B₀ (by omega_using [hN])
    -- A region of `gX3` through this squeeze, if it is apart from its buffer.
    have far : ∀ q, (∃ r ∈ gX3 K R B₀, Region.Sub q r) → q.Disjoint (rateR (bufAt B₀ (k - 1))) →
        ∀ r ∈ step3Writes p (blockAt (p + 400) k) (blockAt (p + 904) k) st v.sp ++ [rateR (bufAt B₀ (k - 1))],
          q.Disjoint r := by
      intro q ⟨x, hx, hs⟩ hd r hr
      simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
      · exact (((hl.lay.dPX x hx).sub_left (Region.sub_prefix (by decide : 400 ≤ 2048))).sub_right hs).symm
      · rw [ea]; exact ((dpx (by omega_using [hk]) x hx).sub_right hs).symm
      · rw [eb]; exact ((dpx (by omega_using [hk]) x hx).sub_right hs).symm
      · exact ((dpx (o := 1536) (n := 136) (by decide) x hx).sub_right hs).symm
      · exact ((hl.dSX x hx).sub_right hs).symm
      · exact ((fv x hx).sub_right hs).symm
      · exact hd
    have fK := far ⟨K, 32⟩ ⟨⟨K, 32⟩, by simp, fun _ h => h⟩ (hl.dKB.sub_right sB)
    have fR := far ⟨R, 32⟩ ⟨⟨R, 32⟩, by simp, fun _ h => h⟩ (hl.dRB.sub_right sB)
    refine ⟨kt, ft.sub fun r hr => ?_, pt, at', bt', t20, t21, fun h => absurd h (Nat.succ_ne_zero _), fun _ => ?_,
      fun N hN' => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · exact ⟨⟨B₀, 336⟩, by simp, by rw [List.mem_singleton.mp hr]; exact sB⟩
    · rw [bytesAt_frame ft fK (by decide), bytesAt_frame ft fR (by decide)]
      exact h.extra.2.1 h1
    · rw [seedState_frame ft fR]
      by_cases e : N = k - 1
      · subst e; exact rt
      · refine rate128_frame (h.extra.2.2 N (by omega_using [hN', e])) ft
          (far _ ⟨⟨B₀, 336⟩, by simp, Offset.sub_base B₀ (by omega_using [hN', hN])⟩
            (Offset.disjoint B₀ (by omega_using [hN', e]) (by omega_using [hN', hN]) (by omega_using [hN])))

/-- Before the first main squeeze, `G`'s input is where the pair found it. -/
theorem pairGJ_zero {p st K R B₀ : Addr} {s : State} (dSP : (stR st).Disjoint ⟨p, 2048⟩)
    (dMP : (Region.mk (st + BitVec.ofNat 64 KEM.MB) 32).Disjoint ⟨p, 2048⟩) {m : Mem} (hf : Frame [⟨p, 2048⟩] s.mem m) :
    PairGJ st K R B₀ (bytesAt s.mem (st + BitVec.ofNat 64 KEM.MB) 32 ++ bytesAt s.mem st 32) 0 m :=
  ⟨fun _ => by
    rw [bytesAt_frame hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact dMP) (by decide),
      bytesAt_frame hf (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact dSP.sub_left (Region.sub_prefix (by decide : 32 ≤ 200))) (by decide)],
    fun h => absurd h (by decide), fun N h => absurd h (Nat.not_lt_zero _)⟩

/-- What the main squeezes left, after writes apart from it. -/
theorem pairGJ_three {st K R B₀ : Addr} {Bs : List Byte} {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, ∀ x ∈ gX3 K R B₀, x.Disjoint r) (h : PairGJ st K R B₀ Bs 3 m) : PairGJ st K R B₀ Bs 3 m' :=
  ⟨fun h => absurd h (by decide), fun _ => by
    rw [bytesAt_frame hf (fun r hr => hd r hr ⟨K, 32⟩ (by simp)) (by decide),
      bytesAt_frame hf (fun r hr => hd r hr ⟨R, 32⟩ (by simp)) (by decide)]
    exact h.2.1 (by decide), fun N hN => by
    rw [seedState_frame hf (fun r hr => hd r hr ⟨R, 32⟩ (by simp))]
    exact rate128_frame (h.2.2 N hN) hf fun r hr =>
      (hd r hr ⟨B₀, 336⟩ (by simp)).sub_left (Offset.sub_base B₀ (by omega_using [hN]))⟩

theorem sqG_relCT {bt : Nat} (h4 : 4096 ≤ bt) {S : Impl.MlKem.AArch64.Hybrid.HSrc} {s₁ s₂ v₁ v₂ : State}
    {p e st K R B₀ : Addr} {A₁ B₁ A₂ B₂ : Spec.Sha3.State} {J₁ J₂ : Nat → Mem → Prop}
    (hl₁ : PairGLay S p e st K R B₀ s₁) (hl₂ : PairGLay S p e st K R B₀ s₂) (sp : s₁.sp = s₂.sp) {k : Nat} (hk : k < 3)
    (h₁ : SInvX s₁ p st (gX3 K R B₀) A₁ B₁ J₁ k v₁) (h₂ : SInvX s₂ p st (gX3 K R B₀) A₂ B₂ J₂ k v₂) :
    RelCT isa (Eq2 v₁ v₂) (sqG sha3 bt k) TT := by
  have h27₁ : v₁.gpr .x27 = st := (h₁.keep.get .x27 (by decide)).trans hl₁.x27
  have h27₂ : v₂.gpr .x27 = st := (h₂.keep.get .x27 (by decide)).trans hl₂.x27
  have h26₁ : v₁.gpr .x26 = K := (h₁.keep.get .x26 (by decide)).trans hl₁.x26
  have h26₂ : v₂.gpr .x26 = K := (h₂.keep.get .x26 (by decide)).trans hl₂.x26
  have spv : v₁.sp = v₂.sp := by rw [h₁.keep.sp, h₂.keep.sp, sp]
  obtain hN : k - 1 < 2 := by omega_using [hk]
  obtain ⟨l₁, g₁⟩ := hl₁.slotLay h₁.keep hk hN
  obtain ⟨l₂, g₂⟩ := hl₂.slotLay h₂.keep hk hN
  unfold sqG
  split
  · exact slotG_relCT (sha3 := sha3) h₁.ptr h₁.pa h₁.pb h27₁ h26₁ h₂.ptr h₂.pa h₂.pb h27₂ h26₂ spv h₁.pair h₂.pair
      l₁ l₂ g₁ g₂
  · exact slotPrf_relCT (sha3 := sha3) KEM.RB bt (N := k - 1) (by omega_using [hN])
      (by simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; omega_using [h4]) h₁.ptr h₁.pa h₁.pb h27₁ h₂.ptr h₂.pa h₂.pb
      h27₂ spv hl₁.hR (by decide) h₁.pair h₂.pair l₁ l₂

theorem pairG_eq (L : KemLay) (a : Nat) : Impl.MlKem.AArch64.Kem16P.pairG sha3 L a =
    Impl.MlKem.AArch64.Kem16P.pairOf sha3 KEM.SB KEM.SS KEM.AH L a (sqG sha3 (KEM.TP L)) := rfl

end VG.Proof.MlKem.AArch64.Kem16P
