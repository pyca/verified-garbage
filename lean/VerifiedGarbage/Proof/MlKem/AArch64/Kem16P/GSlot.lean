module

public import VerifiedGarbage.Proof.MlKem.KPke
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Squeeze
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Squeeze
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.Simd64

/-! # `G` in the pair's second state

`G(m ‖ H(ek))` (SHA3-512 of 64 bytes) is one permutation of its padded block,
`GSeed.A0`, and its two halves are the first 64 bytes of the state after it
(`G_A0`). `gBlock_ok`: `Kem16P.gBlock` copies `H(ek)`, the first 32 bytes of
the third state, to `HB`, then sets the second state of the pair at `x19` to
`G`'s padded block of `m` (at `MB`) and `H(ek)`; `gOut_ok`: `Kem16P.gOut`
copies `G`'s output, from the second state's stream buffer after the
permutation, to the key and to `RB`. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P.GSeed
open VG VG.Spec.Sha3
open VG.Proof.Sha3 (Rep byteOf xorByte byteOf_xorByte byteOf_xorBytes absorb_pad iterF)
open VG.Proof.MlKem (padded)

/-- The state whose permutation is the absorbed padded 64-byte message (rate 72). -/
def A0 (Bs : List Byte) : Spec.Sha3.State := xorByte (xorByte (Rep 72 Bs) 64 0x06) 71 0x80

theorem padded_A0 {Bs : List Byte} (h : Bs.length = 64) :
    padded 72 Spec.Sha3.sha3Suffix Bs = keccakF (A0 Bs) := by
  rw [padded, absorb_pad (by decide) (by decide), h]; rfl

theorem byteOf_A0 {Bs : List Byte} (h : Bs.length = 64) {q : Nat} (hq : q < 200) :
    byteOf (A0 Bs) q = if q < 64 then Bs.getD q 0 else if q = 64 then 0x06 else if q = 71 then 0x80 else 0 := by
  have hz : byteOf Spec.Sha3.zero q = 0 := by
    simp only [byteOf, Spec.Sha3.zero, getElem!_pos (Vector.replicate 25 (0 : BitVec 64)) (q / 8) (by omega_using [hq]),
      Vector.getElem_replicate]
    apply BitVec.eq_of_getLsbD_eq; intro j _; simp
  have ha : Spec.Sha3.absorb 72 Bs = Spec.Sha3.zero := by simp [Spec.Sha3.absorb, h]
  have hr : byteOf (Rep 72 Bs) q = Bs.getD q 0 := by
    rw [Rep, ha, byteOf_xorBytes _ _ hq, hz, h, show 72 * (64 / 72) = 0 from rfl, List.drop_zero]
    exact BitVec.zero_xor
  have hd : ∀ q, 64 ≤ q → Bs.getD q 0 = 0 := fun q hq' => by
    rw [List.getD, List.getElem?_eq_none (by omega_using [h, hq'])]; rfl
  rw [A0, byteOf_xorByte _ _ _ hq, byteOf_xorByte _ _ _ hq, hr]
  by_cases e1 : q < 64
  · rw [ite_eq_right (show ¬ q = 71 by omega_using [e1]), ite_eq_right (show ¬ q = 64 by omega_using [e1]), ite_eq_left e1]
  · rw [ite_eq_right e1, hd q (by omega_using [e1])]
    by_cases e2 : q = 64
    · rw [ite_eq_right (show ¬ q = 71 by omega_using [e2]), ite_eq_left e2, ite_eq_left e2]; exact BitVec.zero_xor
    · rw [ite_eq_right e2, ite_eq_right e2]
      by_cases e3 : q = 71
      · rw [ite_eq_left e3, ite_eq_left e3]; exact BitVec.zero_xor
      · rw [ite_eq_right e3, ite_eq_right e3]

/-- **`G`'s output**: the two halves of `G(Bs)` are the first 64 bytes of the
permuted padded block. -/
theorem G_A0 {Bs : List Byte} (hl : Bs.length = 64) :
    Spec.MlKem.G Bs = (squeezeFrom 72 (keccakF (A0 Bs)) 0 32, squeezeFrom 72 (keccakF (A0 Bs)) 32 32) := by
  rw [Proof.MlKem.G_eq, padded_A0 hl]

end VG.Proof.MlKem.AArch64.Kem16P.GSeed

namespace VG.Proof.MlKem.AArch64.Kem16P
open VG VG.AArch64 VG.Proof.MlKem.AArch64
open VG.Spec.Sha3 (stateAt bytesAt keccakF)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR wordAddr)
open VG.Proof.MlKem.AArch64.Paired (rateR21 Rate21)

/-- `G`'s padded block, its message `m` at `pm` and `H(ek)` at `ph`. -/
def gState (m : Mem) (pm ph : Addr) : Spec.Sha3.State := Vector.ofFn fun i : Fin 25 =>
  if i.val < 4 then m.readW (pm + BitVec.ofNat 64 (8 * i.val)) 64
  else if i.val < 8 then m.readW (ph + BitVec.ofNat 64 (8 * (i.val - 4))) 64
  else if i.val = 8 then 0x8000000000000006 else 0

theorem gState_get (m : Mem) (pm ph : Addr) {i : Nat} (hi : i < 25) :
    (gState m pm ph)[i]! = if i < 4 then m.readW (pm + BitVec.ofNat 64 (8 * i)) 64
      else if i < 8 then m.readW (ph + BitVec.ofNat 64 (8 * (i - 4))) 64
      else if i = 8 then 0x8000000000000006 else 0 := by
  rw [getElem!_pos _ i hi]
  unfold gState
  rw [Vector.getElem_ofFn]

theorem gBytes_get (m : Mem) (pm ph : Addr) (j : Nat) :
    (bytesAt m pm 32 ++ bytesAt m ph 32).getD j 0 =
      if j < 32 then m (pm + BitVec.ofNat 64 j) else if j < 64 then m (ph + BitVec.ofNat 64 (j - 32)) else 0 := by
  by_cases hj : j < 32
  · rw [ite_eq_left hj, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [Proof.Sha3.bytesAt_length]; exact hj)]
    exact Proof.MlKem.bytesAt_getD m pm hj
  · rw [ite_eq_right hj, List.getD_eq_getElem?_getD, List.getElem?_append_right
      (by rw [Proof.Sha3.bytesAt_length]; omega_using [hj]), Proof.Sha3.bytesAt_length]
    by_cases h64 : j < 64
    · rw [ite_eq_left h64, ← List.getD_eq_getElem?_getD]
      exact Proof.MlKem.bytesAt_getD m ph (by omega_using [hj, h64])
    · rw [ite_eq_right h64, List.getElem?_eq_none (by rw [Proof.Sha3.bytesAt_length]; omega_using [h64])]
      rfl

theorem g8_byte : ∀ k < 8, (0x8000000000000006 : BitVec 64).extractLsb' (8 * k) 8 =
    if k = 0 then 0x06 else if k = 7 then 0x80 else 0 := by decide +kernel

theorem gState_eq (m : Mem) (pm ph : Addr) :
    gState m pm ph = GSeed.A0 (bytesAt m pm 32 ++ bytesAt m ph 32) := by
  apply Proof.Sha3.ext_bytes
  intro j hj
  rw [GSeed.byteOf_A0 (by simp [Proof.Sha3.bytesAt_length]) hj]
  unfold Proof.Sha3.byteOf
  rw [gState_get m pm ph (by omega_using [hj])]
  by_cases h32 : j < 32
  · rw [ite_eq_left (by omega_using [h32] : j/8 < 4), ite_eq_left (by omega_using [h32] : j < 64), gBytes_get,
      ite_eq_left h32]
    change (m.read (pm+BitVec.ofNat 64 (8*(j/8))) 8).extractLsb' (8*(j%8)) 8 = _
    rw [Mem.extractLsb'_read m _ (by omega_using []),BitVec.add_assoc,← BitVec.ofNat_add,
      show 8*(j/8)+j%8 = j by omega_using []]
  · rw [ite_eq_right (by omega_using [h32] : ¬ j/8 < 4)]
    by_cases h64 : j < 64
    · rw [ite_eq_left (by omega_using [h32, h64] : j/8 < 8), ite_eq_left h64, gBytes_get, ite_eq_right h32,
        ite_eq_left h64]
      change (m.read (ph+BitVec.ofNat 64 (8*(j/8-4))) 8).extractLsb' (8*(j%8)) 8 = _
      rw [Mem.extractLsb'_read m _ (by omega_using []),BitVec.add_assoc,← BitVec.ofNat_add,
        show 8*(j/8-4)+j%8 = j - 32 by omega_using [h32]]
    · rw [ite_eq_right (by omega_using [h64] : ¬ j/8 < 8), ite_eq_right h64]
      by_cases h8 : j/8 = 8
      · rw [ite_eq_left h8, g8_byte (j%8) (by omega_using [])]
        by_cases e0 : j = 64
        · subst j; rfl
        · by_cases e7 : j = 71
          · subst j; rfl
          · simp (disch := omega) only [ite_eq_right]
      · rw [ite_eq_right h8]
        simp (disch := omega_arith) only [ite_eq_right]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp

/-- `movk` of the top halfword. -/
theorem wp_movk3 {s : State} {is : List Instr} {Q : State → Prop} {d : Reg} {imm : BitVec 16}
    (k : ∀ s', Only [d] s s' →
      s'.gpr d = (s.gpr d &&& ~~~((0xFFFF : BitVec 64) <<< 48) ||| imm.setWidth 64 <<< 48) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.movk .x d imm 3 :: is)) s Q :=
  wp_x (by simp only [exec, State.read, Size.bits, BitVec.setWidth_eq]; rfl) k

/-- After `k` words of `G`'s padded block, from `s`, into the second state of
the pair at `p`: the words of the first state, and all else outside the pair,
as they were. -/
def GInv (s : State) (p : Addr) (v : Nat → BitVec 64) (k : Nat) (t : State) : Prop :=
  Keep [.x9] s t ∧ Frame [pairR p] s.mem t.mem ∧
    (∀ j < k, t.mem.readW (p + BitVec.ofNat 64 (8 + 16 * j)) 64 = v j) ∧
    ∀ a : Addr, (∀ j < k, Mem.Sep a 8 (p + BitVec.ofNat 64 (8 + 16 * j)) 8) → t.mem.readW a 64 = s.mem.readW a 64

theorem GInv.mem {s t u : State} {p : Addr} {v : Nat → BitVec 64} {k : Nat} (h : GInv s p v k t)
    (hk : Keep [.x9] t u) (hm : u.mem = t.mem) : GInv s p v k u := by
  obtain ⟨kt, ft, wt, ot⟩ := h
  exact ⟨(kt.trans hk).mono (by simp), by rw [hm]; exact ft, fun j hj => by rw [hm]; exact wt j hj,
    fun a ha => by rw [hm]; exact ot a ha⟩

theorem gstore_step {k : Nat} {s t : State} {p : Addr} {v : Nat → BitVec 64}
    (hk : k < 25) (hp : s.gpr .x19 = p) (hWin : Covers [pairR p] s.wr)
    (hI : GInv s p v k t) (hv : t.gpr .x9 = v k) :
    WP isa (.block [.str .x .x9 .x19 (8 + 16 * k)]) t (GInv s p v (k + 1)) := by
  obtain ⟨kt, ft, wt, ot⟩ := hI
  have hc : (pairR p).Contains (p + BitVec.ofNat 64 (8 + 16 * k)) 8 :=
    Offset.contains_base p (by omega_using [hk]) (by omega_using [hk])
  refine wp_strx (a := p + BitVec.ofNat 64 (8 + 16 * k)) ⟨by omega_using [], by omega_using [hk]⟩
    (by rw [kt.get .x19 (by decide), hp])
    (by rw [kt.wr]; exact hWin _ _ ⟨_, List.mem_singleton_self _, hc⟩) fun u hu => wp_nil ?_
  have hm : u.mem = t.mem.writeW (p + BitVec.ofNat 64 (8 + 16 * k)) (t.gpr .x9) := hu.mem
  refine ⟨kt.trans hu.keep |>.mono (by simp), ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [hm]; exact ft.writeW (List.mem_singleton_self _) _ hc
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Mem.readW_writeW_sep (sep_off p (.inl (by omega_using [hj])) (by omega_using [hj, hk])
        (by omega_using [hk])) (by decide)]
      exact wt j hj
    · rw [Mem.readW_writeW_self64, hv]
  · rw [hm, Mem.readW_writeW_sep (ha k (Nat.lt_succ_self k)) (by decide)]
    exact ot a fun j hj => ha j (Nat.lt_succ_of_lt hj)

/-- **The words of `G`'s padded block** into the second state of the pair at
`p`, `m` at `pm` and `H(ek)` at `ph`. -/
theorem gWords_ok {s : State} {p D pm ph : Addr} (hp : s.gpr .x19 = p) (hD : s.gpr .x27 = D)
    (hm : D + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB = pm)
    (hh : D + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB = ph)
    (hWin : Covers [pairR p] s.wr)
    (hmin : Covers [⟨pm, 32⟩] (s.rd ++ s.wr)) (hhin : Covers [⟨ph, 32⟩] (s.rd ++ s.wr))
    (dm : (pairR p).Disjoint ⟨pm, 32⟩) (dh : (pairR p).Disjoint ⟨ph, 32⟩) :
    WP isa (.block ((List.range 25).flatMap Impl.MlKem.AArch64.Kem16P.gWord)) s
      (GInv s p (fun k => (gState s.mem pm ph)[k]!) 25) := by
  refine wp_range_flatMap (M := isa) (GInv s p (fun k => (gState s.mem pm ph)[k]!)) (fun k t hk hI => ?_) 25
    (Nat.le_refl _) s ⟨Keep.refl _ _, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  have hget := gState_get s.mem pm ph hk
  -- A word loaded from `base + 8 j`, `j < 4`, of a region the pair misses.
  have load : ∀ {base : Addr} {off j : Nat}, j < 4 → off % 8 = 0 → off + 32 ≤ 4096 * 8 →
      D + BitVec.ofNat 64 off = base → Covers [⟨base, 32⟩] (s.rd ++ s.wr) → (pairR p).Disjoint ⟨base, 32⟩ →
      ∀ val : BitVec 64, val = s.mem.readW (base + BitVec.ofNat 64 (8 * j)) 64 → val = (gState s.mem pm ph)[k]! →
      WP isa (.block [.ldr .x .x9 .x27 (off + 8 * j), .str .x .x9 .x19 (8 + 16 * k)]) t
        (GInv s p (fun k => (gState s.mem pm ph)[k]!) (k + 1)) := by
    intro base off j hj ho hlim hb hin hdj val hval hvk
    have kt := hI.1
    have ft := hI.2.1
    have hc : (⟨base, 32⟩ : Region).Contains (base + BitVec.ofNat 64 (8 * j)) 8 :=
      Offset.contains_base base (by omega_using [hj]) (by omega_using [hj])
    refine wp_ldrx (a := base + BitVec.ofNat 64 (8 * j)) ⟨by omega_using [ho], by omega_using [hlim, hj]⟩
      (by rw [kt.get .x27 (by decide), hD, ← hb, BitVec.add_assoc, ← BitVec.ofNat_add])
      (by rw [kt.rd, kt.wr]; exact hin _ _ ⟨_, List.mem_singleton_self _, hc⟩) fun u hu e => ?_
    refine gstore_step hk hp hWin (hI.mem hu.keep hu.mem) ?_
    rw [e, ← hvk, hval]
    exact ft.readW (r := ⟨base, 32⟩) hc (fun r hr => by rw [List.mem_singleton.mp hr]; exact hdj.symm) (by decide)
  unfold Impl.MlKem.AArch64.Kem16P.gWord
  by_cases h4 : k < 4
  · rw [ite_eq_left h4]
    exact load h4 (by decide) (by decide) hm hmin dm _ rfl (by rw [hget, ite_eq_left h4])
  · rw [ite_eq_right h4]
    by_cases h8 : k < 8
    · rw [ite_eq_left h8]
      exact load (j := k - 4) (by omega_using [h4, h8]) (by decide) (by decide) hh hhin dh _ rfl
        (by rw [hget, ite_eq_right h4, ite_eq_left h8])
    · rw [ite_eq_right h8]
      by_cases e8 : k = 8
      · rw [ite_eq_left e8]
        refine wp_movz fun u hu eu => wp_movk3 fun w hw ew => ?_
        refine gstore_step hk hp hWin ((hI.mem hu.keep hu.mem).mem hw.keep hw.mem) ?_
        rw [ew, eu, hget, ite_eq_right h4, ite_eq_right h8, ite_eq_left e8]; decide
      · rw [ite_eq_right e8]
        refine wp_movz fun u hu eu => ?_
        refine gstore_step hk hp hWin (hI.mem hu.keep hu.mem) ?_
        rw [eu, hget, ite_eq_right h4, ite_eq_right h8, ite_eq_right e8]; rfl

/-- A range at an offset of a covered region is covered. -/
theorem cov_off {X : List Region} {p : Addr} {N : Nat} (h : Covers [⟨p, N⟩] X) {o n : Nat} (ho : o + n ≤ N) :
    Covers [⟨p + BitVec.ofNat 64 o, n⟩] X :=
  (Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨_, List.mem_singleton_self _, o, rfl, ho⟩).trans h

/-- **`G`'s padded block into the second state of the pair at `p`**, after
`H(ek)`, the first 32 bytes of the third state at `st`, to `HB`. -/
theorem gBlock_ok {s : State} {p st : Addr} {A B : Spec.Sha3.State}
    (h19 : s.gpr .x19 = p) (h28 : s.gpr .x27 = st) (pair : PairAt s.mem p A B)
    (hS : Covers [⟨st, 32⟩] (s.rd ++ s.wr)) (hWin : Covers [pairR p] s.wr)
    (hHB : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩] s.wr)
    (hMB : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩] (s.rd ++ s.wr))
    (dPH : (pairR p).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩)
    (dPM : (pairR p).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.gBlock) s fun t =>
      Keep [.x9] s t ∧ Frame [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩, pairR p] s.mem t.mem ∧
      PairAt t.mem p A (GSeed.A0 (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
        bytesAt s.mem st 32)) := by
  obtain e0 : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.ST = st := BitVec.add_zero st
  obtain dSH : (Region.mk st 32).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩ :=
    Offset.base_disjoint st (by decide) (by decide)
  obtain dHM : (Region.mk (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB) 32).Disjoint
      ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩ :=
    Offset.disjoint st (by decide) (by decide) (by decide)
  unfold Impl.MlKem.AArch64.Kem16P.gBlock
  rw [WP.block_append_iff]
  refine WP.mono (KeyGen.copy_ok (S := st) (D := st) (so := Impl.MlKem.AArch64.KEM.ST)
    (dO := Impl.MlKem.AArch64.KEM.HB) (by decide) (by decide) (by decide) (by decide)
    (by rw [e0]; exact dSH) h28 h28 (by rw [e0]; exact hS) hHB) fun u ⟨ku, fu, bu⟩ => ?_
  refine WP.mono (gWords_ok (p := p) (pm := st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB)
    (ph := st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB) (by rw [ku.get .x19 (by decide), h19])
    (by rw [ku.get .x27 (by decide), h28]) rfl rfl
    (by rw [ku.wr]; exact hWin) (by rw [ku.rd, ku.wr]; exact hMB) (by rw [ku.rd, ku.wr]; exact Covers.right hHB)
    dPM dPH) fun t ⟨kt, ft, wt, ot⟩ => ⟨(ku.trans kt).mono (by simp), (fu.mono (by simp)).trans (ft.mono (by simp)), ?_⟩
  rw [e0] at bu
  obtain eG : gState u.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB)
      (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB) =
      GSeed.A0 (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++ bytesAt s.mem st 32) := by
    rw [gState_eq, bu, bytesAt_frame fu (fun r hr => by rw [List.mem_singleton.mp hr]; exact dHM.symm) (by decide)]
  intro i hi
  have hlo : t.mem.readW (wordAddr p i) 64 = s.mem.readW (wordAddr p i) 64 := by
    refine (ot (wordAddr p i) fun j hj => ?_).trans ?_
    · rcases Nat.lt_or_ge j i with h | h
      · exact sep_off p (.inr (by omega_using [h])) (by omega_using [hi]) (by omega_using [hj])
      · exact sep_off p (.inl (by omega_using [h])) (by omega_using [hi]) (by omega_using [hj])
    · exact fu.readW (r := pairR p) (Offset.contains_base p (by omega_using [hi]) (by omega_using [hi]))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact dPH) (by decide)
  have hhi : wordAddr p i + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (8 + 16 * i) := by
    rw [wordAddr, ptr_add, Nat.add_comm]
  rw [read16_dwords, hlo, hhi, wt i hi, eG]
  have h0 := pair i hi
  rw [read16_dwords] at h0
  have e0' := congrArg (fun v => vdword v 0) h0
  simp only [vdword_ofVDwords_0] at e0'
  rw [e0']

/-- The 32 bytes at `q + o`, `o + 32 ≤ 64`, of a state's first eight words at `q`. -/
theorem bytesAt_rate72 {m : Mem} {q : Addr} {S : Spec.Sha3.State}
    (h : ∀ i < 8, m.readW (q + BitVec.ofNat 64 (8 * i)) 64 = S[i]!) {o : Nat} (ho : o + 32 ≤ 64) :
    bytesAt m (q + BitVec.ofNat 64 o) 32 = Spec.Sha3.squeezeFrom 72 S o 32 := by
  apply List.ext_getElem
  · rw [Proof.Sha3.bytesAt_length, Proof.Sha3.length_squeezeFrom (by decide) (by decide)]
  · intro i h1 h2
    obtain hi : i < 32 := by simpa only [Proof.Sha3.bytesAt_length] using h1
    rw [Proof.Sha3.squeezeFrom_getElem (by decide) (by decide) _ hi,
      Nat.div_eq_of_lt (by omega_using [hi, ho] : o + i < 72), Nat.mod_eq_of_lt (by omega_using [hi, ho] : o + i < 72)]
    show _ = Proof.Sha3.byteOf S (o + i)
    rw [Proof.Sha3.byteOf_eq' _ (by omega_using [hi, ho]), ← getElem!_pos S ((o + i) / 8) (by omega_using [hi, ho]),
      ← h _ (by omega_using [hi, ho])]
    simp only [bytesAt, List.getElem_map, List.getElem_range, Mem.readW]
    rw [show (m.read (q + BitVec.ofNat 64 (8 * ((o + i) / 8))) (64 / 8)).setWidth 64
        = m.read (q + BitVec.ofNat 64 (8 * ((o + i) / 8))) 8 from BitVec.setWidth_eq _,
      Mem.extractLsb'_read m _ (show (o + i) % 8 < 8 by omega_arith), BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 8 * ((o + i) / 8) + (o + i) % 8 = o + i by omega_arith]

/-- **`G`'s output** from the second state's stream buffer at `x19 + 904` to
the key at `x26` and to `RB`. -/
theorem gOut_ok {s : State} {p st K : Addr} {S : Spec.Sha3.State}
    (h19 : s.gpr .x19 = p) (h28 : s.gpr .x27 = st) (h26 : s.gpr .x26 = K)
    (hS : Rate21 s.mem (p + BitVec.ofNat 64 904) S)
    (hin : Covers [rateR21 (p + BitVec.ofNat 64 904)] (s.rd ++ s.wr)) (hK : Covers [⟨K, 32⟩] s.wr)
    (hR : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩] s.wr)
    (dBK : (rateR21 (p + BitVec.ofNat 64 904)).Disjoint ⟨K, 32⟩)
    (dBR : (rateR21 (p + BitVec.ofNat 64 904)).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩)
    (dKR : (Region.mk K 32).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.gOut) s fun t =>
      Keep [.x9] s t ∧ Frame [⟨K, 32⟩, ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩] s.mem t.mem ∧
      bytesAt t.mem K 32 = Spec.Sha3.squeezeFrom 72 S 0 32 ∧
      bytesAt t.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32 = Spec.Sha3.squeezeFrom 72 S 32 32 := by
  obtain k0 : K + BitVec.ofNat 64 0 = K := BitVec.add_zero K
  obtain e904 : p + BitVec.ofNat 64 904 = (p + BitVec.ofNat 64 904) + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  obtain e936 : p + BitVec.ofNat 64 936 = (p + BitVec.ofNat 64 904) + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain sub : ∀ {o : Nat}, o + 32 ≤ 168 →
      Region.Sub ⟨(p + BitVec.ofNat 64 904) + BitVec.ofNat 64 o, 32⟩ (rateR21 (p + BitVec.ofNat 64 904)) :=
    fun h => Offset.sub_base _ h
  obtain cq : ∀ {o : Nat}, o + 32 ≤ 168 →
      Covers [⟨(p + BitVec.ofNat 64 904) + BitVec.ofNat 64 o, 32⟩] (s.rd ++ s.wr) :=
    fun h => (Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_singleton_self _, _, rfl, by simp only [rateR21]; omega_using [h]⟩).trans hin
  obtain w8 : ∀ i < 8, s.mem.readW ((p + BitVec.ofNat 64 904) + BitVec.ofNat 64 (8 * i)) 64 = S[i]! :=
    fun i hi => hS i (by omega_using [hi])
  unfold Impl.MlKem.AArch64.Kem16P.gOut
  rw [WP.block_append_iff]
  refine WP.mono (KeyGen.copy_ok (S := p) (D := K) (so := 904) (dO := 0)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [k0, e904]; exact dBK.sub_left (sub (by decide))) h19 h26
    (by rw [e904]; exact cq (by decide))
    (by rw [k0]; exact hK)) fun u ⟨ku, fu, bu⟩ => ?_
  rw [k0] at fu bu
  rw [e904, bytesAt_rate72 w8 (by decide)] at bu
  refine WP.mono (KeyGen.copy_ok (S := p) (D := st) (so := 936)
    (dO := Impl.MlKem.AArch64.KEM.RB) (by decide) (by decide) (by decide) (by decide)
    (by rw [e936]; exact dBR.sub_left (sub (by decide)))
    (by rw [ku.get .x19 (by decide), h19]) (by rw [ku.get .x27 (by decide), h28])
    (by rw [e936, ku.rd, ku.wr]; exact cq (by decide))
    (by rw [ku.wr]; exact hR)) fun t ⟨kt, ft, bt⟩ => ?_
  rw [e936, bytesAt_frame fu (fun r hr => by rw [List.mem_singleton.mp hr]; exact dBK.sub_left (sub (by decide)))
    (by decide), bytesAt_rate72 w8 (by decide)] at bt
  refine ⟨(ku.trans kt).mono (by simp), (fu.mono (by simp)).trans (ft.mono (by simp)), ?_, bt⟩
  rw [bytesAt_frame ft (fun r hr => by rw [List.mem_singleton.mp hr]; exact dKR) (by decide), bu]

/-! ## The main squeeze computing `G` -/

section
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR wordAddr outAddr)
open VG.Proof.Sha3.AArch64.Neon.X2 (callR)
open VG.Proof.MlKem.AArch64.Paired (rateR21 Rate21)
open VG.Proof.MlKem.AArch64.Hybrid (stepRegs clobbered frame)

/-- The memory of the main squeeze computing `G`: the pair at `p`, its outputs at
`a` and `b`, the third state at `st` with `HB`, `MB` and `RB` after it, and the key at `K`. -/
structure GLay (p a b st K : Addr) (s : State) : Prop where
  cov : Covers [pairR p, stR st, callR (p + 1536)] s.wr
  hin : ∀ i < 25, InRegions (s.rd ++ s.wr) (wordAddr p i) 16
  hwa : ∀ i < 21, InRegions s.wr (outAddr a i) 8
  hwb : ∀ i < 21, InRegions s.wr (outAddr b i) 8
  bcov : Covers [rateR21 b] s.wr
  hb : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩] s.wr
  mb : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩] (s.rd ++ s.wr)
  kout : Covers [⟨K, 32⟩] s.wr
  rout : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩] s.wr
  dAB : (rateR21 a).Disjoint (rateR21 b)
  dPA : (pairR p).Disjoint (rateR21 a)
  dPB : (pairR p).Disjoint (rateR21 b)
  dPS : (pairR p).Disjoint (stR st)
  dPC : (pairR p).Disjoint (callR (p + 1536))
  dPH : (pairR p).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩
  dPM : (pairR p).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩
  dPK : (pairR p).Disjoint ⟨K, 32⟩
  dPR : (pairR p).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩
  dSC : (stR st).Disjoint (callR (p + 1536))
  dSA : (stR st).Disjoint (rateR21 a)
  dSB : (stR st).Disjoint (rateR21 b)
  dSK : (stR st).Disjoint ⟨K, 32⟩
  dCA : (callR (p + 1536)).Disjoint (rateR21 a)
  dCB : (callR (p + 1536)).Disjoint (rateR21 b)
  fC : (frame s.sp).Disjoint (callR (p + 1536))
  dKA : (Region.mk K 32).Disjoint (rateR21 a)
  dKB : (Region.mk K 32).Disjoint (rateR21 b)
  dKR : (Region.mk K 32).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩
  dRA : (Region.mk (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32).Disjoint (rateR21 a)
  dRB : (Region.mk (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32).Disjoint (rateR21 b)
  sp : 128 ≤ s.sp.toNat
  fP : (frame s.sp).Disjoint (pairR p)

/-- What the main squeeze computing `G` writes. -/
def gWrites (p a b st K sp : Addr) : List Region :=
  [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩, stR st, pairR p, callR (p + 1536), frame sp,
    rateR21 a, rateR21 b, ⟨K, 32⟩, ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩]

/-- `gBlock_ok` from the step's layout. -/
theorem gBlock_lay {s : State} {p a b st K : Addr} {A B : Spec.Sha3.State}
    (h19 : s.gpr .x19 = p) (h28 : s.gpr .x27 = st) (pair : PairAt s.mem p A B) (hl : GLay p a b st K s) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.gBlock) s fun t =>
      Keep [.x9] s t ∧ Frame [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩, pairR p] s.mem t.mem ∧
      PairAt t.mem p A (GSeed.A0 (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
        bytesAt s.mem st 32)) := by
  have cst : Covers [stR st] s.wr := Hybrid.covers_mono hl.cov (by simp)
  have cP : Covers [pairR p] s.wr := Hybrid.covers_mono hl.cov (by simp)
  obtain cS : Covers [⟨st, 32⟩] (s.rd ++ s.wr) :=
    Covers.right ((Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_singleton_self _, 0, (BitVec.add_zero st).symm, by simp [stR]⟩).trans cst)
  exact gBlock_ok h19 h28 pair cS cP hl.hb hl.mb hl.dPH hl.dPM

/-- **The main squeeze computing `G(m ‖ H(ek))` in the second state**, `m` at
`MB` and `H(ek)` the first 32 bytes of the third state: its halves to the key
at `K` and to `RB`. -/
theorem stepG_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {s : State} {p a b st K : Addr} {A B : Spec.Sha3.State}
    (h19 : s.gpr .x19 = p) (h20 : s.gpr .x20 = a) (h21 : s.gpr .x21 = b) (h28 : s.gpr .x27 = st)
    (h26 : s.gpr .x26 = K) (hb : p + BitVec.ofNat 64 904 = b) (pair : PairAt s.mem p A B) (hl : GLay p a b st K s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.stepG sha3) s fun t =>
      Keep stepRegs s t ∧ Frame (gWrites p a b st K s.sp) s.mem t.mem ∧
      (∃ B', PairAt t.mem p (keccakF A) B') ∧
      Rate21 t.mem a (keccakF A) ∧
      t.gpr .x20 = a + 168 ∧ t.gpr .x21 = b + 168 ∧
      bytesAt t.mem K 32 = (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
        bytesAt s.mem st 32)).1 ∧
      bytesAt t.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32 =
        (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
          bytesAt s.mem st 32)).2 := by
  unfold Impl.MlKem.AArch64.Kem16P.stepG
  have cPC : Covers [pairR p, callR (p + 1536)] s.wr := Hybrid.covers_mono hl.cov (by simp)
  refine WP.seq (WP.mono (gBlock_lay h19 h28 pair hl)
    fun u ⟨ku, fu, pu⟩ => ?_)
  refine WP.seq (WP.mono (Paired.plainStep_ok (sha3 := sha3) (by rw [ku.get .x19 (by decide), h19])
    (by rw [ku.get .x20 (by decide), h20]) (by rw [ku.get .x21 (by decide), h21]) pu
    (fun i hi => by rw [ku.rd, ku.wr]; exact hl.hin i hi)
    (fun i hi => by rw [ku.wr]; exact hl.hwa i hi) (fun i hi => by rw [ku.wr]; exact hl.hwb i hi)
    hl.dAB hl.dPA hl.dPB hl.dPC hl.dCA hl.dCB (by rw [ku.wr]; exact cPC) (by rw [ku.sp]; omega_using [hl.sp])
    (by rw [ku.sp]; exact (hl.fP.sub_left (below_sub (sp := s.sp) (a := 48) (b := 128) (by decide) (by decide))).symm)
    (by rw [ku.sp]; exact (hl.fC.sub_left (below_sub (sp := s.sp) (a := 48) (b := 128) (by decide) (by decide))).symm))
    fun v ⟨kv, pv, av, bv, fv, v20, v21⟩ => ?_)
  rw [ku.sp] at fv
  have kuv := ku.trans kv
  refine WP.mono (gOut_ok (p := p) (S := keccakF (GSeed.A0 (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
      bytesAt s.mem st 32))) (by rw [kuv.get .x19 (by decide), h19]) (by rw [kuv.get .x27 (by decide), h28])
    (by rw [kuv.get .x26 (by decide), h26]) (by rw [hb]; exact bv)
    (by rw [kuv.rd, kuv.wr, hb]; exact Covers.right hl.bcov) (by rw [kuv.wr]; exact hl.kout)
    (by rw [kuv.wr]; exact hl.rout) (by rw [hb]; exact hl.dKB.symm) (by rw [hb]; exact hl.dRB.symm) hl.dKR)
    fun t ⟨kt, ft, kk, kr⟩ => ?_
  obtain ⟨g1, g2⟩ := Prod.ext_iff.mp (GSeed.G_A0 (Bs := bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
    bytesAt s.mem st 32) (by simp [Proof.Sha3.bytesAt_length]))
  refine ⟨(kuv.trans kt).mono (by simp [stepRegs, clobbered, Paired.blockRegs, VG.Proof.Sha3.AArch64.Neon.X2.volatile]), ?_, ?_, ?_,
    by rw [kt.get .x20 (by decide), v20], by rw [kt.get .x21 (by decide), v21], by rw [kk, g1], by rw [kr, g2]⟩
  · refine ((fu.mono (by simp [gWrites])).trans (fv.sub fun r hr => ?_)).trans (ft.mono (by simp [gWrites]))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by simp [gWrites], fun _ h => h⟩
    · exact ⟨_, by simp [gWrites], fun _ h => h⟩
    · exact ⟨_, by simp [gWrites], fun _ h => h⟩
    · exact ⟨_, by simp [gWrites], fun _ h => h⟩
    · exact ⟨frame s.sp, by simp [gWrites], below_sub (by decide) (by decide)⟩
  · exact ⟨_, VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pv ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact hl.dPK; exact hl.dPR)⟩
  · exact rate21_frame av ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact hl.dKA.symm; exact hl.dRA.symm)

end

end VG.Proof.MlKem.AArch64.Kem16P
