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

/-! # `G` in the third state

`G(m ‖ H(ek))` (SHA3-512 of 64 bytes) is one permutation of its padded block,
`GSeed.A0`, and its two halves are the first 64 bytes of the state after it
(`bytesAt_G`). `gBlock_ok`: `Kem16P.gBlock` copies `H(ek)`, the first 32 bytes
of the third state, to `HB`, then sets the third state to `G`'s padded block
of `m` (at `MB`) and `H(ek)`; `gOut_ok`: `Kem16P.gOut` copies `G`'s output to
the key and to `RB`. -/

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

/-- 32 bytes at offset `o` of a state, `o + 32 ≤ 72`, are what it squeezes from `o` at rate 72. -/
theorem bytesAt_squeeze72 (m : Mem) (p : Addr) {o : Nat} (ho : o + 32 ≤ 72) :
    bytesAt m (p + BitVec.ofNat 64 o) 32 = squeezeFrom 72 (stateAt m p) o 32 := by
  apply List.ext_getElem
  · rw [bytesAt_length, Proof.Sha3.length_squeezeFrom (by decide) (by decide)]
  · intro i h1 h2
    obtain hi : i < 32 := by simpa only [bytesAt_length] using h1
    rw [Proof.Sha3.squeezeFrom_getElem (by decide) (by decide) _ hi,
      Nat.div_eq_of_lt (by omega_using [hi, ho] : o + i < 72), Nat.mod_eq_of_lt (by omega_using [hi, ho] : o + i < 72)]
    show _ = Proof.Sha3.byteOf (stateAt m p) (o + i)
    rw [Proof.Sha3.byteOf_stateAt _ _ (by omega_using [hi, ho])]
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`G`'s output**: the two halves of `G(Bs)` are the first 64 bytes of the
permuted padded block. -/
theorem bytesAt_G {m : Mem} {p : Addr} {Bs : List Byte} (hl : Bs.length = 64)
    (h : stateAt m p = keccakF (A0 Bs)) :
    bytesAt m p 32 = (Spec.MlKem.G Bs).1 ∧ bytesAt m (p + BitVec.ofNat 64 32) 32 = (Spec.MlKem.G Bs).2 := by
  obtain e : Spec.MlKem.G Bs = (squeezeFrom 72 (stateAt m p) 0 32, squeezeFrom 72 (stateAt m p) 32 32) := by
    rw [Proof.MlKem.G_eq, padded_A0 hl, ← h]
  rw [e]
  dsimp only
  refine ⟨?_, bytesAt_squeeze72 m p (o := 32) (by decide)⟩
  have := bytesAt_squeeze72 m p (o := 0) (by decide)
  rwa [BitVec.add_zero] at this

end VG.Proof.MlKem.AArch64.Kem16P.GSeed

namespace VG.Proof.MlKem.AArch64.Kem16P
open VG VG.AArch64 VG.Proof.MlKem.AArch64
open VG.Spec.Sha3 (stateAt bytesAt keccakF)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)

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

/-- After `k` words of `G`'s padded block, from `s`, into the third state at `D`. -/
def GInv (s : State) (D : Addr) (v : Nat → BitVec 64) (k : Nat) (t : State) : Prop :=
  Keep [.x9] s t ∧ Frame [stR D] s.mem t.mem ∧ ∀ j < k, t.mem.readW (D + BitVec.ofNat 64 (8 * j)) 64 = v j

theorem gstore_step {k : Nat} {s t : State} {D : Addr} {v : Nat → BitVec 64}
    (hk : k < 25) (hD : s.gpr .x28 = D) (hWin : Covers [stR D] s.wr)
    (hI : GInv s D v k t) (hv : t.gpr .x9 = v k) :
    WP isa (.block [.str .x .x9 .x28 (Impl.MlKem.AArch64.KEM.ST + 8 * k)]) t (GInv s D v (k + 1)) := by
  obtain ⟨kt, ft, wt⟩ := hI
  have hc : (stR D).Contains (D + BitVec.ofNat 64 (8 * k)) 8 :=
    Offset.contains_base D (by omega_using [hk]) (by omega_using [hk])
  obtain est : Impl.MlKem.AArch64.KEM.ST + 8 * k = 8 * k := by
    rw [show Impl.MlKem.AArch64.KEM.ST = 0 from rfl, Nat.zero_add]
  refine wp_strx (a := D + BitVec.ofNat 64 (8 * k)) ⟨by rw [est]; omega_using [], by rw [est]; omega_using [hk]⟩
    (by rw [kt.get .x28 (by decide), hD, est])
    (by rw [kt.wr]; exact hWin _ _ ⟨_, List.mem_singleton_self _, hc⟩) fun u hu => wp_nil ?_
  have hm : u.mem = t.mem.writeW (D + BitVec.ofNat 64 (8 * k)) (t.gpr .x9) := hu.mem
  refine ⟨kt.trans hu.keep |>.mono (by simp), ?_, fun j hj => ?_⟩
  · rw [hm]; exact ft.writeW (List.mem_singleton_self _) _ hc
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Mem.readW_writeW_sep (Offset.sep D (.inl (by omega_using [hj])) (by omega_using [hj, hk])
        (by omega_using [hk])) (by decide)]
      exact wt j hj
    · rw [Mem.readW_writeW_self64, hv]

/-- **The words of `G`'s padded block**, `m` at `pm` and `H(ek)` at `ph`. -/
theorem gWords_ok {s : State} {D pm ph : Addr} (hD : s.gpr .x28 = D)
    (hm : D + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB = pm)
    (hh : D + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB = ph)
    (hWin : Covers [stR D] s.wr)
    (hmin : Covers [⟨pm, 32⟩] (s.rd ++ s.wr)) (hhin : Covers [⟨ph, 32⟩] (s.rd ++ s.wr))
    (dm : (stR D).Disjoint ⟨pm, 32⟩) (dh : (stR D).Disjoint ⟨ph, 32⟩) :
    WP isa (.block ((List.range 25).flatMap Impl.MlKem.AArch64.Kem16P.gWord)) s
      (GInv s D (fun k => (gState s.mem pm ph)[k]!) 25) := by
  refine wp_range_flatMap (M := isa) (GInv s D (fun k => (gState s.mem pm ph)[k]!)) (fun k t hk hI => ?_) 25
    (Nat.le_refl _) s ⟨Keep.refl _ _, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hget := gState_get s.mem pm ph hk
  -- A word loaded from `base + 8 j`, `j < 4`, of a region the third state misses.
  have load : ∀ {base : Addr} {off j : Nat}, j < 4 → off % 8 = 0 → off + 32 ≤ 4096 * 8 →
      D + BitVec.ofNat 64 off = base → Covers [⟨base, 32⟩] (s.rd ++ s.wr) → (stR D).Disjoint ⟨base, 32⟩ →
      ∀ val : BitVec 64, val = s.mem.readW (base + BitVec.ofNat 64 (8 * j)) 64 → val = (gState s.mem pm ph)[k]! →
      WP isa (.block [.ldr .x .x9 .x28 (off + 8 * j), .str .x .x9 .x28 (Impl.MlKem.AArch64.KEM.ST + 8 * k)]) t
        (GInv s D (fun k => (gState s.mem pm ph)[k]!) (k + 1)) := by
    intro base off j hj ho hlim hb hin hdj val hval hvk
    have kt := hI.1
    have ft := hI.2.1
    have hc : (⟨base, 32⟩ : Region).Contains (base + BitVec.ofNat 64 (8 * j)) 8 :=
      Offset.contains_base base (by omega_using [hj]) (by omega_using [hj])
    refine wp_ldrx (a := base + BitVec.ofNat 64 (8 * j)) ⟨by omega_using [ho], by omega_using [hlim, hj]⟩
      (by rw [kt.get .x28 (by decide), hD, ← hb, BitVec.add_assoc, ← BitVec.ofNat_add])
      (by rw [kt.rd, kt.wr]; exact hin _ _ ⟨_, List.mem_singleton_self _, hc⟩) fun u hu e => ?_
    refine gstore_step hk hD hWin ?_ ?_
    · obtain ⟨kt, ft, wt⟩ := hI
      exact ⟨(kt.trans hu.keep).mono (by simp), by rw [hu.mem]; exact ft, fun j hj => by rw [hu.mem]; exact wt j hj⟩
    · rw [e, ← hvk, hval]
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
        refine gstore_step hk hD hWin ?_ ?_
        · obtain ⟨kt, ft, wt⟩ := hI
          exact ⟨((kt.trans hu.keep).trans hw.keep).mono (by simp), by rw [hw.mem, hu.mem]; exact ft,
            fun j hj => by rw [hw.mem, hu.mem]; exact wt j hj⟩
        · rw [ew, eu, hget, ite_eq_right h4, ite_eq_right h8, ite_eq_left e8]; decide
      · rw [ite_eq_right e8]
        refine wp_movz fun u hu eu => ?_
        refine gstore_step hk hD hWin ?_ ?_
        · obtain ⟨kt, ft, wt⟩ := hI
          exact ⟨(kt.trans hu.keep).mono (by simp), by rw [hu.mem]; exact ft, fun j hj => by rw [hu.mem]; exact wt j hj⟩
        · rw [eu, hget, ite_eq_right h4, ite_eq_right h8, ite_eq_right e8]; rfl

/-- A range at an offset of a covered region is covered. -/
theorem cov_off {X : List Region} {p : Addr} {N : Nat} (h : Covers [⟨p, N⟩] X) {o n : Nat} (ho : o + n ≤ N) :
    Covers [⟨p + BitVec.ofNat 64 o, n⟩] X :=
  (Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨_, List.mem_singleton_self _, o, rfl, ho⟩).trans h

/-- **`G`'s padded block into the third state at `st`**, after `H(ek)`, its first
32 bytes, to `HB`. -/
theorem gBlock_ok {s : State} {st : Addr} (h28 : s.gpr .x28 = st)
    (hWin : Covers [stR st] s.wr)
    (hHB : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩] s.wr)
    (hMB : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩] (s.rd ++ s.wr)) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.gBlock) s fun t =>
      Keep [.x9] s t ∧ Frame [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩, stR st] s.mem t.mem ∧
      stateAt t.mem st = GSeed.A0 (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
        bytesAt s.mem st 32) := by
  obtain e0 : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.ST = st := BitVec.add_zero st
  obtain dSH : (stR st).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩ :=
    Offset.base_disjoint st (by decide) (by decide)
  obtain dSM : (stR st).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩ :=
    Offset.base_disjoint st (by decide) (by decide)
  obtain dHM : (Region.mk (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB) 32).Disjoint
      ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩ :=
    Offset.disjoint st (by decide) (by decide) (by decide)
  unfold Impl.MlKem.AArch64.Kem16P.gBlock
  rw [WP.block_append_iff]
  refine WP.mono (KeyGen.copy_ok (S := st) (D := st) (so := Impl.MlKem.AArch64.KEM.ST)
    (dO := Impl.MlKem.AArch64.KEM.HB) (by decide) (by decide) (by decide) (by decide)
    (by rw [e0]; exact (dSH.sub_left (Region.sub_prefix (by decide : 32 ≤ 200)))) h28 h28
    (by rw [e0]; exact Covers.right (Covers.trans (Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, 0, (BitVec.add_zero st).symm, Nat.le_of_lt_succ (by simp [stR])⟩) hWin))
    hHB) fun u ⟨ku, fu, bu⟩ => ?_
  refine WP.mono (gWords_ok (pm := st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB)
    (ph := st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB) (by rw [ku.get .x28 (by decide), h28]) rfl rfl
    (by rw [ku.wr]; exact hWin) (by rw [ku.rd, ku.wr]; exact hMB) (by rw [ku.rd, ku.wr]; exact Covers.right hHB)
    dSM dSH) fun t ⟨kt, ft, wt⟩ => ⟨(ku.trans kt).mono (by simp), (fu.mono (by simp)).trans (ft.mono (by simp)), ?_⟩
  obtain hs : stateAt t.mem st = gState u.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB)
      (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB) := by
    refine Vector.ext fun i hi => ?_
    simp only [stateAt, Vector.getElem_ofFn]
    rw [wt i hi]; exact getElem!_pos _ i hi
  rw [hs, gState_eq, bu, e0, bytesAt_frame fu (fun r hr => by rw [List.mem_singleton.mp hr]; exact dHM.symm) (by decide)]

/-- **`G`'s output** to the key at `x26` and to `RB`. -/
theorem gOut_ok {s : State} {st K : Addr} (h28 : s.gpr .x28 = st) (h26 : s.gpr .x26 = K)
    (hS : Covers [stR st] (s.rd ++ s.wr)) (hK : Covers [⟨K, 32⟩] s.wr)
    (hR : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩] s.wr)
    (dSK : (stR st).Disjoint ⟨K, 32⟩)
    (dKR : (Region.mk K 32).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.gOut) s fun t =>
      Keep [.x9] s t ∧ Frame [⟨K, 32⟩, ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩] s.mem t.mem ∧
      bytesAt t.mem K 32 = bytesAt s.mem st 32 ∧
      bytesAt t.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32 = bytesAt s.mem (st + BitVec.ofNat 64 32) 32 := by
  obtain e0 : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.ST = st := BitVec.add_zero st
  obtain k0 : K + BitVec.ofNat 64 0 = K := BitVec.add_zero K
  obtain e32 : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.KEM.ST + 32) = st + BitVec.ofNat 64 32 := rfl
  obtain sub : ∀ {o : Nat}, o + 32 ≤ 200 → Region.Sub ⟨st + BitVec.ofNat 64 o, 32⟩ (stR st) :=
    fun h => Offset.sub_base st h
  unfold Impl.MlKem.AArch64.Kem16P.gOut
  rw [WP.block_append_iff]
  refine WP.mono (KeyGen.copy_ok (S := st) (D := K) (so := Impl.MlKem.AArch64.KEM.ST) (dO := 0)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [e0, k0]; exact dSK.sub_left (Region.sub_prefix (by decide : 32 ≤ 200))) h28 h26
    (by rw [e0]; exact (Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, 0, (BitVec.add_zero st).symm, Nat.le_of_lt_succ (by simp [stR])⟩).trans hS)
    (by rw [k0]; exact hK)) fun u ⟨ku, fu, bu⟩ => ?_
  rw [k0] at fu; rw [k0, e0] at bu
  refine WP.mono (KeyGen.copy_ok (S := st) (D := st) (so := Impl.MlKem.AArch64.KEM.ST + 32)
    (dO := Impl.MlKem.AArch64.KEM.RB) (by decide) (by decide) (by decide) (by decide)
    (by rw [e32]; exact Offset.disjoint st (by decide) (by decide) (by decide))
    (by rw [ku.get .x28 (by decide), h28]) (by rw [ku.get .x28 (by decide), h28])
    (by rw [e32, ku.rd, ku.wr]; exact (Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, 32, rfl, by simp [stR]⟩).trans hS)
    (by rw [ku.wr]; exact hR)) fun t ⟨kt, ft, bt⟩ => ?_
  rw [e32] at bt
  refine ⟨(ku.trans kt).mono (by simp), (fu.mono (by simp)).trans (ft.mono (by simp)), ?_, ?_⟩
  · rw [bytesAt_frame ft (fun r hr => by rw [List.mem_singleton.mp hr]; exact dKR) (by decide), bu]
  · rw [bt, bytesAt_frame fu (fun r hr => by rw [List.mem_singleton.mp hr]; exact (dSK.sub_left (sub (by decide))))
      (by decide)]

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

/-- What the main squeeze computing `G` writes. -/
def gWrites (p a b st K sp : Addr) : List Region :=
  [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩, stR st, pairR p, callR (p + 1536), frame sp,
    rateR21 a, rateR21 b, ⟨K, 32⟩, ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩]

/-- **The main squeeze computing `G(m ‖ H(ek))` in the third state**, `m` at
`MB` and `H(ek)` the first 32 bytes of the third state: its halves to the key
at `K` and to `RB`. -/
theorem stepG_ok {sha3 : Bool} {s : State} {p a b st K : Addr} {A B : Spec.Sha3.State}
    (h19 : s.gpr .x19 = p) (h20 : s.gpr .x20 = a) (h21 : s.gpr .x21 = b) (h28 : s.gpr .x28 = st)
    (h26 : s.gpr .x26 = K) (pair : PairAt s.mem p A B) (hl : GLay p a b st K s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.stepG sha3) s fun t =>
      Keep stepRegs s t ∧ Frame (gWrites p a b st K s.sp) s.mem t.mem ∧
      PairAt t.mem p (keccakF A) (keccakF B) ∧
      Rate21 t.mem a (keccakF A) ∧ Rate21 t.mem b (keccakF B) ∧
      t.gpr .x20 = a + 168 ∧ t.gpr .x21 = b + 168 ∧
      bytesAt t.mem K 32 = (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
        bytesAt s.mem st 32)).1 ∧
      bytesAt t.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32 =
        (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
          bytesAt s.mem st 32)).2 := by
  unfold Impl.MlKem.AArch64.Kem16P.stepG
  refine WP.seq (WP.mono (gBlock_ok h28 (Hybrid.covers_mono hl.cov (by simp)) hl.hb hl.mb)
    fun u ⟨ku, fu, su⟩ => ?_)
  obtain pu : PairAt u.mem p A B :=
    VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pair fu (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact hl.dPH; exact hl.dPS)
  refine WP.seq (WP.mono (Hybrid.x3call_ok (sha3 := sha3) (q := p + 1536)
    (by rw [ku.get .x19 (by decide), h19]) rfl (by rw [ku.get .x28 (by decide), h28]) pu su hl.dPS hl.dPC hl.dSC
    (by rw [ku.sp]; exact hl.fC) (by rw [ku.wr]; exact hl.cov)) fun v ⟨kv, fv, pv, sv⟩ => ?_)
  rw [ku.sp] at fv
  have kuv := ku.trans kv
  refine WP.seq (WP.mono (Paired.squeezeTailCall_ok (by rw [kuv.get .x19 (by decide), h19])
    (by rw [kuv.get .x20 (by decide), h20]) (by rw [kuv.get .x21 (by decide), h21]) pv
    (fun i hi => by rw [kuv.rd, kuv.wr]; exact hl.hin i hi)
    (fun i hi => by rw [kuv.wr]; exact hl.hwa i hi) (fun i hi => by rw [kuv.wr]; exact hl.hwb i hi)
    hl.dAB hl.dPA hl.dPB hl.dPC hl.dCA hl.dCB (by rw [kuv.wr]; exact Hybrid.covers_mono hl.cov (by simp)))
    fun w ⟨kw, fw, aw, bw, w20, w21⟩ => ?_)
  obtain sw : stateAt w.mem st = keccakF (GSeed.A0 (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
      bytesAt s.mem st 32)) := by
    rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fw (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl; exact hl.dSA; exact hl.dSB; exact hl.dSC), sv]
  have kuw := kuv.trans kw
  refine WP.mono (gOut_ok (by rw [kuw.get .x28 (by decide), h28]) (by rw [kuw.get .x26 (by decide), h26])
    (by rw [kuw.rd, kuw.wr]; exact Covers.right (Hybrid.covers_mono hl.cov (by simp)))
    (by rw [kuw.wr]; exact hl.kout) (by rw [kuw.wr]; exact hl.rout) hl.dSK hl.dKR) fun t ⟨kt, ft, kk, kr⟩ => ?_
  obtain ⟨g1, g2⟩ := GSeed.bytesAt_G (by simp [Proof.Sha3.bytesAt_length]) sw
  refine ⟨(kuw.trans kt).mono (by simp [stepRegs, clobbered]), ?_, ?_, ?_, ?_,
    by rw [kt.get .x20 (by decide), w20], by rw [kt.get .x21 (by decide), w21], by rw [kk, g1], by rw [kr, g2]⟩
  · exact (((fu.mono (by simp [gWrites])).trans (fv.mono (by simp [gWrites]))).trans
      (fw.mono (by simp [gWrites]))).trans (ft.mono (by simp [gWrites]))
  · exact VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame
      (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pv fw (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl; exact hl.dPA; exact hl.dPB; exact hl.dPC)) ft (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl; exact hl.dPK; exact hl.dPR)
  · exact rate21_frame aw ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact hl.dKA.symm; exact hl.dRA.symm)
  · exact rate21_frame bw ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact hl.dKB.symm; exact hl.dRB.symm)

end

end VG.Proof.MlKem.AArch64.Kem16P
