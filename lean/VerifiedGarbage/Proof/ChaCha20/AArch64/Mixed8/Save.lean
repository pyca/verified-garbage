module

public import VerifiedGarbage.Proof.ChaCha20.AArch64.Mixed8.Check
public import VerifiedGarbage.Proof.Framework.AArch64.Spill
import VerifiedGarbage.Proof.ChaCha20.AArch64.Mixed5.Scalar
import VerifiedGarbage.Proof.ChaCha20.AArch64.Neon4.Loop
import VerifiedGarbage.Proof.ChaCha20.AArch64.Rows6.Save
import VerifiedGarbage.Proof.ChaCha20.Keystream
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset


/-! ## ChaCha20.AArch64.Mixed8.Loop -/

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Mixed8
open VG VG.AArch64 VG.Impl.ChaCha20.AArch64.Mixed8
open VG.Proof.ChaCha20 (ctr keystream_getD)
open VG.Proof.ChaCha20.AArch64.Xor (st dp L bp stR dR bR S0 D0 KS)
open VG.Spec.ChaCha20 (stateAt keystream serialize block)

variable {sve : Bool}

theorem ks_shift (S : CState) {len t k : Nat} (hk : k < len) (ht : 512 * t ≤ k) :
    (keystream S len).getD k 0 =
      (serialize (block (ctr (ctr S (8 * t)) ((k - 512 * t) / 64)))).getD
        ((k - 512 * t) % 64) 0 := by
  rw [keystream_getD _ hk,VG.Proof.ChaCha20.AArch64.Neon4.ctr_add,
    show 8 * t + (k - 512 * t) / 64 = k / 64 by omega_arith,
    show (k - 512 * t) % 64 = k % 64 by omega_arith]

 theorem next_ok (s : State) (hlen : 512 ≤ (s.gpr .x2).toNat)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 48) 4)
    (hout : InRegions s.wr (s.gpr .x0 + BitVec.ofNat 64 48) 4) :
    WP isa (.block next) s fun u =>
      u.gpr .x1 = s.gpr .x1 + 512 ∧ u.gpr .x2 = s.gpr .x2 - 512 ∧
      u.gpr .x5 = BitVec.ofNat 64 (if (s.gpr .x2).toNat - 512 < 512 then 1 else 0) ∧
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → r ≠ .x5 → u.gpr r = s.gpr r) ∧
      stateAt u.mem (s.gpr .x0) = ctr (stateAt s.mem (s.gpr .x0)) 8 ∧
      Frame [⟨s.gpr .x0,64⟩] s.mem u.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp := by
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceMul, Nat.reduceMod, and_self, next,VG.Impl.ChaCha20.AArch64.Mixed5.counter,check,
    List.cons_append,List.nil_append,runBlock_cons,runBlock_nil,exec,
    addr,Size.bytes,Size.bits,State.load,hin,State.read,RegUpd.gpr_write,
    RegUpd.wr_write,RegUpd.mem_write,RegUpd.rd_write,RegUpd.sp_write,
    Option.bind_some,Option.map_some,isa,runStep_some,BitVec.setWidth_setWidth_of_le,
    BitVec.setWidth_eq,State.store,hout,Option.some.injEq,exists_eq_left']
  refine ⟨rfl,rfl,?_,?_,?_,?_,trivial⟩
  · have he : s.gpr .x2 - BitVec.ofNat 64 512 = BitVec.ofNat 64 ((s.gpr .x2).toNat - 512) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
      obtain h := (s.gpr .x2).isLt; omega_arith
    rw [he,less8 _ (by have h := (s.gpr .x2).isLt; omega_arith)]
  · intro r h1 h2 h4 h5; simp only [h1,h2,h4,h5,ite_false]
  · have ht := VG.Proof.ChaCha20.AArch64.Xor.stateAt_writeW_ctr s.mem (s.gpr .x0) 8
    simp only [Mem.writeW,Mem.readW,BitVec.setWidth_eq] at ht
    exact ht
  · exact (Frame.refl _ _).write (List.mem_cons_self ..) _
      (Offset.contains_base _ (by decide : 48 + 4 ≤ 64) (by decide))

 theorem zero_batches {s : State} {n : Nat}
    (h : s.gpr .x5 = BitVec.ofNat 64 (if n < 512 then 1 else 0)) :
    isa.eval (.zero .x .x5) s = some (decide (512 ≤ n)) := by
  rw [show isa.eval (.zero .x .x5) s = some (s.gpr .x5 == 0) from
    VG.Proof.ChaCha20.AArch64.Xor.eval_zero s .x5,h]
  by_cases hn : n < 512
  · simp only [ite_eq_left hn]
    obtain hnn : ¬ 512 ≤ n := by omega_arith
    simp [hnn]
  · simp only [ite_eq_right hn]
    obtain hnn : 512 ≤ n := by omega_arith
    simp [hnn]

/-! ## `vg_chacha20_xor`'s chunks

`Mixed8.xor` keeps the source in `x27` and the destination in `x1`
(`enterFrom`), and our caller's registers saved at `x3 + 256` (`savedFrom`)
and `x3 + 128`, relative to the entry state `s₀` (`Xor.TPre`). -/

open VG.Proof.ChaCha20.AArch64.Xor (TPre tp tR T0 Dst Src)

/-- Our caller's `x20`, `x19`, `x26` and `x27`, saved at `buf + 256`. -/
abbrev TSaved (s₀ : State) (m : Mem) : Prop := Spill.Saved (bp s₀) s₀.gpr savedFrom m

/-- Before chunk `t` of `vg_chacha20_xor`. -/
structure TInv (s₀ : State) (t : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = st s₀
  x1 : s.gpr .x1 = tp s₀ + BitVec.ofNat 64 (512 * t)
  x2 : s.gpr .x2 = BitVec.ofNat 64 (L s₀ - 512 * t)
  x3 : s.gpr .x3 = bp s₀
  x20 : s.gpr .x20 = bp s₀
  x27 : s.gpr .x27 = dp s₀ + BitVec.ofNat 64 (512 * t)
  le : 512 * t ≤ L s₀
  cs : ∀ r ∈ preserved, r ≠ .x19 → r ≠ .x20 → r ≠ .x27 → r ≠ .x26 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  cnt : stateAt s.mem (st s₀) = ctr (S0 s₀) (8 * t)
  data : Dst s₀ (512 * t) s.mem
  src : Src s₀ (512 * t) s.mem
  saved : TSaved s₀ s.mem
  savedV : ∀ j : Fin 2, s.mem.read (bp s₀ + BitVec.ofNat 64 (128 + 16 * j)) 16 =
    s₀.v (#[VReg.v8,VReg.v9][j])

/-- The destination's window of chunk `t`, and the source's. -/
abbrev twin (s₀ : State) (t : Nat) : Region := ⟨tp s₀ + BitVec.ofNat 64 (512 * t),512⟩
abbrev swin (s₀ : State) (t : Nat) : Region := ⟨dp s₀ + BitVec.ofNat 64 (512 * t),512⟩

theorem twin_sub {s₀ : State} {t : Nat} (h : 512 * t + 512 ≤ L s₀) :
    Region.Sub (twin s₀ t) (tR s₀) := Offset.sub_base _ h
theorem swin_sub {s₀ : State} {t : Nat} (h : 512 * t + 512 ≤ L s₀) :
    Region.Sub (swin s₀ t) (dR s₀) := Offset.sub_base _ h

/-- The chunk's precondition, and its source's. -/
theorem tcp_of_inv {s₀ s : State} (hp : TPre s₀) {t : Nat} (h : TInv s₀ t s)
    (hge : 512 * t + 512 ≤ L s₀) : CP s ∧ SrcOK .x27 s := by
  obtain hL := VG.Proof.ChaCha20.AArch64.Xor.L_lt s₀
  obtain hw : s.wr = [stR s₀,tR s₀,bR s₀] := h.wr.trans hp.wr
  obtain hr : s.rd = [dR s₀] := h.rd.trans hp.rd
  refine ⟨⟨h.x20.trans h.x3.symm,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨.inr rfl,?_,?_,?_,?_⟩⟩
  · intro k; rw [hr,hw,h.x0]
    exact ⟨stR s₀,by simp,Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  · intro k; rw [hr,hw,h.x0]
    exact ⟨stR s₀,by simp,Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  · rw [hw,h.x0]
    exact ⟨stR s₀,by simp,Offset.contains_base _ (by decide) (by decide)⟩
  · intro d n hn; rw [hw,h.x3]
    exact ⟨bR s₀,by simp,Offset.contains_base _ hn (by omega_arith)⟩
  · intro d n hn; rw [hw,h.x1,BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨tR s₀,by simp,Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  · change (⟨s.gpr .x0,64⟩ : Region).Disjoint ⟨s.gpr .x3,320⟩
    rw [h.x0,h.x3]; exact hp.st_b
  · change (⟨s.gpr .x0,64⟩ : Region).Disjoint ⟨s.gpr .x1,512⟩
    rw [h.x0,h.x1]; exact hp.st_t.sub_right (twin_sub hge)
  · change (⟨s.gpr .x1,512⟩ : Region).Disjoint ⟨s.gpr .x3,320⟩
    rw [h.x1,h.x3]; exact hp.t_b.sub_left (twin_sub hge)
  · intro d n hn; rw [hr,hw,h.x27,BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨dR s₀,by simp,Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  · change (⟨s.gpr .x0,64⟩ : Region).Disjoint ⟨s.gpr .x27,512⟩
    rw [h.x0,h.x27]; exact hp.st_d.sub_right (swin_sub hge)
  · change (⟨s.gpr .x27,512⟩ : Region).Disjoint ⟨s.gpr .x3,320⟩
    rw [h.x27,h.x3]; exact hp.d_b.sub_left (swin_sub hge)
  · change s.gpr .x27 = s.gpr .x1 ∨ (⟨s.gpr .x27,512⟩ : Region).Disjoint ⟨s.gpr .x1,512⟩
    rw [h.x27,h.x1]
    rcases hp.alias with he | hd
    · exact .inl (by rw [he])
    · exact .inr ((hd.sub_left (swin_sub hge)).sub_right (twin_sub hge))

/-- The destination after a chunk. -/
theorem tchunkData {s₀ s u : State} (hp : TPre s₀) {t : Nat} (h : TInv s₀ t s)
    (hge : 512 * t + 512 ≤ L s₀) (hu : ChunkedFrom .x27 s u) : Dst s₀ (512 * (t + 1)) u.mem := by
  intro k hk
  obtain hL := VG.Proof.ChaCha20.AArch64.Xor.L_lt s₀
  by_cases hin : 512 * t ≤ k ∧ k < 512 * t + 512
  · have he : s.gpr .x1 + BitVec.ofNat 64 (k - 512 * t) = tp s₀ + BitVec.ofNat 64 k := by
      rw [h.x1,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_cancel' hin.1]
    obtain hs : s.gpr .x27 + BitVec.ofNat 64 (k - 512 * t) = dp s₀ + BitVec.ofNat 64 k := by
      rw [h.x27,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_cancel' hin.1]
    obtain hh := hu.data (k - 512 * t) (by omega_arith)
    rw [he,hs,h.src k hk hin.1,source,h.x0,h.cnt, ← ks_shift (S0 s₀) hk hin.1] at hh
    rw [ite_eq_left (by omega_arith)]; exact hh
  · have hct : (tR s₀).Contains (tp s₀ + BitVec.ofNat 64 k) 1 :=
      Offset.contains_base _ (by omega_arith) (by omega_arith)
    obtain hx : ¬ (twin s₀ t).Contains (tp s₀ + BitVec.ofNat 64 k) 1 := by
      simp only [Region.Contains,Nat.add_one_le_iff]
      rw [Offset.lt_iff _ _ (by omega_arith),Mem.sub_ofNat_toNat _ (by omega_arith : k < 2 ^ 64)]
      exact hin
    obtain hh := hu.frame (tp s₀ + BitVec.ofNat 64 k) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · change ¬ (⟨s.gpr .x0,64⟩ : Region).Contains _ 1
        rw [h.x0]; exact fun hc => hp.st_t _ hc hct
      · exact fun hc => hp.t_b _ hct
          (Region.sub_prefix (by decide : 128 ≤ 320) _ (by simpa only [scalarBuf,h.x3] using hc))
      · change ¬ (⟨s.gpr .x1,512⟩ : Region).Contains _ 1
        rw [h.x1]; exact hx)
    rw [hh,h.data k hk]
    by_cases hold : k < 512 * t
    · rw [ite_eq_left hold,ite_eq_left (by omega_arith)]
    · rw [ite_eq_right hold,ite_eq_right (by omega_arith)]

/-- Our caller's registers, saved at `buf[128, 160)` and `buf[256, 288)`, are
apart from what a chunk writes. -/
theorem tsaved_chunk {s₀ s : State} (hp : TPre s₀) {t : Nat} (h : TInv s₀ t s)
    (hge : 512 * t + 512 ≤ L s₀) {d n : Nat} (hd : 128 ≤ d) (hn : d + n ≤ 320) :
    ∀ r ∈ [sr s,scalarBuf s,dr s], (⟨bp s₀ + BitVec.ofNat 64 d,n⟩ : Region).Disjoint r := by
  obtain hsub : Region.Sub ⟨bp s₀ + BitVec.ofNat 64 d,n⟩ (bR s₀) := Offset.sub_base _ hn
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · change (⟨bp s₀ + BitVec.ofNat 64 d,n⟩ : Region).Disjoint ⟨s.gpr .x0,64⟩
    rw [h.x0]; exact hp.st_b.symm.sub_left hsub
  · change (⟨bp s₀ + BitVec.ofNat 64 d,n⟩ : Region).Disjoint ⟨s.gpr .x3,128⟩
    rw [h.x3]; exact Offset.disjoint_base _ hd (by omega_arith)
  · change (⟨bp s₀ + BitVec.ofNat 64 d,n⟩ : Region).Disjoint ⟨s.gpr .x1,512⟩
    rw [h.x1]; exact (hp.t_b.symm.sub_left hsub).sub_right (twin_sub hge)

/-- After a chunk from the source at `x27` (any code that leaves what
`chunkFrom` does: ChaCha20-Poly1305's stitched chunks too), the counter and
the pointers advanced. -/
theorem tnext_ok {s₀ : State} (hp : TPre s₀) {t : Nat}
    (hge : 512 * t + 512 ≤ L s₀) {s u : State} (h : TInv s₀ t s) (hu : ChunkedFrom .x27 s u) :
    WP isa (.block (next ++ ([.addImm .x .x27 .x27 512] : List Instr))) u fun v => TInv s₀ (t + 1) v ∧
      v.gpr .x5 = BitVec.ofNat 64 (if L s₀ - 512 * (t + 1) < 512 then 1 else 0) ∧
      Frame [stR s₀] u.mem v.mem := by
  obtain hL := VG.Proof.ChaCha20.AArch64.Xor.L_lt s₀
  obtain hx0 : u.gpr .x0 = st s₀ := hu.x0.trans h.x0
  obtain hx1 : u.gpr .x1 = tp s₀ + BitVec.ofNat 64 (512 * t) := hu.x1.trans h.x1
  obtain hx2 : u.gpr .x2 = BitVec.ofNat 64 (L s₀ - 512 * t) := hu.x2.trans h.x2
  obtain hx3 : u.gpr .x3 = bp s₀ := hu.x3.trans h.x3
  obtain hx27 : u.gpr .x27 = dp s₀ + BitVec.ofNat 64 (512 * t) :=
    (hu.cs _ (by simp [preserved]) (by decide) (by decide)).trans h.x27
  obtain hx20 : u.gpr .x20 = bp s₀ :=
    (hu.cs _ (by simp [preserved]) (by decide) (by decide)).trans h.x20
  obtain hcnt : stateAt u.mem (st s₀) = ctr (S0 s₀) (8 * t) := by
    have hc := hu.cnt
    change stateAt u.mem (u.gpr .x0) = stateAt s.mem (s.gpr .x0) at hc
    rw [hx0,h.x0,h.cnt] at hc
    exact hc
  obtain hdata := tchunkData hp h hge hu
  obtain hsrc' : Src s₀ (512 * (t + 1)) u.mem :=
    VG.Proof.ChaCha20.AArch64.Xor.src_step' hp (by omega_arith) h.src hu.frame (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · left; change (dR s₀).Disjoint ⟨s.gpr .x0,64⟩; rw [h.x0]; exact hp.st_d.symm
      · left; change (dR s₀).Disjoint ⟨s.gpr .x3,128⟩; rw [h.x3]
        exact hp.d_b.sub_right (Region.sub_prefix (by decide : 128 ≤ 320))
      · right; change Region.Sub ⟨s.gpr .x1,512⟩ (tR s₀); rw [h.x1]; exact twin_sub hge) hdata
  obtain hw : u.wr = [stR s₀,tR s₀,bR s₀] := hu.wr.trans (h.wr.trans hp.wr)
  obtain hi : InRegions (u.rd ++ u.wr) (u.gpr .x0 + BitVec.ofNat 64 48) 4 := by
    rw [hu.rd,h.rd,hp.rd,hw,hx0]
    exact ⟨stR s₀,by simp,Offset.contains_base _ (by decide) (by decide)⟩
  obtain ho : InRegions u.wr (u.gpr .x0 + BitVec.ofNat 64 48) 4 := by
    rw [hw,hx0]
    exact ⟨stR s₀,by simp,Offset.contains_base _ (by decide) (by decide)⟩
  obtain hlen : (u.gpr .x2).toNat = L s₀ - 512 * t := by
    rw [hx2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega_arith)]
  obtain hsaved : TSaved s₀ u.mem :=
    Spill.Saved.frame_in h.saved (lo := 256) (n := 32) (by decide) hu.frame
      (tsaved_chunk hp h hge (by decide) (by decide))
  obtain hsavedV : ∀ j : Fin 2, u.mem.read (bp s₀ + BitVec.ofNat 64 (128 + 16 * j)) 16 =
      s₀.v (#[VReg.v8,VReg.v9][j]) := by
    intro j
    rw [hu.frame.read (r := ⟨bp s₀ + BitVec.ofNat 64 128,32⟩)
      (Offset.contains (bp s₀) (by omega_using []) (by have := j.isLt; omega_using []) (by decide))
      (tsaved_chunk hp h hge (by decide) (by decide)) (by decide),h.savedV j]
  apply WP.block_append
  refine (next_ok u (by rw [hlen]; omega_arith) hi ho).mono fun v
    ⟨hv1,hv2,hv5,hkeep,hctr,hframe,hrd,hwr,hsp⟩ => ?_
  obtain hns : ∀ r ∈ [⟨u.gpr .x0,64⟩], (⟨bp s₀ + BitVec.ofNat 64 128,32⟩ : Region).Disjoint r ∧
      (⟨bp s₀ + BitVec.ofNat 64 256,32⟩ : Region).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    rw [hx0]
    exact ⟨hp.st_b.symm.sub_left (Offset.sub_base _ (by decide)),
      hp.st_b.symm.sub_left (Offset.sub_base _ (by decide))⟩
  refine VG.Proof.ChaCha20.AArch64.Xor.WP.cons
    (s' := v.write .x .x27 (v.gpr .x27 + BitVec.ofNat 64 512)) (by simp [exec, State.read])
    (WP.block_nil ?_)
  obtain g : ∀ r, r ≠ .x27 → (v.write .x .x27 (v.gpr .x27 + BitVec.ofNat 64 512)).gpr r = v.gpr r :=
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr
  obtain hadv : ∀ p : Addr, p + BitVec.ofNat 64 (512 * t) + 512 = p + BitVec.ofNat 64 (512 * (t + 1)) := by
    intro p
    rw [BitVec.add_assoc]
    change _ + (BitVec.ofNat 64 (512 * t) + BitVec.ofNat 64 512) = _
    rw [← BitVec.ofNat_add,show 512 * t + 512 = 512 * (t + 1) by omega_arith]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,by omega_arith,?_,hrd.trans (hu.rd.trans h.rd),
    hwr.trans (hu.wr.trans h.wr),hsp.trans (hu.sp.trans h.sp),?_,?_,?_,?_,?_⟩,?_,
    by simpa only [stR, hx0, RegUpd.mem_write] using hframe⟩
  · rw [g _ (by decide),hkeep _ (by decide) (by decide) (by decide) (by decide),hx0]
  · rw [g _ (by decide),hv1,hx1,hadv]
  · rw [g _ (by decide),hv2,hx2]
    change BitVec.ofNat 64 (L s₀ - 512 * t) - BitVec.ofNat 64 512 = _
    rw [Offset.ofNat_sub_ofNat (by omega_arith),show L s₀ - 512 * t - 512 = L s₀ - 512 * (t + 1) by omega_arith]
  · rw [g _ (by decide),hkeep _ (by decide) (by decide) (by decide) (by decide),hx3]
  · rw [g _ (by decide),hkeep _ (by decide) (by decide) (by decide) (by decide),hx20]
  · rw [RegUpd.gpr_write_self,BitVec.setWidth_eq,hkeep _ (by decide) (by decide) (by decide) (by decide),
      hx27]
    exact hadv _
  · intro r hr h19 h20 h21 h26
    obtain n1 : r ≠ .x1 := by intro he; subst r; simp [preserved] at hr
    obtain n2 : r ≠ .x2 := by intro he; subst r; simp [preserved] at hr
    obtain n4 : r ≠ .x4 := by intro he; subst r; simp [preserved] at hr
    obtain n5 : r ≠ .x5 := by intro he; subst r; simp [preserved] at hr
    rw [g r h21,hkeep r n1 n2 n4 n5,hu.cs r hr h19 h26,h.cs r hr h19 h20 h21 h26]
  · show stateAt v.mem (st s₀) = _
    rw [hx0,hcnt,VG.Proof.ChaCha20.AArch64.Neon4.ctr_add,
      show 8 * t + 8 = 8 * (t + 1) by omega_arith] at hctr
    exact hctr
  · show Dst s₀ (512 * (t + 1)) v.mem
    refine hdata.frame hframe ?_
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    rw [hx0]; exact hp.st_t.symm
  · show Src s₀ (512 * (t + 1)) v.mem
    refine hsrc'.frame hframe ?_
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    rw [hx0]; exact hp.st_d.symm
  · show TSaved s₀ v.mem
    exact Spill.Saved.frame_in hsaved (lo := 256) (n := 32) (by decide) hframe (fun r hr => (hns r hr).2)
  · intro j
    show v.mem.read _ 16 = _
    rw [hframe.read (r := ⟨bp s₀ + BitVec.ofNat 64 128,32⟩)
      (Offset.contains (bp s₀) (by omega_using []) (by have := j.isLt; omega_using []) (by decide))
      (fun r hr => (hns r hr).1) (by decide),hsavedV j]
  · rw [g _ (by decide),hv5,hlen,show L s₀ - 512 * t - 512 = L s₀ - 512 * (t + 1) by omega_arith]

/-- The invariant, for a state that differs in the registers that a call
replaces, relative to an entry state with its link. -/
theorem TInv.link {s₀ s s' : State} {t : Nat} (h : TInv s₀ t s)
    (hg : ∀ r, r ∉ linkRegs → s'.gpr r = s.gpr r) (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hsp : s'.sp = s.sp) : TInv (link s₀ (s'.gpr .x30)) t s' := by
  refine ⟨(hg _ (by decide)).trans h.x0, (hg _ (by decide)).trans h.x1, (hg _ (by decide)).trans h.x2,
    (hg _ (by decide)).trans h.x3, (hg _ (by decide)).trans h.x20, (hg _ (by decide)).trans h.x27, h.le, ?_,
    hrd.trans h.rd, hwr.trans h.wr, hsp.trans h.sp, by rw [hm]; exact h.cnt, by rw [hm]; exact h.data,
    by rw [hm]; exact h.src, fun p hp => ?_, by rw [hm]; exact h.savedV⟩
  · intro r hr h19 h20 h27 h26
    by_cases h30 : r = .x30
    · rw [h30, link_x30]
    · rw [link_gpr _ _ h30, hg r ((show ∀ r ∈ preserved, r ≠ .x30 → r ∉ linkRegs by decide) r hr h30)]
      exact h.cs r hr h19 h20 h27 h26
  · rw [hm, link_gpr _ _ ((show ∀ p ∈ savedFrom, p.1 ≠ .x30 by decide) p hp)]
    exact h.saved p hp

theorem TPre.link {s₀ : State} (hp : TPre s₀) (x : BitVec 64) : TPre (link s₀ x) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := hp
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩

/-- A chunk, relative to the entry state with the link it leaves (its calls replace ours). -/
theorem tbody_ok {s₀ : State} (hp : TPre s₀) {t : Nat}
    (hge : 512 * t + 512 ≤ L s₀) {s : State} (h : TInv s₀ t s) :
    WP isa (bodyFrom sve) s fun u => TInv (link s₀ (u.gpr .x30)) (t + 1) u ∧
      u.gpr .x5 = BitVec.ofNat 64 (if L s₀ - 512 * (t + 1) < 512 then 1 else 0) ∧
      Frame [stR s₀, sr s, scalarBuf s, dr s] s.mem u.mem := by
  obtain ⟨hcp,hsrc⟩ := tcp_of_inv hp h hge
  refine WP.seq ((chunk_ok s hcp hsrc).mono fun g hu => ?_)
  obtain h' : TInv (link s₀ (g.gpr .x30)) t (link s (g.gpr .x30)) := by
    obtain hl := h.link (s' := link s (g.gpr .x30))
      (fun r hr => link_gpr _ _ (by rintro rfl; exact hr (by decide))) rfl rfl rfl rfl
    rwa [link_x30] at hl
  refine (tnext_ok (TPre.link hp _) hge h' hu).mono fun v ⟨hi, h5, hf⟩ => ⟨?_, h5, ?_⟩
  · have e : v.gpr .x30 = g.gpr .x30 := by
      rw [hi.cs .x30 (by decide) (by decide) (by decide) (by decide) (by decide), link_x30]
    rw [e]; exact hi
  · obtain f₁ : Frame [sr s, scalarBuf s, dr s] s.mem g.mem := hu.frame
    have f₂ : Frame [stR s₀] g.mem v.mem := hf
    exact (f₁.mono (by simp)).trans (f₂.mono (by simp))

/-- Our return address, saved. -/
abbrev Ret (s₀ : State) (m : Mem) : Prop := Spill.Saved (bp s₀) s₀.gpr savedLink m

theorem tbulk_ok {s₀ : State} (hp : TPre s₀) {s : State} (h : TInv s₀ 0 s) (hret : Ret s₀ s.mem)
    (hge : 512 ≤ L s₀) : WP isa (.loop (bodyFrom sve) (.zero .x .x5)) s fun u =>
      ∃ t, L s₀ - 512 * t < 512 ∧ TInv (link s₀ (u.gpr .x30)) t u ∧ Ret s₀ u.mem := by
  let Inv : Nat → State → Prop := fun n s =>
    ∃ t, n = L s₀ - 512 * t ∧ 512 ≤ n ∧ TInv (link s₀ (s.gpr .x30)) t s ∧ Ret s₀ s.mem
  refine WP.loop (M := isa) Inv ?_ (L s₀) s ⟨0,by omega_arith,hge,h.link (fun _ _ => rfl) rfl rfl rfl rfl,hret⟩
  intro n s ⟨t,hn,hge,hi,hr⟩
  have hge' : 512 * t + 512 ≤ L s₀ := by omega_arith
  refine (tbody_ok (TPre.link hp _) hge' hi).mono fun u ⟨hu',h5,hf⟩ => ?_
  rw [link_link] at hu'
  obtain h5 : u.gpr .x5 = BitVec.ofNat 64 (if L s₀ - 512 * (t + 1) < 512 then 1 else 0) := h5
  obtain hr' : Ret s₀ u.mem := by
    refine Spill.Saved.frame_in hr (lo := 288) (n := 8) (by decide) hf fun r hm => ?_
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp.st_b.symm.sub_left (Offset.sub_base _ (by decide))
    · exact tsaved_chunk (TPre.link hp _) hi hge' (by decide) (by decide) r hm
  obtain hc := zero_batches h5
  by_cases he : L s₀ - 512 * (t + 1) < 512
  · left
    refine ⟨?_,t + 1,he,hu',hr'⟩
    obtain hne : ¬ 512 ≤ L s₀ - 512 * (t + 1) := by omega_arith
    simpa only [decide_eq_false hne] using hc
  · right
    refine ⟨?_,L s₀ - 512 * (t + 1),by omega_arith,t + 1,rfl,by omega_arith,hu',hr'⟩
    obtain hne : 512 ≤ L s₀ - 512 * (t + 1) := by omega_arith
    simpa only [decide_eq_true hne] using hc

end VG.Proof.ChaCha20.AArch64.Mixed8

end

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Mixed8
open VG VG.AArch64 VG.Impl.ChaCha20.AArch64.Mixed8
open VG.Proof.ChaCha20.AArch64.Xor (st dp L bp stR dR bR)

abbrev saveV : List Instr := [.strq .v8 .x3 128,.strq .v9 .x3 144]
abbrev restoreV : List Instr := [.ldrq .v8 .x3 128,.ldrq .v9 .x3 144]
abbrev savedVR (s : State) : Region := ⟨s.gpr .x3 + BitVec.ofNat 64 128,32⟩

theorem saveV_ok (s : State)
    (ho0 : InRegions s.wr (s.gpr .x3 + BitVec.ofNat 64 128) 16)
    (ho1 : InRegions s.wr (s.gpr .x3 + BitVec.ofNat 64 144) 16) :
    WP isa (.block saveV) s fun u =>
      u.gpr = s.gpr ∧ u.v = s.v ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp ∧
      Frame [savedVR s] s.mem u.mem ∧
      u.mem.read (s.gpr .x3 + BitVec.ofNat 64 128) 16 = s.v .v8 ∧
      u.mem.read (s.gpr .x3 + BitVec.ofNat 64 144) 16 = s.v .v9 := by
  apply WP.of_runBlock
  simp only [↓reduceIte, Nat.reduceLT, Nat.reduceMul, Nat.reduceMod, and_self, saveV,runBlock_cons,runBlock_nil,exec,addr,
    State.store,ho0,ho1,Option.bind_some,Option.some.injEq,exists_eq_left',isa,runStep_some]
  refine ⟨trivial,trivial,trivial,trivial,trivial,?_,?_,?_⟩
  · have h0 : (savedVR s).Contains (s.gpr .x3 + BitVec.ofNat 64 128) 16 := by
      simp only [Region.Contains,BitVec.sub_self]; decide
    have h1 : (savedVR s).Contains (s.gpr .x3 + BitVec.ofNat 64 144) 16 := by
      exact Offset.contains (s.gpr .x3) (by decide : 128 ≤ 144)
        (by decide : 144 + 16 ≤ 128 + 32) (by decide)
    exact ((Frame.refl _ _).write (List.mem_cons_self ..) _ h0).write
      (List.mem_cons_self ..) _ h1
  · rw [Mem.read_write_sep (Offset.sep (s.gpr .x3) (d := 128) (n := 16) (e := 144) (k := 16)
      (by decide) (by decide) (by decide)) (by decide),VG.Proof.ChaCha20.AArch64.Rows6.read_write_self]
  · exact VG.Proof.ChaCha20.AArch64.Rows6.read_write_self _ _ _

theorem restoreV_ok {s : State} (v8 v9 : BitVec 128)
    (hi0 : InRegions (s.rd ++ s.wr) (s.gpr .x3 + BitVec.ofNat 64 128) 16)
    (hi1 : InRegions (s.rd ++ s.wr) (s.gpr .x3 + BitVec.ofNat 64 144) 16)
    (hm0 : s.mem.read (s.gpr .x3 + BitVec.ofNat 64 128) 16 = v8)
    (hm1 : s.mem.read (s.gpr .x3 + BitVec.ofNat 64 144) 16 = v9) :
    WP isa (.block restoreV) s fun u =>
      u.v .v8 = v8 ∧ u.v .v9 = v9 ∧ u.gpr = s.gpr ∧ u.mem = s.mem ∧
      u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [restoreV,runBlock_cons,runBlock_nil,exec,addr,
    ite_true,State.load,hi0,hi1,State.setV,hm0,hm1,Option.bind_some,Option.map_some,
    Option.some.injEq,exists_eq_left',isa,runStep_some]
  trivial

/-! ## `vg_chacha20_xor`'s entry to and exit from the chunks -/

open VG.Proof.ChaCha20.AArch64.Xor (TPre tp tR T0 Dst Src wp_movS S0)
open VG.Proof.ChaCha20 (ctr)
open VG.Spec.ChaCha20 (stateAt)

/-- `enterFrom`, from a state with the entry state's registers but `x5`. -/
theorem tenter_ok {s₀ a : State} (hp : TPre s₀) (hg : ∀ r, r ≠ .x5 → a.gpr r = s₀.gpr r)
    (hm : a.mem = s₀.mem) (hrd : a.rd = s₀.rd) (hwr : a.wr = s₀.wr) (hsp : a.sp = s₀.sp)
    (hv : a.v = s₀.v) : WP isa (.block enterFrom) a (TInv s₀ 0) := by
  have hL := VG.Proof.ChaCha20.AArch64.Xor.L_lt s₀
  have hb : a.gpr .x3 = bp s₀ := hg _ (by decide)
  have hw : a.wr = [stR s₀,tR s₀,bR s₀] := hwr.trans hp.wr
  have ho (d : Nat) (n : Nat) (hd : d + n ≤ 320) : InRegions a.wr (a.gpr .x3 + BitVec.ofNat 64 d) n := by
    rw [hw,hb]; exact ⟨bR s₀,by simp,Offset.contains_base _ hd (by omega_using [hd])⟩
  rw [show enterFrom = Spill.saveCode .x3 savedFrom ++
    ([.addImm .x .x20 .x3 0] ++ (saveV ++ [.addImm .x .x27 .x1 0, .addImm .x .x1 .x4 0])) from rfl]
  refine Spill.save_ok (by decide) (fun p hp' => ho p.2 8 (by revert p; decide)) ?_
  refine WP.block_append_iff.mpr (wp_movS fun b ub hbsp hbv => WP.block_nil ?_)
  have hb3 : b.gpr .x3 = bp s₀ := by rw [ub.other _ (by decide)]; exact hb
  have hbw : b.wr = a.wr := ub.wr
  refine WP.block_append_iff.mpr ((saveV_ok b (by rw [hbw,hb3,← hb]; exact ho 128 16 (by decide))
    (by rw [hbw,hb3,← hb]; exact ho 144 16 (by decide))).mono fun c ⟨hcg,hcv,hcr,hcw,hcsp,hcf,hm0,hm1⟩ => ?_)
  refine wp_movS fun d ud hdsp _ => wp_movS fun e ue hesp _ => WP.block_nil ?_
  have ga : ∀ r, r ≠ .x20 → r ≠ .x27 → r ≠ .x1 → e.gpr r = a.gpr r := fun r h20 h21 h1 => by
    rw [ue.other r h1,ud.other r h21,hcg,ub.other r h20]
  have hbm : b.mem = Spill.saveMem a.mem (a.gpr .x3) a.gpr savedFrom := ub.mem
  have hem : e.mem = c.mem := by rw [ue.mem,ud.mem]
  have hsub : Region.Sub (savedVR b) (bR s₀) := by
    rw [savedVR,hb3]; exact Offset.sub_base _ (by decide)
  have f₁ : Frame [bR s₀] s₀.mem b.mem := by
    rw [hbm,hm,hb]; exact Spill.saveMem_frame_base (by decide) (by decide) _ _ _
  have f₂ : Frame [bR s₀] b.mem c.mem := hcf.sub (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact ⟨bR s₀,by simp,hsub⟩)
  have hfb : Frame [bR s₀] s₀.mem e.mem := by rw [hem]; exact f₁.trans f₂
  have hnb : ∀ r ∈ [bR s₀], (tR s₀).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hp.t_b
  have hnd : ∀ r ∈ [bR s₀], (dR s₀).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hp.d_b
  refine ⟨?_,?_,?_,?_,?_,?_,by omega_using [],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ga _ (by decide) (by decide) (by decide),hg _ (by decide)]
  · rw [ue.gpr,ud.other _ (by decide),hcg,ub.other _ (by decide),hg _ (by decide)]; simp
  · rw [ga _ (by decide) (by decide) (by decide),hg _ (by decide)]
    simp only [Nat.mul_zero,Nat.sub_zero]
    simpa only [BitVec.setWidth_eq] using (BitVec.ofNat_toNat 64 (s₀.gpr .x2)).symm
  · rw [ga _ (by decide) (by decide) (by decide),hb]
  · rw [ue.other _ (by decide),ud.other _ (by decide),hcg,ub.gpr,hb]
  · rw [ue.other _ (by decide),ud.gpr,hcg,ub.other _ (by decide),hg _ (by decide)]; simp
  · intro r hr _ h20 h21 _
    have n1 : r ≠ .x1 := by intro he; subst r; simp [preserved] at hr
    have n5 : r ≠ .x5 := by intro he; subst r; simp [preserved] at hr
    rw [ga r h20 h21 n1,hg r n5]
  · rw [ue.rd,ud.rd,hcr,ub.rd,hrd]
  · rw [ue.wr,ud.wr,hcw,ub.wr,hwr]
  · rw [hesp,hdsp,hcsp,hbsp,hsp]
  · rw [VG.Proof.ChaCha20.AArch64.Xor.stateAt_frame hfb (by simpa using hp.st_b),
      VG.Proof.ChaCha20.ctr_zero]
  · intro k hk
    simp only [Nat.mul_zero,Nat.not_lt_zero,ite_false]
    exact hfb.bytes (R := tR s₀) hnb (Nat.le_of_lt hL) hk
  · intro k hk _
    exact hfb.bytes (R := dR s₀) hnd (Nat.le_of_lt hL) hk
  · have hsv : TSaved s₀ b.mem := by
      intro p hp'
      rw [hbm,← hb,Spill.saveMem_saved (by decide) a.mem (a.gpr .x3) a.gpr p hp',
        hg _ (by revert p; decide)]
    rw [hem]
    exact Spill.Saved.frame_in hsv (lo := 256) (n := 32) (by decide) hcf (by
      intro r hr; simp only [List.mem_singleton] at hr; subst r
      rw [savedVR,hb3]
      exact Offset.disjoint _ (by decide) (by decide) (by decide))
  · intro j
    have hj : j = 0 ∨ j = 1 := by simp only [Fin.ext_iff]; omega_using []
    rw [hem]
    rcases hj with rfl | rfl
    · change c.mem.read (bp s₀ + BitVec.ofNat 64 128) 16 = s₀.v .v8
      rw [← hb3,hm0,hbv,hv]
    · change c.mem.read (bp s₀ + BitVec.ofNat 64 144) 16 = s₀.v .v9
      rw [← hb3,hm1,hbv,hv]

/-- After the chunks of `vg_chacha20_xor` (or none): the source (`x1`) and
the destination (`x4`) advanced past `t` chunks, our caller's registers
restored. -/
structure TRest (s₀ : State) (t : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = st s₀
  x1 : s.gpr .x1 = dp s₀ + BitVec.ofNat 64 (512 * t)
  x2 : s.gpr .x2 = BitVec.ofNat 64 (L s₀ - 512 * t)
  x3 : s.gpr .x3 = bp s₀
  x4 : s.gpr .x4 = tp s₀ + BitVec.ofNat 64 (512 * t)
  le : 512 * t ≤ L s₀
  cs : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  cnt : stateAt s.mem (st s₀) = ctr (S0 s₀) (8 * t)
  data : Dst s₀ (512 * t) s.mem
  src : Src s₀ (512 * t) s.mem
  v8 : s.v .v8 = s₀.v .v8
  v9 : s.v .v9 = s₀.v .v9

/-- `leaveFrom`. -/
theorem tleave_ok {s₀ s : State} (hp : TPre s₀) {t : Nat} (h : TInv s₀ t s) :
    WP isa (.block leaveFrom) s (TRest s₀ t) := by
  have hw : s.wr = [stR s₀,tR s₀,bR s₀] := h.wr.trans hp.wr
  have hi (d n : Nat) (hd : d + n ≤ 320) : InRegions (s.rd ++ s.wr) (bp s₀ + BitVec.ofNat 64 d) n := by
    rw [hw]; exact ⟨bR s₀,by simp,Offset.contains_base _ hd (by omega_using [hd])⟩
  rw [show leaveFrom = [VG.Impl.ChaCha20.AArch64.Xor.mov .x4 .x1, VG.Impl.ChaCha20.AArch64.Xor.mov .x1 .x27] ++
    (restoreV ++ Spill.restoreCode .x3 savedFrom) from rfl]
  refine WP.block_append_iff.mpr (wp_movS fun a ua hasp hav => wp_movS fun b ub hbsp hbv =>
    WP.block_nil ?_)
  have hb3 : b.gpr .x3 = bp s₀ := by rw [ub.other _ (by decide),ua.other _ (by decide)]; exact h.x3
  have hbm : b.mem = s.mem := by rw [ub.mem,ua.mem]
  have hbrw : b.rd ++ b.wr = s.rd ++ s.wr := by rw [ub.rd,ub.wr,ua.rd,ua.wr]
  refine WP.block_append_iff.mpr ((restoreV_ok (s₀.v .v8) (s₀.v .v9)
    (by rw [hbrw,hb3]; exact hi 128 16 (by decide)) (by rw [hbrw,hb3]; exact hi 144 16 (by decide))
    (by rw [hbm,hb3]; exact h.savedV 0) (by rw [hbm,hb3]; exact h.savedV 1)).mono
    fun c ⟨hv8,hv9,hcg,hcm,hcr,hcw,hcsp⟩ => ?_)
  have hc3 : c.gpr .x3 = bp s₀ := by rw [hcg]; exact hb3
  refine (Spill.restore_wp hc3 (by decide) (by decide) (fun p hp' => by
      rw [hcr,hcw,hbrw]; exact hi p.2 8 (by revert p; decide))
    (by rw [hcm,hbm]; exact h.saved)).mono fun d hd => ?_
  have gb : ∀ r, r ∉ savedFrom.map Prod.fst → d.gpr r = b.gpr r := fun r hr => by
    rw [hd.other r hr,hcg]
  have hdm : d.mem = s.mem := by rw [hd.mem,hcm,hbm]
  refine ⟨?_,?_,?_,?_,?_,h.le,?_,?_,?_,?_,by rw [hdm]; exact h.cnt,by rw [hdm]; exact h.data,
    by rw [hdm]; exact h.src,by rw [hd.v]; exact hv8,by rw [hd.v]; exact hv9⟩
  · rw [gb _ (by decide),ub.other _ (by decide),ua.other _ (by decide),h.x0]
  · rw [gb _ (by decide),ub.gpr,ua.other _ (by decide),h.x27]
  · rw [gb _ (by decide),ub.other _ (by decide),ua.other _ (by decide),h.x2]
  · rw [gb _ (by decide),hb3]
  · rw [gb _ (by decide),ub.other _ (by decide),ua.gpr,h.x1]
  · intro r hr
    by_cases hm : r ∈ savedFrom.map Prod.fst
    · exact hd.gpr_of (.inl hm)
    · have n1 : r ≠ .x1 := by intro he; subst r; simp [preserved] at hr
      have n4 : r ≠ .x4 := by intro he; subst r; simp [preserved] at hr
      rw [gb r hm,ub.other r n1,ua.other r n4]
      refine h.cs r hr ?_ ?_ ?_ ?_ <;> intro he <;> subst r <;> simp [savedFrom] at hm
  · rw [hd.rd,hcr,ub.rd,ua.rd,h.rd]
  · rw [hd.wr,hcw,ub.wr,ua.wr,h.wr]
  · rw [hd.sp,hcsp,hbsp,hasp,h.sp]

/-- `enterXor`. -/
theorem tenterXor_ok {s₀ a : State} (hp : TPre s₀) (hg : ∀ r, r ≠ .x5 → a.gpr r = s₀.gpr r)
    (hm : a.mem = s₀.mem) (hrd : a.rd = s₀.rd) (hwr : a.wr = s₀.wr) (hsp : a.sp = s₀.sp)
    (hv : a.v = s₀.v) : WP isa (.block enterXor) a fun u => TInv s₀ 0 u ∧ Ret s₀ u.mem := by
  refine WP.block_append_iff.mpr ((tenter_ok hp hg hm hrd hwr hsp hv).mono fun b hb => ?_)
  have hw : b.wr = [stR s₀,tR s₀,bR s₀] := hb.wr.trans hp.wr
  have ho (d n : Nat) (hd : d + n ≤ 320) : InRegions b.wr (bp s₀ + BitVec.ofNat 64 d) n := by
    rw [hw]; exact ⟨bR s₀,by simp,Offset.contains_base _ hd (by omega_using [hd])⟩
  rw [show (savedLink.map fun (r, d) => Instr.str .x r .x3 d) = Spill.saveCode .x3 savedLink ++ [] from rfl]
  refine Spill.save_ok (by decide) (fun p hp' => by rw [hb.x3]; exact ho p.2 8 (by revert p; decide))
    (WP.block_nil ?_)
  have hf := Spill.saveMem_frame (l := savedLink) (lo := 288) (n := 8) (by decide) (by decide) b.mem
    (b.gpr .x3) b.gpr
  rw [hb.x3] at hf ⊢
  have hd : ∀ d n, d + n ≤ 288 → ∀ r ∈ [(⟨bp s₀ + BitVec.ofNat 64 288, 8⟩ : Region)],
      (⟨bp s₀ + BitVec.ofNat 64 d, n⟩ : Region).Disjoint r := by
    intro d n hd r hr
    rw [List.mem_singleton.mp hr]
    exact (Offset.disjoint _ (by omega_using [hd]) (by omega_using [hd]) (by omega_using [hd]))
  have hsub : ∀ R : Region, R.Disjoint (bR s₀) →
      ∀ r ∈ [(⟨bp s₀ + BitVec.ofNat 64 288, 8⟩ : Region)], R.Disjoint r := by
    intro R hR r hr
    rw [List.mem_singleton.mp hr]; exact hR.sub_right (Offset.sub_base _ (by decide))
  have hsv : Ret s₀ (Spill.saveMem b.mem (bp s₀) b.gpr savedLink) := by
    intro p hp'
    rw [Spill.saveMem_saved (by decide) b.mem (bp s₀) b.gpr p hp']
    exact hb.cs _ (by revert p; decide) (by revert p; decide) (by revert p; decide) (by revert p; decide)
      (by revert p; decide)
  refine ⟨⟨hb.x0,hb.x1,hb.x2,hb.x3,hb.x20,hb.x27,hb.le,hb.cs,hb.rd,hb.wr,hb.sp,?_,
    hb.data.frame hf (hsub _ hp.t_b),hb.src.frame hf (hsub _ hp.d_b),
    Spill.Saved.frame_in hb.saved (lo := 256) (n := 32) (by decide) hf (hd _ _ (by decide)),?_⟩,hsv⟩
  · show stateAt _ _ = _
    rw [VG.Proof.ChaCha20.AArch64.Xor.stateAt_frame hf (hsub _ hp.st_b)]
    exact hb.cnt
  · intro j
    show (Spill.saveMem b.mem (bp s₀) b.gpr savedLink).read _ 16 = _
    rw [hf.read (r := ⟨bp s₀ + BitVec.ofNat 64 128,32⟩)
      (Offset.contains (bp s₀) (by omega_using []) (by have := j.isLt; omega_using []) (by decide))
      (hd _ _ (by decide)) (by decide),hb.savedV j]

/-- `leaveXor`. -/
theorem tleaveXor_ok {s₀ s : State} (hp : TPre s₀) {t : Nat} (h : TInv (link s₀ (s.gpr .x30)) t s)
    (hr : Ret s₀ s.mem) : WP isa (.block leaveXor) s (TRest s₀ t) := by
  have hw : s.wr = [stR s₀,tR s₀,bR s₀] := h.wr.trans hp.wr
  refine WP.block_append_iff.mpr ((Spill.restore_wp (l := savedLink) h.x3 (by decide) (by decide)
    (fun p hp' => by
      rw [hw]
      exact ⟨bR s₀,by simp,Offset.contains_base _ (by revert p; decide) (by revert p; decide)⟩) hr).mono
    fun d hd => tleave_ok hp ?_)
  have hl := h.link (s' := d) (fun r hr => hd.other r (by
    intro hm; exact hr (List.mem_singleton.mp hm ▸ by decide))) hd.mem hd.rd hd.wr hd.sp
  have e : d.gpr .x30 = s₀.gpr .x30 := hd.gpr_of (.inl (by decide))
  rwa [link_link, e, link_self rfl] at hl

end VG.Proof.ChaCha20.AArch64.Mixed8
