module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairNew
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.Framework.AArch64.Interleave
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
meta import VerifiedGarbage.TCB.Axioms

/-! # The final entry of an odd matrix, from its first three blocks -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Paired (SingleContext LoadedW LastInput LastPostW LastStartPostW seedBytes
  fullWrites lastTail)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)

/-- **32 vectors from `x2` to `x19 + 400`.** -/
theorem lastCopy_ok {s : State} {p out : Addr} (h2 : s.gpr .x2 = out) (h19 : s.gpr .x19 = p)
    (hin : Covers [slotRegion out] (s.rd ++ s.wr)) (hw : Covers [⟨p, 2048⟩] s.wr)
    (hd : (Region.mk p 2048).Disjoint (slotRegion out)) :
    WP isa (.block Impl.MlKem.AArch64.Kem16P.lastCopy) s fun t =>
      Keep [] s t ∧ Frame [⟨p + BitVec.ofNat 64 400, 512⟩] s.mem t.mem ∧
      ∀ i < 512, t.mem ((p + BitVec.ofNat 64 400) + BitVec.ofNat 64 i) = s.mem (out + BitVec.ofNat 64 i) := by
  unfold Impl.MlKem.AArch64.Kem16P.lastCopy
  generalize hq : p + BitVec.ofNat 64 400 = q
  have hqd : (Region.mk q 512).Disjoint (slotRegion out) := by
    rw [← hq]; exact hd.sub_left (Offset.sub_base p (by decide))
  refine WP.mono (wp_range_flatMap (M := isa) (N := 32) (fun k (t : State) =>
      Keep [] s t ∧ Frame [⟨q, 512⟩] s.mem t.mem ∧
        ∀ i < 16 * k, t.mem (q + BitVec.ofNat 64 i) = s.mem (out + BitVec.ofNat 64 i))
    (fun k t hk ⟨kt, ft, wt⟩ => ?_) 32 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun t h => h
  have hc : (slotRegion out).Contains (out + BitVec.ofNat 64 (16 * k)) 16 :=
    Offset.contains_base out (by omega_using [hk]) (by omega_using [hk])
  have hcq : (Region.mk q 512).Contains (q + BitVec.ofNat 64 (16 * k)) 16 :=
    Offset.contains_base q (by omega_using [hk]) (by omega_using [hk])
  refine wp_ldrq (a := out + BitVec.ofNat 64 (16 * k)) ⟨by omega_using [], by omega_using [hk]⟩
    (by rw [kt.get .x2 (by decide), h2])
    (by rw [kt.rd, kt.wr]; exact hin _ _ ⟨_, List.mem_singleton_self _, hc⟩) fun u hu => ?_
  refine wp_strq (a := q + BitVec.ofNat 64 (16 * k)) ⟨by omega_using [], by omega_using [hk]⟩
    (by rw [hu.keep.get .x19 (by decide), kt.get .x19 (by decide), h19, ← hq, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by rw [hu.keep.wr, kt.wr, ← hq, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact Noise.inScratch hw (by omega_using [hk]) (by decide)) fun v hv => wp_nil ?_
  have hm : v.mem = t.mem.write (q + BitVec.ofNat 64 (16 * k)) 16 (t.mem.read (out + BitVec.ofNat 64 (16 * k)) 16) := by
    rw [hv.mem, hu.mem, hu.v]
  refine ⟨((kt.trans hu.keep).trans hv.keep).mono (by simp), ?_, fun i hi => ?_⟩
  · rw [hm]; exact ft.write (List.mem_singleton_self _) _ hcq
  · rw [hm]
    by_cases hj : i < 16 * k
    · rw [Mem.write_apply (by
        rw [Offset.sub_toNat' q (by omega_using [hk]) (by omega_using [hj, hk]), ite_eq_right (by omega_using [hj])]
        omega_using [hj, hk])]
      exact wt i hj
    · obtain ⟨j, rfl⟩ : ∃ j, i = 16 * k + j := ⟨i - 16 * k, by omega_using [hj]⟩
      have hj16 : j < 16 := by omega_using [hi]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, Interleave.write_at _ _ _ _ hj16 (by decide), Mem.extractLsb'_read _ _ hj16,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ft.bytes (R := slotRegion out) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hqd.symm)
        (by change 544 ≤ 2 ^ 64; decide) (by change 16 * k + j < 544; omega_using [hk, hj16])

/-- `kgLast`'s start: the caller's registers saved, and the blocks' address in `x2`. -/
def kgLastHead (ss off : Nat) : List Instr :=
  ptrTo .x2 .x27 ss ++ (Paired.saved.zipIdx.map fun (r, i) => .str .x r .x2 (1800 + 8 * i)) ++
    ([mov .x19 .x2] : List Instr) ++ ptrTo .x2 .x27 off

/-- `Kem16P.kgLast`, as `Paired.lastCode`. -/
def kgLastCode (sha3 : Impl.Sha3.AArch64.PairKernel) (sb ss a k off : Nat) : Prog isa :=
  .seq (.block (kgLastHead ss off)) (.seq (.block Impl.MlKem.AArch64.Kem16P.lastCopy)
    (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts) (.seq (Impl.MlKem.AArch64.Paired.reject 400 off .x22)
      (lastTail sha3 sb ss a k off))))

theorem kgLast_eq (L : KemLay) : Impl.MlKem.AArch64.Kem16P.kgLast sha3 L =
    kgLastCode sha3 KG.SB KG.SS (Impl.MlKem.AArch64.Kem16P.lastIdx L) L.k
      (KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L) := by
  simp only [Impl.MlKem.AArch64.Kem16P.kgLast, Paired.fullSample_eq, kgLastCode, kgLastHead, lastTail,
    Impl.MlKem.AArch64.seqs, ite_true]

theorem kgLastHead_ok {s : State} {p out table : Addr} {ss off : Nat} (hss : ss < 65536) (hoff : off < 65536)
    (hp : s.gpr .x27 + BitVec.ofNat 64 ss = p) (hout : s.gpr .x27 + BitVec.ofNat 64 off = out)
    (ctx : SingleContext p out table s) :
    WP isa (.block (kgLastHead ss off)) s fun t =>
      Keep [.x2, .x19] s t ∧ Frame [Noise.savedR p] s.mem t.mem ∧ Noise.Saved p s t.mem ∧
        t.gpr .x19 = p ∧ t.gpr .x2 = out := by
  unfold kgLastHead
  rw [List.append_assoc, List.append_assoc]
  refine wp_ptrTo (by decide) hss fun u hu eu => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Noise.saves_ok (p := p) (by rw [eu]; exact hp)
    (fun j hj => by rw [hu.wr]; exact Noise.inScratch ctx.scratch (by omega_using [hj]) (by decide)))
    fun v ⟨kv, sv, fv⟩ => ?_
  refine wp_mov fun w hw ew => wp_ptrTo' (by decide) hoff fun t ht et => ?_
  refine ⟨(((hu.keep.trans kv).trans hw.keep).trans ht.keep).mono (by simp),
    by rw [ht.mem, hw.mem, ← hu.mem]; exact fv, ?_, ?_, ?_⟩
  · intro j hj
    rw [ht.mem, hw.mem, sv j hj, hu.get _ (by
      rcases (by omega_using [hj] : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
  · rw [ht.get .x19 (by decide), ew, kv.gpr .x2 (by simp), eu, hp]
  · rw [et, hw.get .x27 (by decide), kv.gpr .x27 (by simp), hu.get .x27 (by decide), hout]

/-- The state before the first rejection: the blocks from the entry's place in the scratch. -/
theorem kgLast_load {s : State} {p out table : Addr} {B : Nat → Byte} {ss off : Nat} (hss : ss < 65536)
    (hoff : off < 65536) (hp : s.gpr .x27 + BitVec.ofNat 64 ss = p) (hout : s.gpr .x27 + BitVec.ofNat 64 off = out)
    (ctx : SingleContext p out table s) (ht : s.syms "VG_MLKEM_REJ_SHUFFLE" = table)
    (hB : ∀ i < 504, s.mem (out + BitVec.ofNat 64 i) = B i) :
    WP isa (.seq (.block (kgLastHead ss off)) (.block Impl.MlKem.AArch64.Kem16P.lastCopy)) s
      (LoadedW B p table s) := by
  refine WP.mono_syms (Q := fun t => Keep [.x2, .x19] s t ∧ Frame [⟨p, 2048⟩] s.mem t.mem ∧ Noise.Saved p s t.mem ∧
      t.gpr .x19 = p ∧ ∀ i < 504, t.mem ((p + 400) + BitVec.ofNat 64 i) = B i)
    (WP.seq (WP.mono (kgLastHead_ok hss hoff hp hout ctx) fun u ⟨ku, fu, su, u19, u2⟩ => ?_))
    fun t ⟨kt, ft, st, t19, bt⟩ sy =>
      ⟨kt.mono (by decide), ft.mono (by simp), st, t19, bt, by rw [sy, ht]⟩
  refine WP.mono (lastCopy_ok u2 u19 (by rw [ku.rd, ku.wr]; exact Covers.right ctx.output)
    (by rw [ku.wr]; exact ctx.scratch) ctx.apart) fun t ⟨kt, ft, bt⟩ => ?_
  refine ⟨(ku.trans kt).mono (by simp), ?_, ?_, (kt.get .x19).trans u19, fun i hi => ?_⟩
  · exact (fu.sub (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base p (by decide)⟩)).trans
      (ft.sub (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base p (by decide)⟩))
  · exact su.frame ft (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint p (by decide) (by decide) (by decide))
  · refine (bt i (by omega_using [hi])).trans (Eq.trans ?_ (hB i hi))
    exact fu.bytes (R := slotRegion out) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (ctx.apart.sub_left (Offset.sub_base p (by decide))).symm)
      (by change 544 ≤ 2 ^ 64; decide) (by change i < 544; omega_using [hi])

/-- **The final entry, from its three blocks.** -/
theorem kgLastCode_ok {s : State} {p seed out table : Addr} {sb ss a k off : Nat}
    (hss : ss < 4096) (hsb : sb + 32 ≤ 32768) (h8 : sb % 8 = 0) (hoff : off < 65536) (hk : 0 < k) (hk256 : k ≤ 256)
    (h : LastInput sb ss off p seed out table s) (ho : (Region.mk seed 32).Disjoint (slotRegion out))
    (hstatus : s.gpr .x24 = 0 ∨ s.gpr .x24 = 1)
    (hB : ∀ i < 504, s.mem (out + BitVec.ofNat 64 i) = xofByte (seedBytes s.mem seed a k) i) :
    WP isa (kgLastCode sha3 sb ss a k off) s (LastPostW (seedBytes s.mem seed a k) p out s) := by
  have combined := WP.mono_syms (Q := LastStartPostW (xofByte (seedBytes s.mem seed a k)) p out table s)
    (WP.seq (WP.mono (kgLast_load (Nat.lt_trans hss (by decide)) hoff h.ptr h.outPtr h.context h.symbol hB) fun u hu =>
      hu.reject hoff h.outPtr h.context))
    (R := fun u => WP isa (lastTail sha3 sb ss a k off) u (LastPostW (seedBytes s.mem seed a k) p out s))
    fun u hu sy => Paired.lastTail_ok (sha3 := sha3) hss hsb h8 hoff hk hk256 h.ptr h.seedPtr h.outPtr h.readable
      h.separate ho h.context h.symbol hstatus hu sy h.seedK
  exact WP.seq (WP.mono (WP.seq_iff.mp (WP.seq_iff.mp combined)) fun u hu =>
    WP.seq (WP.mono hu fun v hv => WP.seq (WP.mono (WP.seq_iff.mp hv) fun w hw => WP.seq hw)))

theorem kgLastHead_relCT {ss off : Nat} (hss : ss < 4096) (h4 : 4096 ≤ off) {σ₁ σ₂ : State}
    (sp : σ₁.sp = σ₂.sp) (h27 : σ₁.gpr .x27 = σ₂.gpr .x27) :
    RelCT isa (Eq2 σ₁ σ₂) (.seq (.block (kgLastHead ss off)) (.block Impl.MlKem.AArch64.Kem16P.lastCopy)) TT := by
  have hs : ¬ off < 4096 := Nat.not_lt.mpr h4
  obtain ⟨hc, h⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x27])
      (Code.eraseOff (.seq (.block (kgLastHead 0 4096)) (.block Impl.MlKem.AArch64.Kem16P.lastCopy))) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  exact rel_taint [.x27] sp (fun r hr => by rw [List.mem_singleton.mp hr]; exact h27)
    ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff (by
      simp only [kgLastHead, ptrTo, hs, hss, ite_true, ite_false, Nat.lt_irrefl, Code.eraseOff, List.map_append,
        List.map_cons, List.map_nil, Nat.reduceLT, Instr.eraseOff]) h⟩

/-- **Its timing depends on the public seed alone.** -/
theorem kgLastCode_relCT {s u : State} {p seed out table : Addr} {sb ss off a k : Nat}
    (hss : ss < 4096) (hsb : sb + 32 ≤ 32768) (h8 : sb % 8 = 0) (hoff : off < 65536) (h4 : 4096 ≤ off)
    (hk : 0 < k) (hk256 : k ≤ 256)
    (ps : LastInput sb ss off p seed out table s) (pu : LastInput sb ss off p seed out table u)
    (ho : (Region.mk seed 32).Disjoint (slotRegion out)) (sp : s.sp = u.sp) (base : s.gpr .x27 = u.gpr .x27)
    (seedEq : seedBytes s.mem seed a k = seedBytes u.mem seed a k)
    (bs : ∀ i < 504, s.mem (out + BitVec.ofNat 64 i) = xofByte (seedBytes s.mem seed a k) i)
    (bu : ∀ i < 504, u.mem (out + BitVec.ofNat 64 i) = xofByte (seedBytes u.mem seed a k) i) :
    RelCT isa (Eq2 s u) (kgLastCode sha3 sb ss a k off) TT := by
  have hss' : ss < 65536 := Nat.lt_trans hss (by decide)
  have start : RelCT isa (Eq2 s u) (.seq (.seq (.block (kgLastHead ss off)) (.block Impl.MlKem.AArch64.Kem16P.lastCopy))
      (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts) (Impl.MlKem.AArch64.Paired.reject 400 off .x22))) TT := by
    refine rel_seq (kgLastHead_relCT hss h4 sp base) (kgLast_load hss' hoff ps.ptr ps.outPtr ps.context ps.symbol bs)
      (kgLast_load hss' hoff pu.ptr pu.outPtr pu.context pu.symbol bu) fun t v ht hv => ?_
    have tsp : t.sp = v.sp := ht.keep.sp.trans (sp.trans hv.keep.sp.symm)
    refine rel_seq (rel_taint [.x19] tsp (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact ht.ptr.trans hv.ptr.symm) ⟨_, by taint_decide⟩)
      (ht.consts ps.context) (hv.consts pu.context) fun x y hx hy => ?_
    have x27 : x.gpr .x27 = s.gpr .x27 := (hx.keep.get .x27).trans (ht.keep.get .x27)
    have y27 : y.gpr .x27 = u.gpr .x27 := (hy.keep.get .x27).trans (hv.keep.get .x27)
    exact (Paired.reject_relCT (by decide) hoff (by decide : Reg.x22 ≠ .x3 ∧ Reg.x22 ≠ .x4)
      (by rw [hx.pointer, x27, ps.outPtr]; exact hx.env)
      (by rw [hy.pointer, y27, pu.outPtr, seedEq]; exact hy.env) hx.constants hy.constants
      (hx.keep.sp.trans (tsp.trans hy.keep.sp.symm)) (hx.pointer.trans hy.pointer.symm)
      (by rw [x27, y27, base]) (hx.tablePtr.trans hy.tablePtr.symm)).mono (fun _ _ h => h) fun _ _ _ => trivial
  have wp : ∀ {t : State}, LastInput sb ss off p seed out table t →
      (∀ i < 504, t.mem (out + BitVec.ofNat 64 i) = xofByte (seedBytes t.mem seed a k) i) →
      WP isa (.seq (.seq (.block (kgLastHead ss off)) (.block Impl.MlKem.AArch64.Kem16P.lastCopy))
        (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts) (Impl.MlKem.AArch64.Paired.reject 400 off .x22))) t
        fun v => LastStartPostW (xofByte (seedBytes t.mem seed a k)) p out table t v ∧ v.syms = t.syms :=
    fun h hb => WP.mono_syms (WP.seq (WP.mono (kgLast_load hss' hoff h.ptr h.outPtr h.context h.symbol hb) fun v hv =>
      hv.reject hoff h.outPtr h.context)) fun _ h sy => ⟨h, sy⟩
  have grouped := rel_seq (c₂ := lastTail sha3 sb ss a k off) start (wp ps bs) (wp pu bu) fun t v ht hv =>
    (Paired.lastTail_relCT (sha3 := sha3) hss hsb h8 hoff hk hk256 ps pu ho sp base seedEq).mono
      (fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨ht.1, hv.1, ht.2, hv.2⟩) fun _ _ h => h
  intro t v tr ur t' v' h et ev
  have re : ∀ {t t' : State} {tr : List Leak}, Exec isa (kgLastCode sha3 sb ss a k off) t tr t' →
      Exec isa (.seq (.seq (.seq (.block (kgLastHead ss off)) (.block Impl.MlKem.AArch64.Kem16P.lastCopy))
        (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts) (Impl.MlKem.AArch64.Paired.reject 400 off .x22)))
        (lastTail sha3 sb ss a k off)) t tr t' := by
    intro t t' tr h
    obtain ⟨_, _, _, rfl, e1, h⟩ := Paired.seq_parts h
    obtain ⟨_, _, _, rfl, e2, h⟩ := Paired.seq_parts h
    obtain ⟨_, _, _, rfl, e3, h⟩ := Paired.seq_parts h
    obtain ⟨_, _, _, rfl, e4, h⟩ := Paired.seq_parts h
    have ee := Exec.seq (Exec.seq (Exec.seq e1 e2) (Exec.seq e3 e4)) h
    simpa only [List.append_assoc] using ee
  exact grouped t v tr ur t' v' h (re et) (re ev)

end VG.Proof.MlKem.AArch64.Kem16P
