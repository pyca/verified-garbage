module

public import VerifiedGarbage.Proof.Ed448.RISCV64.BaseStep
public import VerifiedGarbage.Spec.X448.Contract
import VerifiedGarbage.Proof.Ed448.Scalar
import VerifiedGarbage.Proof.X448.RISCV64.Freeze
import VerifiedGarbage.Proof.X448.RISCV64.Invert
import VerifiedGarbage.Proof.X448.Invert
import VerifiedGarbage.Proof.X25519.Bytes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.X25519.RISCV64.Mul
import VerifiedGarbage.Proof.X25519.RISCV64.Field
import VerifiedGarbage.Proof.X448.RISCV64.R64.Invert
public import VerifiedGarbage.Proof.X448.RISCV64.Slots

/-!
# Ed448 on RISCV64: the encoding of `R`

`baseEncode` writes the encoding of the point in `R` to `out`
(`baseEncode_ok`): `1/Z` by X448's `invert`, `x = X/Z` fully reduced into
`out` for its low bit, which goes to the top of the 57th byte, then `y = Y/Z`
over the first 56 (`encodePoint_code`).
-/

@[expose] public section

namespace VG.Proof.Ed448.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ed448.RISCV64 VG.Proof.X448.RISCV64
open VG.Proof.X25519.RISCV64 hiding V FS V_lt pass_ok limb_frame ACC_eq
open VG.Proof.X25519
open VG.Impl.X448.RISCV64 (ACC X2 Z2 R Y freeze)
open VG.Spec.X448 (Fe P)
open VG.Spec.Ed448 (Point)

section
variable {b : Addr}

/-- The slots below `Y` stay through `freeze`. -/
theorem slots_freeze {m m' : Mem} {o : Addr} {n : Nat}
    (hf : Frame [⟨b + BitVec.ofNat 64 Y, 56⟩, ⟨o, n⟩] m m') (hd : Region.Disjoint ⟨b, 2048⟩ ⟨o, n⟩)
    {qs : List Nat} {v : Nat → Fe} (hS : SlotsOk m b qs v) (hq : (qs.all fun q => q + 56 ≤ Y) = true) :
    SlotsOk m' b qs v := by
  intro q hq'
  obtain h := List.all_eq_true.mp hq q hq'
  simp only [decide_eq_true_eq] at h
  have hY : Y = 896 := rfl
  obtain e := limb_frame (o := q) hf fun r hr k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint _ (.inl (by omega_using [h, hk])) (by omega_using [h, hk, hY]) (by omega_using [hY])
    · exact hd.sub_left (Offset.sub_base _ (by omega_using [h, hY, hk]))
  rw [FS, V, val32_congr e]; exact hS q hq'

/-- The slots of the encoding. -/
def EQ : List Nat := [R, RX, RY, RZ]

theorem low_bit (x : Nat) :
    (BitVec.ofNat 64 (BitVec.ofNat 8 x).toNat &&& BitVec.ofNat 64 1) <<< 7 =
      BitVec.ofNat 64 (128 * (x % 2)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.and_one_is_mod, Nat.shiftLeft_eq]
  omega_arith

theorem byte0 {m : Mem} {o : Addr} {x : Nat} (h : VG.Spec.X448.bytesAt m o 56 = Proof.X25519.leBytes 56 x) :
    m o = BitVec.ofNat 8 x := by
  obtain e := congrArg List.head? h
  rw [show (56 : Nat) = 0 + 1 + 55 from rfl, Proof.X25519.leBytes_add, Proof.X25519.leBytes_add] at e
  simp only [VG.Spec.X448.bytesAt, Proof.X25519.leBytes, List.range_succ, List.range_zero] at e
  simpa using e

theorem baseEncode_ok {s : State} (hc : Ctx b s) {o : Addr} (h3 : s.gpr .a0 = o)
    (hout : (⟨o, 57⟩ : Region) ∈ s.wr) (hdisj : Region.Disjoint ⟨b, 2048⟩ ⟨o, 57⟩) {p : Point}
    (hS : SlotsOk s.mem b RQ (ptV p p)) :
    WP isa baseEncode s fun s' => Spec.Ed448.bytesAt s'.mem o 57 = Spec.Ed448.encodePoint p ∧ Rest R64.work s s' := by
  obtain hd56 : Region.Disjoint ⟨b, 2048⟩ ⟨o, 56⟩ := hdisj.sub_right (Region.sub_prefix (by decide))
  obtain hv : ∀ q ∈ EQ, q ≠ R → FS s.mem b q = ptV p p q := fun q hq hqR => hS q (by
    simp only [EQ, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hqR
    all_goals decide)
  unfold baseEncode
  refine WP.seq (WP.mono (R64.invertQ_ok (qs := EQ) (by decide) (by decide) (by decide) hc hv rfl)
    fun s1 ⟨hst1, hc1, hS1⟩ => ?_)
  refine WP.seq (WP.mono (R64.mulAt_ok (sv := ESV) (o := X2) (x := RX) (y := R) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨_, hc1, R64.Stp.refl _ _, rfl, rfl, hS1⟩) fun s2 ⟨_, C2⟩ => ?_)
  obtain hS2 := C2.slots
  obtain hr2' : Rest R64.work s s2 := hst1.rest.trans C2.stp.rest
  obtain hc2 : Ctx b s2 := C2.ctx
  obtain h32 : s2.gpr .a0 = o := by rw [hr2'.gpr _ (by decide), h3]
  refine WP.seq (WP.append (freeze_ok hc2 h32
    (fun k hk => in_base (len := 57) (by rw [hr2'.wr]; exact hout) (by omega_arith) (by omega_arith)) hd56)
    fun s3 ⟨hb3, hr3, hf3, _⟩ => ?_)
  obtain h33 : s3.gpr .a0 = o := by rw [hr3.gpr _ (by decide), h32]
  obtain hw3 : s3.wr = s.wr := by rw [hr3.wr, hr2'.wr]
  refine wp_lbz (a := o) (by decide) (by rw [h33, BitVec.add_zero])
    (by have := in_base (P := o) (d := 0) (n := 1) (List.mem_append_right s3.rd (hw3 ▸ hout)) (by decide)
          (by decide)
        rwa [BitVec.add_zero] at this) fun s4 u4 => ?_
  refine wp_li (by decide) fun s5 u5 => wp_and fun s6 u6 => wp_sll (by decide) fun s7 u7 => ?_
  -- `x` and its low bit.
  obtain ex : FS s2.mem b X2 = p.X * VG.Proof.X448.pw p.Z (P - 2) := by
    rw [hS2 X2 (by decide)]
    simp only [upd, ptV, RX, RY, RZ, X2, Z2, R, Nat.reduceEqDiff, ↓reduceIte]
  obtain e12 : s7.gpr .a5 = BitVec.ofNat 64 (128 * ((p.X * VG.Proof.X448.pw p.Z (P - 2)).val % 2)) := by
    rw [u7.gpr, u6.gpr, u5.gpr, u5.other _ (by decide), u4.gpr, byte0 hb3, ← low_bit]
    congr 4
    rw [← ex]; rfl
  obtain hr7 : Rest [.a6, .a5] s3 s7 :=
    (u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans (u7.rest (by decide))))
  obtain hm7 : s7.mem = s3.mem := by rw [u7.mem, u6.mem, u5.mem, u4.mem]
  refine wp_sb (a := o + BitVec.ofNat 64 56) (by decide) (by rw [hr7.gpr _ (by decide), h33])
    (by rw [hr7.wr, hw3]; exact in_base hout (by decide) (by decide)) fun s8 u8 => WP.block_nil ?_
  have hm8 : s8.mem = s3.mem.writeW (o + BitVec.ofNat 64 56) ((s7.gpr .a5).setWidth 8) := by rw [u8.mem, hm7]
  have f8 : Frame [⟨b + BitVec.ofNat 64 Y, 56⟩, ⟨o, 57⟩] s2.mem s8.mem := by
    rw [hm8]
    refine (hf3.sub fun r hr => ?_).writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (Offset.contains_base o (by decide) (by decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Region.sub_prefix (by decide)⟩
  have hr8 : Rest [.a6, .a5] s3 s8 := hr7.trans ((u8.rest []).mono (by simp))
  obtain hc8 : Ctx b s8 := (hc2.of_rest hr3 (by decide)).of_rest hr8 (by decide)
  -- `y`.
  refine WP.seq (WP.mono (R64.mulAt_ok (sv := ESV) (o := X2) (x := RY) (y := R) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨_, hc8, R64.Stp.refl _ _, rfl, rfl, slots_freeze f8 hdisj hS2 (by decide)⟩) fun s9 ⟨_, C9⟩ => ?_)
  obtain hr9 := C9.stp.rest
  obtain h39 : s9.gpr .a0 = o := by rw [hr9.gpr _ (by decide), hr8.gpr _ (by decide), h33]
  refine WP.mono (freeze_ok C9.ctx h39
    (fun k hk => in_base (len := 57) (by rw [hr9.wr, hr8.wr, hw3]; exact hout) (by omega_arith) (by omega_arith)) hd56)
    fun s10 ⟨hb10, hr10, hf10, _⟩ => ?_
  obtain ey : FS s9.mem b X2 = p.Y * VG.Proof.X448.pw p.Z (P - 2) := by
    rw [C9.slots X2 (by decide)]
    simp only [upd, ptV, RX, RY, RZ, X2, Z2, R, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, hr2'.trans ((hr3.mono (by decide)).trans ((hr8.mono (by decide)).trans
    (hr9.trans (hr10.mono (by decide)))))⟩
  -- The bytes.
  obtain ⟨X, Y', Z⟩ := p
  rw [Proof.Ed448.encodePoint_code, Proof.X448.invert_eq, Proof.X448.pow_pw,
    show (57 : Nat) = 56 + 1 from rfl, Proof.Ed448.bytesAt_eq, Proof.X25519.bytesAt_add]
  refine (congrArg (· ++ Spec.X25519.bytesAt s10.mem (o + BitVec.ofNat 64 56) 1) ?_).trans
    (congrArg (Proof.X25519.leBytes 56 (Y' * VG.Proof.X448.pw Z (P - 2)).val ++ ·) ?_)
  · refine hb10.trans (congrArg (Proof.X25519.leBytes 56) ?_)
    rw [← VG.Proof.X448.toFe_val, ← ey]; rfl
  · -- The product and the second `freeze` leave the 57th byte.
    have at56 : Region.Sub ⟨o + BitVec.ofNat 64 56, 1⟩ ⟨o, 57⟩ := Offset.sub_base _ (by decide)
    have k9 : s9.mem (o + BitVec.ofNat 64 56) = s8.mem (o + BitVec.ofNat 64 56) := C9.stp.frame _ fun r hr hcon => by
      rw [List.mem_singleton.mp hr] at hcon
      exact hdisj _ (Region.sub_prefix (by decide) _ hcon) (at56 _ (Region.contains_self _ _))
    have k10 : s10.mem (o + BitVec.ofNat 64 56) = s9.mem (o + BitVec.ofNat 64 56) := hf10 _ fun r hr hcon => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdisj _ (Offset.sub_base _ (by decide) _ hcon) (at56 _ (Region.contains_self _ _))
      · exact Offset.disjoint_base o (d := 56) (n := 1) (k := 56) (by decide) (by decide) _ (Region.contains_self _ _) hcon
    show [s10.mem (o + BitVec.ofNat 64 56 + BitVec.ofNat 64 0)] = _
    rw [BitVec.add_zero, k10, k9, hm8, VG.WriteBytes.writeW8_apply, ite_eq_left (by simp), e12]
    exact congrArg (· :: []) (stb_byte (toNat_imm (by omega_arith)))

end

end VG.Proof.Ed448.RISCV64
