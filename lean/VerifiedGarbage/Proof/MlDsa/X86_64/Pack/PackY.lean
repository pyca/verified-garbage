module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncodeAvx2
import VerifiedGarbage.Proof.MlKem.X86_64.Encode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.MlDsa.Pack.Arith
import VerifiedGarbage.Proof.MlDsa.Pack.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on x86-64: packing with AVX2

Untrusted: everything here is checked by Lean. `vg_mldsa_simple_bit_pack_avx2`
and `vg_mldsa_bit_pack_avx2` (`Impl/MlDsa/X86_64/Pack/Avx2.lean`) meet the
contracts of the functions they are variants of, in constant time
(`sbp_verified`, `bp_verified`). One step of the loop stores the eight fields
of a group as `d` bytes (`packLo_ok` and `packHi_ok`, for fields of at most 13
bits and for wider ones); the loops are those of the functions without AVX2.
-/

-- separate module: its proofs cost more than its imports, and its importer, the backend, changes more often

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack.PackY

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64 (dArg regsLo agree_regsLo gprPreserved_of Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep Written)
open VG.Proof.MlDsa.Pack
open VG.Proof.MlKem.X86_64.S4 (LUpd GUpd wp_vbin wp_vvar wp_vld256 wp_vshift wp_addi')
open VG.Proof.MlKem (digits ofNat8_eq)
open VG.Proof.MlKem.X86_64.D12Y (yconst_ok' wp_mov32i wp_subi' wp_vzu wp_vbin128)
open VG.Proof.MlKem.X86_64.CEY (wp_vsh128 wp_vext1 wp_vst128 toNat_qword0 toNat_qword1 toNat_qword toNat_dword' toNat_eq_dwords toNat_ofDwords
  dword_sllv dword_ld wp_movqR qword_app0 qword_app1)
open VG.Proof.MlKem.X86_64.E12Y (wp_vblend)
open VG.Proof.Sha3.X86_64 (WP.cons)
open VG.Impl.MlKem.X86_64 (yconst)
open VG.Impl.Sha3.X86_64.X4 (vb)
open UnpackY (Keep2 Keep2.trans FinY PreY)

private theorem kupd {s s' : State} {r : XReg} {v : Nat → BitVec 128} (u : LUpd s s' r v) (h : r = .xmm0 ∨ r = .xmm1) : Keep2 s s' :=
  fun x h0 h1 l hl => u.other x (by rintro rfl; exact h.elim h0 h1) l hl

/-- The widths. -/
abbrev Ps : List Nat := [3, 4, 6, 10, 13, 18, 20]

/-- What the high quadword of a lane is shifted left by. -/
abbrev sh (d : Nat) : Nat := if d = 18 then 4 else if d = 26 then 4 else 0

abbrev cA (d : Nat) : BitVec 128 := ofDwords (BitVec.ofNat 32 (32 - d)) 0 (BitVec.ofNat 32 (32 - d)) 0
abbrev cB (d : Nat) : BitVec 128 := ofDwords (BitVec.ofNat 32 (32 - d)) 0 (BitVec.ofNat 32 (32 - d - sh d)) 0

/-- `pairs`, of a lane. -/
abbrev pairV (d : Nat) (a : BitVec 128) : BitVec 128 := VVarOp.eval .vpsrlvq (VVarOp.eval .vpsllvd a (cA d)) (cB d)

theorem qword_srlv (a b : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (VVarOp.eval .vpsrlvq a b) i = if (qword b i).toNat < 64 then qword a i >>> (qword b i).toNat else 0 := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl <;> simp only [VVarOp.eval, qword_app0, qword_app1]

/-- The two fields of each quadword, joined. -/
theorem pair_ok {d : Nat} (hd : d ∈ 26 :: Ps) {a : BitVec 128} (h : ∀ e < 4, (dword a e).toNat < 2 ^ d) :
    (qword (pairV d a) 0).toNat = (dword a 0).toNat + 2 ^ d * (dword a 1).toNat ∧
    (qword (pairV d a) 1).toNat = 2 ^ sh d * ((dword a 2).toNat + 2 ^ d * (dword a 3).toNat) := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have e : ∀ d ∈ 26 :: Ps, (dword (cA d) 0).toNat = 32 - d ∧ (dword (cA d) 1).toNat = 0 ∧ (dword (cA d) 2).toNat = 32 - d ∧
    (dword (cA d) 3).toNat = 0 ∧ (qword (cB d) 0).toNat = 32 - d ∧ (qword (cB d) 1).toNat = 32 - d - sh d := by decide
  obtain ⟨a0, a1, a2, a3, b0, b1⟩ := e d hd
  rw [pairV, qword_srlv _ _ (by decide), qword_srlv _ _ (by decide), b0, b1, ite_eq_left (by omega_using []), ite_eq_left (by omega_using []),
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, toNat_qword0, toNat_qword1, dword_sllv _ _ (by decide), dword_sllv _ _ (by decide),
    dword_sllv _ _ (by decide), dword_sllv _ _ (by decide), a0, a1, a2, a3]
  have hl : 32 - d < 32 := (by decide : ∀ d ∈ 26 :: Ps, 32 - d < 32) d hd
  simp only [hl, Nat.shiftRight_eq_div_pow, show (0 < 32) = True from eq_true (by decide), ite_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.shiftLeft_zero]
  generalize (dword a 0).toNat = x0 at *
  generalize (dword a 1).toNat = x1 at *
  generalize (dword a 2).toNat = x2 at *
  generalize (dword a 3).toNat = x3 at *
  clear hl e a0 a1 a2 a3 b0 b1 h
  simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [sh, Nat.reduceSub, Nat.reducePow, Nat.reduceEqDiff, ite_true, ite_false] at * <;>
    constructor <;> omega_arith

/-! ### At most 13 bits -/

theorem or_toNat {w m : Nat} {A B : BitVec w} {b : Nat} (hA : A.toNat < 2 ^ m) (hB : B.toNat = 2 ^ m * b) :
    (A ||| B).toNat = A.toNat + B.toNat := by
  rw [BitVec.toNat_or, hB, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hA, Nat.add_comm]

theorem lo_ok {d : Nat} (hd : d ≤ 13) {a : BitVec 128} {p0 p1 : Nat} (h0 : (qword a 0).toNat = p0) (h1 : (qword a 1).toNat = p1)
    (l0 : p0 < 2 ^ (2 * d)) (l1 : p1 < 2 ^ (2 * d)) :
    (qword (XBinOp.eval .por a (XShiftOp.eval .psllq (XBinOp.eval .punpckhqdq a a) (BitVec.ofNat 8 (2 * d)))) 0).toNat = p0 + 2 ^ (2 * d) * p1 := by
  have hn : (BitVec.ofNat 8 (2 * d)).toNat = 2 * d := by rw [BitVec.toNat_ofNat]; omega_using [hd]
  have hB : (qword a 1 <<< (2 * d)).toNat = 2 ^ (2 * d) * p1 := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mul_comm]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l1 (Nat.two_pow_pos _)) ?_)
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_using [hd])
  rw [XBinOp.eval, StraightY.qword_or, StraightY.qword_psllq _ (by rw [hn]; omega_using [hd]) (by decide), hn, qword_punpckhqdq0,
    or_toNat (by rw [h0]; exact l0) hB, h0, hB]

/-! ### 18, 20 and 26 bits -/

abbrev hiV (d : Nat) (a : BitVec 128) : BitVec 128 :=
  XBinOp.eval .por (blendDwords a 0 0xC) (XShiftOp.eval .psrldq (blendDwords a 0 3) (BitVec.ofNat 8 (8 - d / 4)))

theorem blendC (a : BitVec 128) : (blendDwords a 0 0xC).toNat = a.toNat % 2 ^ 64 := by
  have e : blendDwords a 0 0xC = ofDwords (dword a 0) (dword a 1) 0 0 := rfl
  rw [e, toNat_ofDwords, toNat_dword', toNat_dword', show (0 : BitVec 32).toNat = 0 from rfl]; simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one]; omega_arith

theorem blend3 (a : BitVec 128) : (blendDwords a 0 3).toNat = a.toNat / 2 ^ 64 * 2 ^ 64 := by
  have e : blendDwords a 0 3 = ofDwords 0 0 (dword a 2) (dword a 3) := rfl
  have := a.isLt
  rw [e, toNat_ofDwords, toNat_dword', toNat_dword', show (0 : BitVec 32).toNat = 0 from rfl]; simp only [Nat.reduceMul, Nat.reducePow] at *; omega_arith

theorem toNat_psrldq (a : BitVec 128) {n : Nat} (hn : n ≤ 16) : (XShiftOp.eval .psrldq a (BitVec.ofNat 8 n)).toNat = a.toNat / 2 ^ (8 * n) := by
  have e : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega_using [hn]
  simp only [XShiftOp.eval, e, Nat.min_eq_left hn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

theorem toNat_pslldq (a : BitVec 128) {n : Nat} (hn : n ≤ 16) :
    (XShiftOp.eval .pslldq a (BitVec.ofNat 8 n)).toNat = a.toNat * 2 ^ (8 * n) % 2 ^ 128 := by
  have e : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega_using [hn]
  simp only [XShiftOp.eval, e, Nat.min_eq_left hn, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem hi_ok {d : Nat} (hd : d = 18 ∨ d = 20 ∨ d = 26) {a : BitVec 128} {p0 p1 : Nat} (h0 : (qword a 0).toNat = p0)
    (h1 : (qword a 1).toNat = 2 ^ sh d * p1) (l0 : p0 < 2 ^ (2 * d)) (l1 : p1 < 2 ^ (2 * d)) :
    (hiV d a).toNat = p0 + 2 ^ (2 * d) * p1 := by
  have ha := a.isLt
  rw [toNat_qword] at h0 h1
  have hA : (blendDwords a 0 0xC).toNat = p0 := by rw [blendC]; omega_using [h0]
  have hB : (XShiftOp.eval .psrldq (blendDwords a 0 3) (BitVec.ofNat 8 (8 - d / 4))).toNat = 2 ^ (2 * d) * p1 := by
    rw [toNat_psrldq _ (by omega_using []), blend3]
    generalize a.toNat = A at *
    rcases hd with rfl | rfl | rfl <;> simp only [sh, Nat.reducePow, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false] at * <;> omega_arith
  rw [hiV, XBinOp.eval, or_toNat (by rw [hA]; exact l0) hB, hA, hB]

/-- The last 16 bytes of a group. -/
abbrev hi2 (d : Nat) (a b : BitVec 128) : BitVec 128 :=
  XBinOp.eval .por (XShiftOp.eval .psrldq a (BitVec.ofNat 8 (d - 16))) (XShiftOp.eval .pslldq b (BitVec.ofNat 8 (16 - d / 2)))

theorem hi2_ok {d : Nat} (hd : d = 18 ∨ d = 20 ∨ d = 26) {a b : BitVec 128} (ha : a.toNat < 2 ^ (4 * d)) (hb : b.toNat < 2 ^ (4 * d)) :
    (hi2 d a b).toNat = (a.toNat + 2 ^ (4 * d) * b.toNat) / 2 ^ (8 * (d - 16)) := by
  have hA := toNat_psrldq a (n := d - 16) (by omega_using [hd])
  have hB := toNat_pslldq b (n := 16 - d / 2) (by omega_using [hd])
  have l : (XShiftOp.eval .psrldq a (BitVec.ofNat 8 (d - 16))).toNat < 2 ^ (128 - 4 * d) := by
    rw [hA]; rcases hd with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at * <;> omega_arith
  have m : (XShiftOp.eval .pslldq b (BitVec.ofNat 8 (16 - d / 2))).toNat = 2 ^ (128 - 4 * d) * b.toNat := by
    rw [hB]; rcases hd with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv] at * <;> omega_arith
  rw [hi2, XBinOp.eval, or_toNat l m, m, hA]
  rcases hd with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at * <;> omega_arith

/-- `e + n` bytes written by two stores that may overlap. -/
theorem written_two' {m m₁ m₂ : Mem} {o : Addr} {a e n : Nat} {v₁ v₂ : Nat → Byte} (h₁ : Written m m₁ o a v₁)
    (h₂ : Written m₁ m₂ (o + BitVec.ofNat 64 e) n v₂) (he : e ≤ a) (ha : a ≤ e + n) (hn : e + n < 2 ^ 64) :
    Written m m₂ o (e + n) fun j => if j < e then v₁ j else v₂ (j - e) := by
  intro x
  rw [h₂ x, h₁ x]
  have q : x - (o + BitVec.ofNat 64 e) = (x - o) - BitVec.ofNat 64 e := by bv_omega
  rw [q]
  generalize x - o = y
  have hy := y.isLt
  by_cases h : y.toNat < e
  · have q : ¬ (y - BitVec.ofNat 64 e).toNat < n := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_arith
    rw [ite_eq_right q, ite_eq_left (by omega_arith), ite_eq_left (by omega_arith)]
    exact (ite_eq_left h).symm
  · have q : (y - BitVec.ofNat 64 e).toNat = y.toNat - e := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_arith
    rw [q]
    by_cases h' : y.toNat < e + n
    · rw [ite_eq_left (by omega_arith), ite_eq_left h']
      exact (ite_eq_right h).symm
    · rw [ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), ite_eq_right h']

/-! ### A group -/

/-- The constants for fields of `d` bits. -/
structure PC (d : Nat) (s : State) : Prop where
  a : ∀ l < 2, s.lane .xmm2 l = cA d
  b : ∀ l < 2, s.lane (pairC d) l = cB d
  z : ∀ l < 2, s.lane .xmm4 l = 0

theorem pairC_ne (d : Nat) : pairC d ≠ .xmm0 ∧ pairC d ≠ .xmm1 := by unfold pairC; split <;> decide

theorem PC.keep {d : Nat} {s s' : State} (h : PC d s) (e : Keep2 s s') : PC d s' :=
  ⟨fun l hl => by rw [e _ (by decide) (by decide) l hl, h.a l hl], fun l hl => by rw [e _ (pairC_ne d).1 (pairC_ne d).2 l hl, h.b l hl],
    fun l hl => by rw [e _ (by decide) (by decide) l hl, h.z l hl]⟩

/-- The lanes of `ymm0` hold the pairs `p`. -/
abbrev Pairs (d : Nat) (p : Nat → Nat → Nat) (s : State) : Prop := ∀ l < 2, (qword (s.lane .xmm0 l) 0).toNat = p l 0 ∧
  (qword (s.lane .xmm0 l) 1).toNat = 2 ^ sh d * p l 1

/-- The number of a lane. -/
abbrev num (d : Nat) (p : Nat → Nat → Nat) (l : Nat) : Nat := p l 0 + 2 ^ (2 * d) * p l 1

theorem num_lt {d : Nat} {p : Nat → Nat → Nat} (hp : ∀ l < 2, ∀ i < 2, p l i < 2 ^ (2 * d)) {l : Nat} (hl : l < 2) : num d p l < 2 ^ (4 * d) :=
  add_mul_lt (hp l hl 0 (by decide)) (hp l hl 1 (by decide)) (by omega_arith)

theorem packLo_ok {d : Nat} (hd : d ∈ Ps) (h13 : d ≤ 13) {p : Nat → Nat → Nat} (hp : ∀ l < 2, ∀ i < 2, p l i < 2 ^ (2 * d)) {s : State}
    (h : Pairs d p s) (hout : ∀ u k, u + k ≤ d → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (packLo d)) s fun s' => (Written s.mem s'.mem (s.gpr .r8) d (bytesOf (num d p 0 + 2 ^ (4 * d) * num d p 1)) ∧ Keep2 s s') ∧
      Keep [.rax, .r10, .r11] s s' := by
  have e : sh d = 0 := by rw [sh, ite_eq_right (by omega_using [h13]), ite_eq_right (by omega_using [h13])]
  have v : ∀ l < 2, ∀ s3 : State, ∀ {s1 s2 : State}, LUpd s2 s3 .xmm0 (fun l => XBinOp.eval .por (s2.lane .xmm0 l) (s2.lane .xmm1 l)) →
      LUpd s1 s2 .xmm1 (fun l => XShiftOp.eval .psllq (s1.lane .xmm1 l) (BitVec.ofNat 8 (2 * d))) →
      LUpd s s1 .xmm1 (fun l => XBinOp.eval .punpckhqdq (s.lane .xmm0 l) (s.lane .xmm0 l)) → (qword (s3.lane .xmm0 l) 0).toNat = num d p l := by
    intro l hl s3 s1 s2 u3 u2 u1
    obtain ⟨h0, h1⟩ := h l hl
    rw [e, Nat.pow_zero, Nat.one_mul] at h1
    rw [u3.val l hl, u2.val l hl, u1.val l hl, u2.other _ (by decide) l hl, u1.other _ (by decide) l hl]
    exact lo_ok h13 h0 h1 (hp l hl 0 (by decide)) (hp l hl 1 (by decide))
  unfold packLo
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => (s'.gpr .r10).toNat = num d p 0 ∧ (s'.gpr .rax).toNat = num d p 1 ∧ s'.mem = s.mem ∧ Keep2 s s' ∧ Keep [.rax, .r10] s s')
    (wp_vbin fun s1 u1 => wp_vshift fun s2 u2 => wp_vbin fun s3 u3 => wp_movqR fun s4 u4 => wp_vext1 fun s5 u5 => wp_movqR fun s6 u6 =>
      WP.block_nil ⟨?_, ?_, by rw [u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem], ?_, ?_, ?_, ?_⟩) fun s6 ⟨h10, hax, m6, k2, k⟩ => ?_
  · rw [u6.other _ (by decide), u5.gpr, u4.gpr]
    exact v 0 (by decide) s3 u3 u2 u1
  · rw [u6.gpr, show s5.xmm .xmm0 = s5.lane .xmm0 0 from rfl, u5.val 0 (by decide), ite_eq_left rfl, u4.lane]
    exact v 1 (by decide) s3 u3 u2 u1
  · exact ((((kupd u1 (.inr rfl)).trans (kupd u2 (.inr rfl))).trans (kupd u3 (.inl rfl))).trans fun r _ _ l _ => u4.lane r l).trans
      ((kupd u5 (.inl rfl)).trans fun r _ _ l _ => u6.lane r l)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u6.other _ hr.1, u5.gpr, u4.other _ hr.2, u3.gpr, u2.gpr, u1.gpr]
  · rw [u6.rd, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd]
  · rw [u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr]
  · refine WP.mono (packJoin_ok (d := d) ((by decide : ∀ d ∈ Ps, d ≤ 13 → 2 ≤ d ∧ d ≤ 6 ∨ 10 ≤ d ∧ d ≤ 13) d hd h13) s6 (by rw [h10]; exact num_lt hp (by decide)) (by rw [hax]; exact num_lt hp (by decide))
      fun u n hu => by rw [k.2.2, k.gpr (by decide)]; exact hout u n hu) fun s7 ⟨⟨w, x, y⟩, k'⟩ => ⟨⟨?_, k2.trans fun r _ _ l _ => ?_⟩, (k.trans k').mono (by decide)⟩
    · rwa [h10, hax, m6, k.gpr (by decide)] at w
    · rw [State.lane, State.lane, x, y]

theorem packHi_ok {d : Nat} (hd : d = 18 ∨ d = 20 ∨ d = 26) {p : Nat → Nat → Nat} (hp : ∀ l < 2, ∀ i < 2, p l i < 2 ^ (2 * d)) {s : State}
    (h : Pairs d p s) (z : ∀ l < 2, s.lane .xmm4 l = 0) (hout : ∀ u k, u + k ≤ d → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (packHi d)) s fun s' => (Written s.mem s'.mem (s.gpr .r8) d (bytesOf (num d p 0 + 2 ^ (4 * d) * num d p 1)) ∧ Keep2 s s') ∧
      Keep [.rax, .r10, .r11] s s' := by
  unfold packHi
  refine wp_vblend fun s1 u1 => wp_vshift fun s2 u2 => wp_vblend fun s3 u3 => wp_vbin fun s4 u4 => ?_
  have v : ∀ l < 2, s4.lane .xmm0 l = hiV d (s.lane .xmm0 l) := fun l hl => by
    rw [u4.val l hl, u3.val l hl, u3.other _ (by decide) l hl, u2.val l hl, u1.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, u2.other .xmm0 (by decide) 0 (by decide), u2.other .xmm4 (by decide) 0 (by decide), u1.other .xmm0 (by decide) 0 (by decide),
        u1.other .xmm4 (by decide) 0 (by decide), z 0 (by decide)]; rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), u2.other .xmm0 (by decide) 1 (by decide), u2.other .xmm4 (by decide) 1 (by decide), u1.other .xmm0 (by decide) 1 (by decide),
        u1.other .xmm4 (by decide) 1 (by decide), z 1 (by decide)]; rfl
  have n : ∀ l < 2, (s4.lane .xmm0 l).toNat = num d p l := fun l hl => by
    rw [v l hl]; exact hi_ok hd (h l hl).1 (h l hl).2 (hp l hl 0 (by decide)) (hp l hl 1 (by decide))
  have g4 : s4.gpr = s.gpr := by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr]
  have m4 : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  have r4 : s4.rd = s.rd := by rw [u4.rd, u3.rd, u2.rd, u1.rd]
  have w4 : s4.wr = s.wr := by rw [u4.wr, u3.wr, u2.wr, u1.wr]
  have k4 : Keep2 s s4 := (((kupd u1 (.inr rfl)).trans (kupd u2 (.inr rfl))).trans (kupd u3 (.inl rfl))).trans (kupd u4 (.inl rfl))
  clear u1 u2 u3 u4 v
  refine wp_vst128 (a := s.gpr .r8 + BitVec.ofNat 64 0) (by rw [ea_at', g4]) (by rw [w4]; exact hout 0 16 (by omega_using [hd])) fun s5 g5 l5 m5 r5 w5 => ?_
  refine wp_vext1 fun s6 u6 => wp_vsh128 fun s7 u7 => wp_vsh128 fun s8 u8 => wp_vbin128 fun s9 u9 => ?_
  have g9 : s9.gpr = s.gpr := by rw [u9.gpr, u8.gpr, u7.gpr, u6.gpr, g5, g4]
  have m9 : s9.mem = s5.mem := by rw [u9.mem, u8.mem, u7.mem, u6.mem]
  have w9 : s9.wr = s.wr := by rw [u9.wr, u8.wr, u7.wr, u6.wr, w5, w4]
  have v9 : s9.lane .xmm0 0 = hi2 d (s4.lane .xmm0 0) (s4.lane .xmm0 1) := by
    rw [u9.val 0 (by decide), ite_eq_left rfl, u8.val 0 (by decide), ite_eq_left rfl, u8.other _ (by decide) 0 (by decide), u7.val 0 (by decide), ite_eq_left rfl,
      u7.other _ (by decide) 0 (by decide), u6.val 0 (by decide), ite_eq_left rfl, u6.other _ (by decide) 0 (by decide), l5, l5]
    rfl
  have k5 : Keep2 s4 s5 := fun r _ _ l _ => l5 r l
  have k9 : Keep2 s5 s9 := (((kupd u6 (.inr rfl)).trans (kupd u7 (.inr rfl))).trans (kupd u8 (.inl rfl))).trans (kupd u9 (.inl rfl))
  refine wp_vst128 (a := s.gpr .r8 + BitVec.ofNat 64 (d - 16)) (by rw [ea_at', g9]) (by rw [w9]; exact hout _ 16 (by omega_using [hd])) fun s10 g10 l10 m10 r10 w10 =>
    WP.block_nil ⟨⟨?_, k4.trans (k5.trans (k9.trans fun r _ _ l _ => l10 r l))⟩, fun r _ => by rw [g10, g9], by rw [r10, u9.rd, u8.rd, u7.rd, u6.rd, r5, r4], by rw [w10, w9]⟩
  have a1 := written_writeW s.mem (s.gpr .r8) (w := 128) (n := 16) rfl (s4.lane .xmm0 0)
  have a2 := written_writeW s5.mem (s.gpr .r8 + BitVec.ofNat 64 (d - 16)) (w := 128) (n := 16) rfl (s9.lane .xmm0 0)
  rw [← m9, ← m10] at a2
  rw [Proof.MlKem.X86_64.add_ofNat_zero, m4] at m5
  rw [← m5, ← m9] at a1
  have a := written_two' a1 a2 (by omega_using [hd]) (by omega_using [hd]) (by omega_using [hd])
  rw [show d - 16 + 16 = d by omega_using [hd]] at a
  have l0 := num_lt hp (show 0 < 2 by decide)
  refine a.congr fun j hj => ?_
  split
  · rename_i hj
    refine ofNat8_eq ?_
    rw [n 0 (by decide)]
    have q : 2 ^ (4 * d) = 2 ^ (8 * j) * (256 * 2 ^ (4 * d - 8 * j - 8)) := by
      rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega_using [hd, hj]
    rw [q, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · rename_i hj
    refine congrArg (BitVec.ofNat 8) ?_
    rw [v9, hi2_ok hd (by rw [n 0 (by decide)]; exact l0) (by rw [n 1 (by decide)]; exact num_lt hp (by decide)), n 0 (by decide), n 1 (by decide),
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (d - 16) + 8 * (j - (d - 16)) = 8 * j by omega_arith]

theorem tail_ok {d : Nat} (hd : d ≤ 20) {s : State} :
    WP isa (.block [.alu .add .rdi (.imm 32), .alu .add .r8 (.imm (BitVec.ofNat 32 d)), .alu .sub .rcx (.imm 1)]) s fun s' =>
      (s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (4 * 8) ∧ s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 d ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.mem = s.mem ∧ Keep2 s s') ∧ Keep [.rdi, .r8, .rcx] s s' := by
  refine wp_addi' fun s1 u1 => wp_addi' fun s2 u2 => wp_subi' fun s3 u3 hz => WP.block_nil ⟨⟨?_, ?_, ?_, ?_, by rw [u3.mem, u2.mem, u1.mem],
    fun r _ _ l _ => by rw [u3.lane, u2.lane, u1.lane]⟩, fun r hr => ?_, by rw [u3.rd, u2.rd, u1.rd], by rw [u3.wr, u2.wr, u1.wr]⟩
  · rw [u3.other _ (by decide), u2.other _ (by decide), u1.gpr]; rfl
  · rw [u3.other _ (by decide), u2.gpr, u1.other _ (by decide), Proof.MlKem.X86_64.sx_ofNat (by omega_using [hd])]
  · rw [u3.gpr, u2.other _ (by decide), u1.other _ (by decide)]; rfl
  · rw [hz, u2.other _ (by decide), u1.other _ (by decide)]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u3.other _ hr.2.2, u2.other _ hr.2.1, u1.other _ hr.1]

theorem vec_group {fin : List Instr} {W : Nat → BitVec 32} {J : State → Prop} (hf : FinY fin W J)
    (hJ : ∀ s s', Keep2 s s' → J s → J s') {F : BitVec 32 → Nat} (hF : ∀ w, (W w.toNat).toNat = F w) {d : Nat} (hd : d ∈ Ps) :
    GroupOk (packVecY fin d) F d 8 d fun s => PC d s ∧ J s := by
  intro s ⟨hc, hj⟩ hin hout _ hlt
  have hd20 : d ≤ 20 := (by decide : ∀ d ∈ Ps, d ≤ 20) d hd
  let V : Nat → Nat := fun j => F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32)
  let p : Nat → Nat → Nat := fun l i => V (4 * l + 2 * i) + 2 ^ d * V (4 * l + 2 * i + 1)
  have hp : ∀ l < 2, ∀ i < 2, p l i < 2 ^ (2 * d) := fun l hl i hi =>
    add_mul_lt (hlt _ (by omega_using [hl, hi])) (hlt _ (by omega_using [hl, hi])) (Nat.le_refl _)
  unfold packVecY
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => (∀ l < 2, ∀ e < 4, F (dword (s'.lane .xmm0 l) e) = V (4 * l + e)) ∧ s'.mem = s.mem ∧ Keep2 s s' ∧ Keep [] s s')
    (wp_vld256 (a := s.gpr .rdi + BitVec.ofNat 64 0) (ea_at' ..) (hin 0 32 (by decide)) fun s1 u1 => WP.block_nil ⟨fun l hl e he => ?_, u1.mem, kupd u1 (.inl rfl),
      fun r _ => by rw [u1.gpr], u1.rd, u1.wr⟩) fun s1 ⟨h1, m1, k1, g1⟩ => ?_
  · rw [u1.val l hl, dword_ld _ _ hl he, off_add, show 0 + (16 * l + 4 * e) = 4 * (4 * l + e) by omega_using []]
  rw [WP.block_append_iff]
  refine WP.mono (hf s1 (hJ _ _ k1 hj)) fun s2 ⟨h2, g2, m2, r2, w2, k2⟩ => ?_
  replace h2 : ∀ l < 2, ∀ e < 4, (dword (s2.lane .xmm0 l) e).toNat = V (4 * l + e) := fun l hl e he => by rw [h2 l hl e he, hF, h1 l hl e he]
  have c2 := (hc.keep k1).keep k2
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => Pairs d p s' ∧ s'.mem = s2.mem ∧ Keep2 s2 s' ∧ Keep [] s2 s')
    (wp_vvar fun s3 u3 => wp_vvar fun s4 u4 => WP.block_nil ⟨fun l hl => ?_, by rw [u4.mem, u3.mem], (kupd u3 (.inl rfl)).trans (kupd u4 (.inl rfl)),
      fun r _ => by rw [u4.gpr, u3.gpr], by rw [u4.rd, u3.rd], by rw [u4.wr, u3.wr]⟩) fun s3 ⟨h3, m3, k3, g3⟩ => ?_
  · have q := pair_ok (List.mem_cons_of_mem _ hd) (a := s2.lane .xmm0 l) fun e he => by rw [h2 l hl e he]; exact hlt _ (by omega_using [hl, he])
    rw [h2 l hl 0 (by decide), h2 l hl 1 (by decide), h2 l hl 2 (by decide), h2 l hl 3 (by decide)] at q
    rw [u4.val l hl, u3.other _ (pairC_ne d).1 l hl, u3.val l hl, c2.a l hl, c2.b l hl]
    exact q
  have k : Keep [] s s3 := ⟨fun r h => by rw [g3.1 r h, g2, g1.1 r h], by rw [g3.2.1, r2, g1.2.1], by rw [g3.2.2, w2, g1.2.2]⟩
  have hm : s3.mem = s.mem := by rw [m3, m2, m1]
  have k03 := (k1.trans k2).trans k3
  have c3 := c2.keep k3
  have ho : ∀ u n, u + n ≤ d → InRegions s3.wr (s3.gpr .r8 + BitVec.ofNat 64 u) n := fun u n h => by rw [k.2.2, k.gpr (by decide)]; exact hout u n h
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => (Written s3.mem s'.mem (s3.gpr .r8) d (bytesOf (num d p 0 + 2 ^ (4 * d) * num d p 1)) ∧ Keep2 s3 s') ∧
      Keep [.rax, .r10, .r11] s3 s') ?_ fun s4 ⟨⟨w4, k4⟩, g4⟩ => ?_
  · split
    · rename_i h; exact packLo_ok hd h hp h3 ho
    · rename_i h; exact packHi_ok ((by decide : ∀ d ∈ Ps, ¬ d ≤ 13 → d = 18 ∨ d = 20 ∨ d = 26) d hd h) hp h3 c3.z ho
  refine WP.mono (tail_ok hd20) fun s5 ⟨⟨di, r8, cx, z, m5, k5⟩, g5⟩ => ?_
  have k45 := (k.trans g4)
  have k05 := (k03.trans k4).trans k5
  refine ⟨⟨?_, by rw [di, k45.gpr (by decide)], by rw [r8, k45.gpr (by decide)], by rw [cx, k45.gpr (by decide)], by rw [z, k45.gpr (by decide)], hc.keep k05, hJ _ _ k05 hj⟩,
    (k45.trans g5).mono (by decide)⟩
  rw [hm, k.gpr (by decide), ← m5] at w4
  rw [digits8 d V]
  exact w4

/-! ### The constants -/

theorem cst_ok {pre : List Instr} {J : State → Prop} (hp : UnpackY.PreY pre J) (hJ : ∀ s s', Keep2 s s' → J s → J s') {d : Nat} (hd : d ∈ Ps) (s : State) :
    WP isa (.block (packCst d ++ (pre ++ ([.mov32 .rcx (.imm 32)] : List Instr)))) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / 8) ∧ s'.mem = s.mem ∧ PC d s' ∧ J s') ∧ Keep [.rax, .rcx] s s' := by
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => PC d s' ∧ s'.mem = s.mem ∧ Keep [.rax] s s') ?_ fun s1 ⟨c1, m1, k1⟩ => ?_
  · have e1 : ∀ d ∈ Ps, XShiftOp.eval .psrlq (UnpackY.dup (BitVec.ofNat 32 (32 - d))) 32 = cA d := by decide
    unfold packCst
    refine yconst_ok' _ _ fun s1 a1 o1 g1 m1 r1 w1 => ?_
    refine wp_vshift fun s2 u2 => ?_
    have a2 : ∀ l < 2, s2.lane .xmm2 l = cA d := fun l hl => by rw [u2.val l hl, a1 l hl]; exact e1 d hd
    by_cases h : d = 18
    · rw [ite_eq_left h, List.append_assoc]
      refine yconst_ok' _ _ fun s3 a3 o3 g3 m3 r3 w3 => wp_vshift fun s4 u4 => wp_vblend fun s5 u5 => wp_vbin fun s6 u6 => WP.block_nil
        ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, by rw [u6.mem, u5.mem, u4.mem, m3, u2.mem, m1],
          fun r hr => ?_, by rw [u6.rd, u5.rd, u4.rd, r3, u2.rd, r1], by rw [u6.wr, u5.wr, u4.wr, w3, u2.wr, w1]⟩
      · rw [u6.other _ (by decide) l hl, u5.other _ (by decide) l hl, u4.other _ (by decide) l hl, o3 _ (by decide) l hl, a2 l hl]
      · rw [show pairC d = .xmm3 from ite_eq_left h, u6.other _ (by decide) l hl, u5.val l hl, u4.other .xmm2 (by decide) 0 (by decide), u4.other .xmm2 (by decide) 1 (by decide),
          o3 .xmm2 (by decide) 0 (by decide), o3 .xmm2 (by decide) 1 (by decide), a2 0 (by decide), a2 1 (by decide), u4.val 0 (by decide), u4.val 1 (by decide),
          a3 0 (by decide), a3 1 (by decide), h]
        split <;> decide
      · rw [u6.val l hl]; exact BitVec.xor_self
      · have hr : r ≠ .rax := by simpa using hr
        rw [u6.gpr, u5.gpr, u4.gpr, g3 r hr, u2.gpr, g1 r hr]
    · rw [ite_eq_right h]
      refine wp_vbin fun s3 u3 => WP.block_nil
        ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, by rw [u3.mem, u2.mem, m1],
          fun r hr => ?_, by rw [u3.rd, u2.rd, r1], by rw [u3.wr, u2.wr, w1]⟩
      · rw [u3.other _ (by decide) l hl, a2 l hl]
      · rw [show pairC d = .xmm2 from ite_eq_right h, u3.other _ (by decide) l hl, a2 l hl, cB, show sh d = 0 by rw [sh, ite_eq_right h, ite_eq_right (by rintro rfl; exact absurd hd (by decide))], Nat.sub_zero]
      · rw [u3.val l hl]; exact BitVec.xor_self
      · rw [u3.gpr, u2.gpr, g1 r (by simpa using hr)]
  · rw [WP.block_append_iff]
    refine WP.mono (hp s1) fun s5 ⟨j5, o5, m5, k5⟩ => wp_mov32i fun s7 u7 => WP.block_nil
      ⟨⟨u7.gpr, by rw [u7.mem, m5, m1], ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, hJ _ _ (fun r _ _ l _ => u7.lane r l) j5⟩,
      fun r hr => ?_, by rw [u7.rd, k5.2.1, k1.2.1], by rw [u7.wr, k5.2.2, k1.2.2]⟩
    · rw [u7.lane, o5 _ (by decide) (by decide) l hl, c1.a l hl]
    · rw [u7.lane, o5 _ (by unfold pairC; split <;> decide) (by unfold pairC; split <;> decide) l hl, c1.b l hl]
    · rw [u7.lane, o5 _ (by decide) (by decide) l hl, c1.z l hl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u7.other _ hr.2, k5.gpr (by simpa using hr.1), k1.gpr (by simpa using hr.1)]

theorem shape : ∀ d ∈ Ps, Shape d 8 d := fun d hd => by
  simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩

/-! ### The functions -/

theorem same_trans {a b c : State} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem sbp_wp {s₀ : State} (hp : simpleBitPackK.pre s₀) :
    WP isa simpleBitPackAvx2 s₀ fun s' =>
      simpleBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rdx, (s₀.gpr .rcx).toNat⟩] s₀.mem s'.mem := by
  have hb := hp.2.2.2.2.2.1
  simp only [simpleBitPackBounds, t1Max, List.mem_cons, List.not_mem_nil, or_false] at hb
  unfold simpleBitPackAvx2
  refine WP.seq (WP.mono (sbpPro_ok s₀) fun s₁ ⟨⟨si₁, r8₁, m₁⟩, k₁⟩ => ?_)
  obtain go : ∀ {B : Nat} (d : Nat), dArg s₀ .rsi = B → d ∈ Ps ∧ bitlen B = d → ∀ {s : State}, Same s₁ s →
      WP isa (packVecsY [] [] d) s fun s' =>
        simpleBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rdx, (s₀.gpr .rcx).toNat⟩] s₀.mem s'.mem := fun d hB ⟨hd, hl⟩ s ⟨g, m, rd, wr⟩ =>
    sbp_loop hp (vec_group (W := BitVec.ofNat 32) (J := fun _ => True) (fun s _ => WP.block_nil ⟨fun l _ e _ => by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩)
        (fun _ _ _ h => h) (fun w => by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hd)
      (cst_ok (fun s => WP.block_nil ⟨trivial, fun _ _ _ _ _ => rfl, rfl, Keep.refl _ _⟩) (fun _ _ _ h => h) hd) (shape d hd) (by rw [hB, hl]) s
      (by rw [g, k₁.gpr (by decide)]) (by rw [g, r8₁]) (by rw [rd, k₁.2.1]) (by rw [wr, k₁.2.2]) (by rw [m, m₁])
  refine WP.seq (WP.mono (Q := fun s' : State => simpleBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rdx, (s₀.gpr .rcx).toNat⟩] s₀.mem s'.mem) ?_
    fun s₃ ⟨hP, hF⟩ => wp_vzu fun s₄ _ m₄ _ _ => WP.block_nil ⟨by simp only [simpleBitPackK, m₄]; exact hP, by rw [m₄]; exact hF⟩)
  have sx : ∀ {s : State}, Same s₁ s → dArg s .rsi = dArg s₀ .rsi := fun h => by unfold dArg; rw [h.1]; exact si₁
  refine sel_ok .rsi 15 _ _ s₁ (fun s₂ e₂ h => ?_) fun s₂ e₂ h => ?_
  · exact go (B := 15) 4 (by rw [← si₁, lo_of_eq h]) (by decide) e₂
  have n1 : dArg s₀ .rsi ≠ 15 := by rw [← si₁]; exact lo_ne h
  refine sel_ok .rsi 43 _ _ s₂ (fun s₃ e₃ h => ?_) fun s₃ e₃ h => ?_
  · exact go (B := 43) 6 (by rw [← sx e₂, lo_of_eq h]) (by decide) (same_trans e₂ e₃)
  · have n2 : dArg s₀ .rsi ≠ 43 := by rw [← sx e₂]; exact lo_ne h
    exact go (B := 1023) 10 (hb.resolve_right (by rintro (h | h); exacts [n2 h, n1 h])) (by decide) (same_trans e₂ e₃)

theorem bp_wp {s₀ : State} (hp : bitPackK.pre s₀) :
    WP isa bitPackAvx2 s₀ fun s' =>
      bitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rcx, (s₀.gpr .r8).toNat⟩] s₀.mem s'.mem := by
  obtain cases := mem_bitPackParams hp.2.2.2.2.2.1
  unfold bitPackAvx2
  refine WP.seq (WP.mono (bpPro_ok s₀) fun s₁ ⟨⟨dx₁, r8₁, m₁⟩, k₁⟩ => ?_)
  obtain go : ∀ {B : Nat} (d A : Nat), dArg s₀ .rdx = B → (dArg s₀ .rdx = B → dArg s₀ .rsi = A) → d ∈ Ps ∧ B ≤ 2 ^ 19 ∧ bitlen (A + B) = d →
      ∀ {s : State}, Same s₁ s → WP isa (packVecsY (buCst B) buFinY d) s fun s' =>
        bitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rcx, (s₀.gpr .r8).toNat⟩] s₀.mem s'.mem := fun {B} d A hB hA ⟨hd, h19, hl⟩ s ⟨g, m, rd, wr⟩ =>
    bp_loop hp subModV_ok (vec_group (UnpackY.buFinY_ok B) UnpackY.BuC.keep (fun w => by rw [UnpackY.word, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hd)
      (cst_ok (UnpackY.buCst_ok B) UnpackY.BuC.keep hd) (shape d hd) hB h19 (by rw [hA hB, hl]) s
      (by rw [g, k₁.gpr (by decide)]) (by rw [g, r8₁]) (by rw [rd, k₁.2.1]) (by rw [wr, k₁.2.2]) (by rw [m, m₁])
  refine WP.seq (WP.mono (Q := fun s' : State => bitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rcx, (s₀.gpr .r8).toNat⟩] s₀.mem s'.mem) ?_
    fun s₃ ⟨hP, hF⟩ => wp_vzu fun s₄ _ m₄ _ _ => WP.block_nil ⟨by simp only [bitPackK, m₄]; exact hP, by rw [m₄]; exact hF⟩)
  have dx : ∀ {s : State}, Same s₁ s → dArg s .rdx = dArg s₀ .rdx := fun h => by unfold dArg; rw [h.1]; exact dx₁
  refine sel_ok .rdx 131072 _ _ s₁ (fun s₂ e₂ h => ?_) fun s₂ e₂ h => ?_
  · exact go 18 131071 (by rw [← dx₁, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) e₂
  have n1 : dArg s₀ .rdx ≠ 131072 := by rw [← dx₁]; exact lo_ne h
  refine sel_ok .rdx 524288 _ _ s₂ (fun s₃ e₃ h => ?_) fun s₃ e₃ h => ?_
  · exact go 20 524287 (by rw [← dx e₂, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (same_trans e₂ e₃)
  have n2 : dArg s₀ .rdx ≠ 524288 := by rw [← dx e₂]; exact lo_ne h
  replace e₃ := same_trans e₂ e₃
  refine sel_ok .rdx 4096 _ _ s₃ (fun s₄ e₄ h => ?_) fun s₄ e₄ h => ?_
  · exact go 13 4095 (by rw [← dx e₃, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (same_trans e₃ e₄)
  have n3 : dArg s₀ .rdx ≠ 4096 := by rw [← dx e₃]; exact lo_ne h
  replace e₄ := same_trans e₃ e₄
  refine sel_ok .rdx 4 _ _ s₄ (fun s₅ e₅ h => ?_) fun s₅ e₅ h => ?_
  · exact go 4 4 (by rw [← dx e₄, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (same_trans e₄ e₅)
  · have n4 : dArg s₀ .rdx ≠ 4 := by rw [← dx e₄]; exact lo_ne h
    exact go (B := 2) 3 2 (by omega_using [cases, n1, n2, n3, n4]) (fun e => by omega_using [cases, e]) (by decide) (same_trans e₄ e₅)

theorem sbp_correct (s : State) (hs : simpleBitPackK.pre s) :
    ∃ t s', Exec isa simpleBitPackAvx2 s t s' ∧ abiPreserved s s' ∧ simpleBitPackK.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := simpleBitPackAvx2) [.rax, .rcx, .rsi, .rdi, .r8, .r10, .r11] (sbp_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.2.1)), hb⟩

theorem sbp_ct : ConstantTime isa simpleBitPackK.pre simpleBitPackK.pub simpleBitPackAvx2 :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rdx, .rcx, .rsp] [.rsi])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
      fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hp.2.2.2.2)
    (by taint_decide)

theorem sbp_verified : Verified X86_64.target simpleBitPackAvx2 (simpleBitPackContract X86_64.abi) :=
  Verified.of_correct sbp_correct sbp_ct simpleBitPack_implies

theorem bp_correct (s : State) (hs : bitPackK.pre s) :
    ∃ t s', Exec isa bitPackAvx2 s t s' ∧ abiPreserved s s' ∧ bitPackK.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := bitPackAvx2) [.rax, .rcx, .rdx, .rdi, .r8, .r10, .r11] (bp_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.2.1)), hb⟩

theorem bp_ct : ConstantTime isa bitPackK.pre bitPackK.pub bitPackAvx2 :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rcx, .r8, .rsp] [.rsi, .rdx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [hp.2.2.2.2.1, hp.2.2.2.2.2])
    (by taint_decide)

theorem bp_verified : Verified X86_64.target bitPackAvx2 (bitPackContract X86_64.abi) :=
  Verified.of_correct bp_correct bp_ct bitPack_implies

end VG.Proof.MlDsa.X86_64.Pack.PackY
