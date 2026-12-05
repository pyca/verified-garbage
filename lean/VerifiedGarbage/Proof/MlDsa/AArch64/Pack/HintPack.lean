module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Hint
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Contracts
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
public import VerifiedGarbage.Proof.MlDsa.Pack.HintGroups
public import VerifiedGarbage.Proof.MlKem.AArch64.MemTaint
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlDsa.Pack.HintMem
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.W1
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Loop
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Hint
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
meta import VerifiedGarbage.Proof.MlKem.AArch64.MemTaint
meta import VerifiedGarbage.Proof.MlKem.AArch64.Vec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# ML-DSA on AArch64: `vg_mldsa_hint_bit_pack`

The code finds the 1s of 16 coefficients with a mask (`mask_bit`), and
stores their positions one by one: what `y` holds after each is the state of
the fold form of `HintBitPack` (`Pack/HintGroups.lean`).

Constant time but for the hint: once `y` is zeroed, the two runs agree on
all the memory the function may access (the hint, which the contract lets
it leak, and `y`), and `memTaintV` proves the rest.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Pack

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Pack
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.AArch64 (Only Keep wp_add wp_sub wp_lsr wp_ldrw wp_strb wp_addImm wp_subImm wp_movz wp_mov
  wp_nil eval_nonzero ne_zero_iff toNat_readW32 toNat_ofNat_lt toNat_imm setWidth8_of_toNat ptr_add ptr_zero
  count_loop abi_of agree_of)
open VG.Proof.MlKem (bytesAt_writeW8 bytesAt_getD bytesAt_eq bytesAt_length)
open VG.Proof.MlDsa.Pack

/-- `vg_mldsa_hint_bit_pack(h = x0, hlen = x1, omega = w2, y = x3, len = x4)`. -/
def hintBitPackK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .x0, (s.gpr .x1).toNat * 4⟩] ∧ s.wr = [⟨s.gpr .x3, (s.gpr .x4).toNat⟩] ∧
    Region.Disjoint ⟨s.gpr .x0, (s.gpr .x1).toNat * 4⟩ ⟨s.gpr .x3, (s.gpr .x4).toNat⟩ ∧
    (wArg s .x2, (s.gpr .x4).toNat - wArg s .x2) ∈ hintParams ∧ wArg s .x2 ≤ (s.gpr .x4).toNat ∧
    (s.gpr .x1).toNat = 256 * ((s.gpr .x4).toNat - wArg s .x2) ∧
    hintOnes (hintAt s.mem (s.gpr .x0) ((s.gpr .x4).toNat - wArg s .x2)) ≤ wArg s .x2
  post s s' := bytesAt s'.mem (s.gpr .x3) (s.gpr .x4).toNat =
    hintBitPack (wArg s .x2) ((s.gpr .x4).toNat - wArg s .x2)
      (hintAt s.mem (s.gpr .x0) ((s.gpr .x4).toNat - wArg s .x2))
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧
    s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp ∧
    (List.range (s₁.gpr .x1).toNat).map (fun i => (coeffAt s₁.mem (s₁.gpr .x0) i).toNat) =
      (List.range (s₂.gpr .x1).toNat).map (fun i => (coeffAt s₂.mem (s₂.gpr .x0) i).toNat)

/-- `x + 1`, of a number. -/
theorem ofNat_succ64 (x : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 1 = BitVec.ofNat 64 (x + 1) := by
  rw [BitVec.ofNat_add_ofNat]

/-- `k = hlen / 256` and `ω = len - k`, from the lengths. -/
theorem lsr8_toNat (x : BitVec 64) : (x >>> 8).toNat = x.toNat / 256 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

section
variable {s₀ : State} (hp : hintBitPackK.pre s₀)

/-- The arguments. -/
abbrev hω (s₀ : State) : Nat := wArg s₀ .x2
abbrev hk (s₀ : State) : Nat := (s₀.gpr .x4).toNat - wArg s₀ .x2
abbrev hLen (s₀ : State) : Nat := (s₀.gpr .x4).toNat
abbrev hH (s₀ : State) : List (Vector Bool n) := hintAt s₀.mem (s₀.gpr .x0) (hk s₀)
abbrev hR (s₀ : State) : Region := ⟨s₀.gpr .x0, (s₀.gpr .x1).toNat * 4⟩
abbrev yR (s₀ : State) : Region := ⟨s₀.gpr .x3, hLen s₀⟩

include hp in
theorem hp_facts : 4 ≤ hk s₀ ∧ hk s₀ ≤ 8 ∧ hω s₀ ≤ 80 ∧ hω s₀ + hk s₀ = hLen s₀ ∧
    (s₀.gpr .x1).toNat = 256 * hk s₀ := by
  have := mem_hintParams hp.2.2.2.1
  have := hp.2.2.2.2.1
  have := hp.2.2.2.2.2.1
  simp only [hk, hω, hLen] at *
  omega_arith

include hp in
theorem hok : HOk (hω s₀) (hk s₀) (hH s₀) := by
  obtain ⟨hk4, hk8, hω80, hsum, -⟩ := hp_facts hp
  refine ⟨hintAt_length _ _ _, hp.2.2.2.2.2.2, hk4, hk8, ?_, hω80⟩
  have h := hp.2.2.2.1
  simp only [hintParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [hk, hω]
  omega_using [h]

/-! ## Zeroing `y` -/

theorem hbpZero_run (s : State) {a b : Addr} (ha : s.gpr .x3 = a) (hb : s.gpr .x3 + s.gpr .x4 - BitVec.ofNat 64 48 = b)
    (hA : ∀ d, d ≤ 32 → InRegions s.wr (a + BitVec.ofNat 64 d) 16)
    (hB : ∀ d, d ≤ 32 → InRegions s.wr (b + BitVec.ofNat 64 d) 16) :
    WP isa hbpZero s fun s' => (s'.gpr .x2 = b ∧
      s'.mem = (((((s.mem.writeW (a + BitVec.ofNat 64 0) (0 : BitVec 128)).writeW (a + BitVec.ofNat 64 16)
        (0 : BitVec 128)).writeW (a + BitVec.ofNat 64 32) (0 : BitVec 128)).writeW (b + BitVec.ofNat 64 0)
        (0 : BitVec 128)).writeW (b + BitVec.ofNat 64 16) (0 : BitVec 128)).writeW (b + BitVec.ofNat 64 32)
        (0 : BitVec 128)) ∧ Keep [.x2] s s' := by
  refine Arith.WP.keep _ ?_ (by decide)
  have h0 : InRegions s.wr a 16 := by simpa using hA 0 (by decide)
  have h1 : InRegions s.wr (a + 16) 16 := hA 16 (by decide)
  have h2 := hA 32 (by decide)
  have g0 : InRegions s.wr b 16 := by simpa using hB 0 (by decide)
  have g1 : InRegions s.wr (b + 16) 16 := hB 16 (by decide)
  have g2 := hB 32 (by decide)
  rw [ha] at hb
  unfold hbpZero
  arun [reduceExec, reduceVOpEval, addr, State.store, RegUpd.v_setV, RegUpd.v_write, RegUpd.gpr_setV, RegUpd.mem_setV,
    RegUpd.rd_setV, RegUpd.wr_setV, Option.bind_some, Option.map_some, ha, hb, h0, h1, h2, g0, g1, g2]
  rfl

/-- What `hbpZero` leaves. -/
def hbpZeroPost (s₀ s : State) : Prop :=
  (∀ t < hLen s₀, s.mem (s₀.gpr .x3 + BitVec.ofNat 64 t) = 0) ∧ Frame [yR s₀] s₀.mem s.mem ∧
    s.gpr .x2 = s₀.gpr .x3 + BitVec.ofNat 64 (hLen s₀ - 48) ∧ Keep [.x2] s₀ s

include hp in
theorem hbpZero_ok : WP isa hbpZero s₀ (hbpZeroPost s₀) := by
  have ho := hok hp
  obtain ⟨-, -, -, hsum, -⟩ := hp_facts hp
  have hL1 := ho.lo; have hk8 := ho.k8; have hω80 := ho.hi
  have e4 : hLen s₀ = (s₀.gpr .x4).toNat := rfl
  have hwr := hp.2.1
  have hb : s₀.gpr .x3 + s₀.gpr .x4 - BitVec.ofNat 64 48 = s₀.gpr .x3 + BitVec.ofNat 64 (hLen s₀ - 48) := by
    have e : s₀.gpr .x4 = BitVec.ofNat 64 (hLen s₀ - 48) + BitVec.ofNat 64 48 := by
      rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel (by omega_using [hL1, hsum]), e4, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hd : ∀ d, s₀.gpr .x3 + BitVec.ofNat 64 (hLen s₀ - 48) + BitVec.ofNat 64 d =
      s₀.gpr .x3 + BitVec.ofNat 64 (hLen s₀ - 48 + d) := fun d => ptr_add _ _ _
  have hin : ∀ d, d + 16 ≤ hLen s₀ → (yR s₀).Contains (s₀.gpr .x3 + BitVec.ofNat 64 d) 16 :=
    fun d hd => Offset.contains_base _ (by omega_using [hd]) (by omega_using [hd, hsum, hk8, hω80])
  refine WP.mono (hbpZero_run s₀ rfl hb
    (fun d h => by rw [hwr]; exact ⟨_, List.mem_singleton_self _, hin d (by omega_using [h, hL1, hsum])⟩)
    (fun d h => by
      rw [hwr, hd d]; exact ⟨_, List.mem_singleton_self _, hin _ (by omega_using [h, hL1, hsum])⟩))
    fun s₂ ⟨⟨x2, m₂⟩, k₂⟩ => ?_
  rw [hd 0, hd 16, hd 32] at m₂
  have hN : hLen s₀ < 2 ^ 64 := by omega_using [hsum, hk8, hω80]
  refine ⟨?_, ?_, x2, k₂⟩
  · have z := zero16 (m := s₀.mem) (y := s₀.gpr .x3) (N := hLen s₀) (d := 0) (p := fun _ => False) hN
      (by omega_using [hL1, hsum]) (fun _ _ h => h.elim)
    have z := zero16 (d := 16) hN (by omega_using [hL1, hsum]) z
    have z := zero16 (d := 32) hN (by omega_using [hL1, hsum]) z
    have z := zero16 (d := hLen s₀ - 48 + 0) hN (by omega_using [hL1, hsum]) z
    have z := zero16 (d := hLen s₀ - 48 + 16) hN (by omega_using [hL1, hsum]) z
    have z := zero16 (d := hLen s₀ - 48 + 32) hN (by omega_using [hL1, hsum]) z
    intro u hu
    rw [m₂]
    exact z u hu (by omega_using [hu, hL1, hsum, hk8, hω80])
  · rw [m₂]
    have w : ∀ {m : Mem}, Frame [yR s₀] s₀.mem m → ∀ d, d + 16 ≤ hLen s₀ →
        Frame [yR s₀] s₀.mem (m.writeW (s₀.gpr .x3 + BitVec.ofNat 64 d) (0 : BitVec 128)) :=
      fun hf d h => hf.writeW (List.mem_singleton_self _) _ (hin d h)
    have hL : 48 ≤ hLen s₀ := by omega_using [hL1, hsum]
    exact w (w (w (w (w (w (Frame.refl _ _) _ (by omega_using [hL])) _ (by omega_using [hL])) _ (by omega_using [hL]))
      _ (by omega_using [hL])) _ (by omega_using [hL])) _ (by omega_using [hL])

/-! ## The mask of a group -/

/-- All 1s in the words of `x` that are not 0. -/
abbrev nzV (x : BitVec 128) : BitVec 128 :=
  VArr.s4.map2 (fun w x y => if VCmpOp.hi.test x y then BitVec.allOnes w else 0) x 0

/-- The bytes of the 16 coefficients. -/
abbrev nzB (V : Nat → BitVec 128) : BitVec 128 :=
  VPermOp.eval .uzp1 .b16 (VPermOp.eval .uzp1 .b16 (nzV (V 0)) (nzV (V 1))) (VPermOp.eval .uzp1 .b16 (nzV (V 2)) (nzV (V 3)))

abbrev nzN (V : Nat → BitVec 128) : BitVec 128 :=
  VArr.h8.map2 (fun w x y => VShiftOp.eval .ushr 4 w x y) (nzB V) (nzB V)

/-- 4 bits for each of the 16 coefficients, as `hbpMask` computes them. -/
def maskV (V : Nat → BitVec 128) : BitVec 64 := (VPermOp.eval .uzp1 .b16 (nzN V) (nzN V)).extractLsb' (64 * 0) 64

theorem hbpMask_ok (s : State) {a : Addr} (ha : s.gpr .x0 = a)
    (h : ∀ t < 4, InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (16 * t)) 16) :
    WP isa (.block hbpMask) s fun s' =>
      (s'.gpr .x8 = maskV (fun t => s.mem.read (a + BitVec.ofNat 64 (16 * t)) 16) &&& s.gpr .x6 ∧ s'.mem = s.mem) ∧
        Keep [.x8] s s' := by
  have h0 : InRegions (s.rd ++ s.wr) a 16 := by simpa using h 0 (by decide)
  have h1 : InRegions (s.rd ++ s.wr) (a + 16) 16 := h 1 (by decide)
  have h2 : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 32) 16 := h 2 (by decide)
  have e3 : a + BitVec.ofNat 64 32 + 16 = a + BitVec.ofNat 64 48 := by rw [BitVec.add_assoc]; rfl
  have h3 : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 48) 16 := h 3 (by decide)
  refine Arith.WP.keep _ ?_ (by decide)
  unfold hbpMask
  generalize hV : (fun t => s.mem.read (a + BitVec.ofNat 64 (16 * t)) 16) = V
  have v0 : s.mem.read a 16 = V 0 := by rw [← hV]; exact congrArg (fun x => s.mem.read x 16) (ptr_zero a).symm
  have v1 : s.mem.read (a + 16) 16 = V 1 := by rw [← hV]; rfl
  have v2 : s.mem.read (a + BitVec.ofNat 64 32) 16 = V 2 := by rw [← hV]
  have v3 : s.mem.read (a + BitVec.ofNat 64 48) 16 = V 3 := by rw [← hV]
  arun [reduceExec, reduceVOpEval, addr, State.load, RegUpd.v_setV, RegUpd.v_write, RegUpd.gpr_setV, RegUpd.mem_setV,
    RegUpd.rd_setV, RegUpd.wr_setV, Option.bind_some, Option.map_some, ha, e3, h0, h1, h2, h3, v0, v1, v2, v3]
  rfl

private theorem bit_byte (x : BitVec 128) (r : Nat) : x.getLsbD r = (vbyte x (r / 8)).getLsbD (r % 8) := by
  rw [vbyte, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.div_add_mod]

/-- A bit of a coefficient's byte. -/
private theorem nzV_bit (x : BitVec 128) {e b : Nat} (he : e < 4) (hb : b < 8) :
    (vbyte (nzV x) (4 * e)).getLsbD b = decide (vword x e ≠ 0) := by
  have h : (vbyte (nzV x) (4 * e)).getLsbD b = (vword (nzV x) e).getLsbD b := by
    rw [vbyte, vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true hb,
      decide_eq_true (show b < 32 by omega_using [hb]), show 8 * (4 * e) = 32 * e by omega_arith]
  have hz : vword 0 e = 0 := BitVec.extractLsb'_zero ..
  rw [h, vword_map2 _ _ _ he, hz]
  by_cases h0 : vword x e = 0
  · rw [h0]; simp [VCmpOp.test]
  · have : (vword x e).toNat > (0 : BitVec 32).toNat :=
      Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq h)
    rw [VCmpOp.test, decide_eq_true this, ite_eq_left rfl, decide_eq_true h0, BitVec.getLsbD_allOnes,
      decide_eq_true (show b < 32 by omega_using [hb])]

private theorem nzB_bit (V : Nat → BitVec 128) {e b : Nat} (he : e < 16) (hb : b < 8) :
    (vbyte (nzB V) e).getLsbD b = decide (vword (V (e / 4)) (e % 4) ≠ 0) := by
  rw [Optimized.W1.uzp1_byte _ _ he]
  by_cases h8 : e < 8
  · rw [ite_eq_left h8, Optimized.W1.uzp1_byte _ _ (by omega_using [h8])]
    by_cases h4 : e < 4
    · rw [ite_eq_left (by omega_using [h4]), show 2 * (2 * e) = 4 * e by omega_arith, nzV_bit _ h4 hb,
        show e / 4 = 0 by omega_using [h4], show e % 4 = e by omega_using [h4]]
    · rw [ite_eq_right (by omega_using [h4]), show 2 * (2 * e - 8) = 4 * (e - 4) by omega_using [h4],
        nzV_bit _ (by omega_using [h4, h8]) hb, show e / 4 = 1 by omega_using [h4, h8], show e % 4 = e - 4 by omega_using [h4, h8]]
  · rw [ite_eq_right h8, Optimized.W1.uzp1_byte _ _ (by omega_using [h8, he])]
    by_cases h4 : e < 12
    · rw [ite_eq_left (by omega_using [h4]), show 2 * (2 * (e - 8)) = 4 * (e - 8) by omega_arith,
        nzV_bit _ (by omega_using [h4, h8]) hb, show e / 4 = 2 by omega_using [h4, h8], show e % 4 = e - 8 by omega_using [h4, h8]]
    · rw [ite_eq_right (by omega_using [h4]), show 2 * (2 * (e - 8) - 8) = 4 * (e - 12) by omega_using [h4],
        nzV_bit _ (by omega_using [h4, he]) hb, show e / 4 = 3 by omega_using [h4, he], show e % 4 = e - 12 by omega_using [h4, he]]

theorem maskV_bit (V : Nat → BitVec 128) {r : Nat} (hr : r < 64) :
    (maskV V).getLsbD r = decide (vword (V (r / 16)) (r / 4 % 4) ≠ 0) := by
  have e1 : (maskV V).getLsbD r = (vbyte (nzN V) (2 * (r / 8))).getLsbD (r % 8) := by
    rw [maskV, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and, Nat.mul_zero, Nat.zero_add,
      bit_byte, Optimized.W1.uzp1_byte _ _ (by omega_using [hr]), ite_eq_left (by omega_using [hr])]
  have e2 : (vbyte (nzN V) (2 * (r / 8))).getLsbD (r % 8) = (vhalf (nzN V) (r / 8)).getLsbD (r % 8) := by
    have h := Nat.mod_lt r (show 8 > 0 by decide)
    rw [vbyte, vhalf, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true h,
      decide_eq_true (show r % 8 < 16 by omega_using [h]), show 8 * (2 * (r / 8)) = 16 * (r / 8) by omega_arith]
  rw [e1, e2, Proof.MlKem.AArch64.Ntt16.vhalf_map2 _ _ _ (by omega_using [hr])]
  show ((vhalf (nzB V) (r / 8)) >>> 4).getLsbD (r % 8) = _
  rw [BitVec.getLsbD_ushiftRight, vhalf, BitVec.getLsbD_extractLsb', decide_eq_true (show 4 + r % 8 < 16 by omega_arith),
    Bool.true_and, bit_byte, show (16 * (r / 8) + (4 + r % 8)) / 8 = r / 4 by omega_arith,
    nzB_bit _ (by omega_using [hr]) (Nat.mod_lt _ (by decide)), Nat.div_div_eq_div_mul]

/-! ## The positions of a group -/

theorem hbpPos_run (s : State) (hout : InRegions s.wr (s.gpr .x5) 1) :
    WP isa (.block hbpPos) s fun s' => (s'.gpr .x8 = s.gpr .x8 - 1 &&& s.gpr .x8 ∧
      s'.gpr .x5 = s.gpr .x5 - (s.gpr .x8).reverse.clz >>> 6 + 1 ∧
      s'.mem = s.mem.writeW (s.gpr .x5) (((s.gpr .x8).reverse.clz >>> 2 + s.gpr .x7).setWidth 8)) ∧
      Keep [.x5, .x8, .x10, .x15] s s' := by
  refine Arith.WP.keep _ ?_ (by decide)
  unfold hbpPos
  arun [reduceExec, addr, State.store, hout, Option.bind_some]
  exact ⟨rfl, rfl, rfl⟩

/-- The lowest bit of `x`, as `rbit` and `clz` find it. -/
theorem clz_low {x : BitVec 64} {l : Nat} (hl : l < 64) (h1 : x.getLsbD l = true) (h0 : ∀ r < l, x.getLsbD r = false) :
    x.reverse.clz = BitVec.ofNat 64 l := by
  have hx : x ≠ 0#64 := fun h => by rw [h, BitVec.getLsbD_zero] at h1; cases h1
  rw [← BitVec.ctz_eq_reverse_clz]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hl])]
  rcases Nat.lt_trichotomy x.ctz.toNat l with h | h | h
  · have := BitVec.getLsbD_true_ctz_of_ne_zero hx
    rw [h0 _ h] at this; cases this
  · exact h
  · have := BitVec.getLsbD_false_of_lt_ctz h
    rw [h1] at this; cases this

/-- The index and `y`, at coefficient `j` of polynomial `i`. -/
structure YInv (s₀ : State) (i j : Nat) (s : State) : Prop where
  x5 : s.gpr .x5 = s₀.gpr .x3 + BitVec.ofNat 64 (hpT (hω s₀) (hk s₀) (hH s₀) i j).2
  y : YMem (hω s₀) (hk s₀) (hH s₀) (s₀.gpr .x3) i j s.mem
  frame : Frame [yR s₀] s₀.mem s.mem

include hp in
/-- The positions of the 1s of 16 coefficients. -/
theorem posLoop_ok {i j₀ : Nat} (hi : i < hk s₀) (hj : j₀ + 16 ≤ 256) {s : State}
    (hI : YInv s₀ i j₀ s) (hR : Rem (hH s₀) i j₀ 0 (s.gpr .x8)) (h7 : s.gpr .x7 = BitVec.ofNat 64 j₀) (hwr : s.wr = s₀.wr) :
    WP isa (.loop (.block hbpPos) (.nonzero .x .x8)) s fun s' => Keep [.x5, .x8, .x10, .x15] s s' ∧ YInv s₀ i (j₀ + 16) s' := by
  have ho := hok hp
  have hk4 := ho.k4; have hk8 := ho.k8; have hω80 := ho.hi
  have hsum := (hp_facts hp).2.2.2.1
  refine WP.loop (M := isa) (fun t s' => ∃ m, m < 16 ∧ t = 16 - m ∧ Keep [.x5, .x8, .x10, .x15] s s' ∧
    YInv s₀ i (j₀ + m) s' ∧ Rem (hH s₀) i j₀ m (s'.gpr .x8)) (fun t s₁ ⟨m, hm, ht, k₁, hI₁, hR₁⟩ => ?_) 16 s
    ⟨0, by decide, rfl, Keep.refl _ _, hI, hR⟩
  have hle : (hpT (hω s₀) (hk s₀) (hH s₀) i (j₀ + m)).2 < hLen s₀ := by
    have := ho.idx_le hi (show j₀ + m ≤ 256 by omega_using [hj, hm]); omega_using [this, hsum, hk4]
  have hin : (yR s₀).Contains (s₀.gpr .x3 + BitVec.ofNat 64 (hpT (hω s₀) (hk s₀) (hH s₀) i (j₀ + m)).2) 1 :=
    Offset.contains_base _ (by omega_using [hle]) (by omega_using [hle, hsum, hk8, hω80])
  refine WP.mono (hbpPos_run s₁ (by rw [k₁.wr, hwr, hp.2.1, hI₁.x5]; exact ⟨_, List.mem_singleton_self _, hin⟩))
    fun s₂ ⟨⟨x8, x5, mem⟩, k₂⟩ => ?_
  rw [hI₁.x5] at mem
  obtain ⟨m', h1, h2, hz, hY, hR', hidx⟩ := ho.pos hi hj hm hI₁.y hR₁ mem fun c hc b1 b0 => by
    rw [clz_low (by omega_using [hc]) b1 b0, k₁.gpr _ (by decide), h7]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_using [hc, hj]
  have hx5 : s₂.gpr .x5 = s₀.gpr .x3 + BitVec.ofNat 64 (hpT (hω s₀) (hk s₀) (hH s₀) i (j₀ + m')).2 := by
    rw [x5, hI₁.x5, hidx]
    by_cases hx : s₁.gpr .x8 = 0#64
    · rw [ite_eq_left hx, hx, show (0#64 : BitVec 64).reverse.clz >>> 6 = 1 by decide +kernel, BitVec.sub_add_cancel]; rfl
    · rw [ite_eq_right hx, ← ptr_add]
      have : (s₁.gpr .x8).reverse.clz >>> 6 = 0#64 := by
        rw [← BitVec.ctz_eq_reverse_clz]
        apply BitVec.eq_of_toNat_eq
        have h : (s₁.gpr .x8).ctz.toNat < 64 := (BitVec.ctz_lt_iff_ne_zero.mpr hx)
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt h
      rw [this, BitVec.sub_zero]; rfl
  have hY' : YInv s₀ i (j₀ + m') s₂ := ⟨hx5, hY, by rw [mem]; exact hI₁.frame.writeW (List.mem_singleton_self _) _ hin⟩
  have hc : isa.eval (.nonzero .x .x8) s₂ = some (!decide (m' = 16)) := by
    rw [eval_nonzero, x8]
    by_cases e : m' = 16
    · rw [hz.mpr e, decide_eq_true e]; rfl
    · rw [decide_eq_false e]; exact congrArg some (bne_iff_ne.mpr fun h => e (hz.mp h))
  by_cases e : m' = 16
  · subst e
    exact .inl ⟨by rw [hc]; rfl, (k₁.trans k₂).mono, hY'⟩
  · exact .inr ⟨by rw [hc, decide_eq_false e]; rfl, 16 - m', by omega_using [h1, h2, ht, e], m', by omega_using [h2, e], rfl,
      (k₁.trans k₂).mono, hY', by rw [x8]; exact hR'⟩

/-! ## A group -/

/-- The constant of `hbpMask`. -/
abbrev nibs : BitVec 64 := 0x1111111111111111

theorem nibs_bit : ∀ r < 64, nibs.getLsbD r = decide (r % 4 = 0) := by decide

/-- At group `g` of polynomial `i`, which began at `s₁`. -/
structure GInv (s₀ s₁ : State) (i g : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = s₀.gpr .x0 + BitVec.ofNat 64 (4 * (256 * i + 16 * g))
  x7 : s.gpr .x7 = BitVec.ofNat 64 (16 * g)
  keep : Keep [.x0, .x5, .x7, .x8, .x10, .x15] s₁ s
  y : YInv s₀ i (16 * g) s

theorem hbpGroupEnd_run (s : State) :
    WP isa (.block [.addImm .x .x0 .x0 64, .addImm .x .x7 .x7 16, .subImm .x .x10 .x7 256]) s fun s' =>
      (s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 64 ∧ s'.gpr .x7 = s.gpr .x7 + BitVec.ofNat 64 16 ∧
        s'.gpr .x10 = s.gpr .x7 + BitVec.ofNat 64 16 - BitVec.ofNat 64 256 ∧ s'.mem = s.mem) ∧ Keep [.x0, .x7, .x10] s s' := by
  refine Arith.WP.keep _ ?_ (by decide)
  arun

include hp in
theorem group_ok {i g : Nat} (hi : i < hk s₀) (hg : g < 16) {s₁ s : State} (h6 : s₁.gpr .x6 = nibs) (hrd : s₁.rd = s₀.rd)
    (hwr : s₁.wr = s₀.wr) (hI : GInv s₀ s₁ i g s) :
    WP isa hbpGroup s fun s' => GInv s₀ s₁ i (g + 1) s' ∧ ((s'.gpr .x10).toNat ≠ 0 ↔ g + 1 ≠ 16) := by
  obtain ⟨hk4, hk8, hω80, hsum, hr1⟩ := hp_facts hp
  have ⟨hprd, hpwr, hsep, _⟩ := hp
  unfold hbpGroup
  refine WP.seq (WP.mono (hbpMask_ok s hI.x0 fun t ht => by
    rw [hI.keep.rd, hI.keep.wr, hrd, hwr, hprd, ptr_add]
    exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
      Offset.contains_base _ (by omega_using [hr1, hi, hg, ht]) (by omega_using [hk8, hi, hg, ht])⟩)
    fun s₂ ⟨⟨x8, m₂⟩, k₂⟩ => ?_)
  have hR : Rem (hH s₀) i (16 * g) 0 (s₂.gpr .x8) := fun r hr => by
    rw [x8, BitVec.getLsbD_and, maskV_bit _ hr, hI.keep.gpr _ (by decide), h6, nibs_bit r hr, Bool.and_comm,
      decide_eq_true (Nat.zero_le _), Bool.true_and]
    congr 1
    rw [vword_read16 _ _ (Nat.mod_lt _ (by decide)), ptr_add, ptr_add, hbit, hintAt_get hi (show 16 * g + r / 4 < n by
      rw [n_eq]; omega_using [hg, hr])]
    rw [show 4 * (256 * i + 16 * g) + (16 * (r / 16) + 4 * (r / 4 % 4)) = 4 * (256 * i + (16 * g + r / 4)) by omega_arith]
    have hw : s.mem.readW (s₀.gpr .x0 + BitVec.ofNat 64 (4 * (256 * i + (16 * g + r / 4)))) 32 =
        coeffAt s₀.mem (s₀.gpr .x0) (256 * i + (16 * g + r / 4)) :=
      hI.y.frame.readW (r := hR s₀)
        (Offset.contains_base _ (by omega_using [hr1, hi, hg, hr]) (by omega_using [hk8, hi, hg, hr]))
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hsep) (by decide)
    rw [← hw]
  refine WP.seq (WP.mono (posLoop_ok hp hi (j₀ := 16 * g) (by omega_using [hg])
    ⟨by rw [k₂.gpr _ (by decide)]; exact hI.y.x5, by rw [m₂]; exact hI.y.y, by rw [m₂]; exact hI.y.frame⟩
    hR (by rw [k₂.gpr _ (by decide), hI.x7]) (by rw [k₂.wr, hI.keep.wr, hwr])) fun s₃ ⟨k₃, hY⟩ => ?_)
  refine WP.mono (hbpGroupEnd_run s₃) fun s₄ ⟨⟨x0, x7, x10, m₄⟩, k₄⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [x0, k₃.gpr _ (by decide), k₂.gpr _ (by decide), hI.x0, ptr_add]
    rw [show 4 * (256 * i + 16 * g) + 64 = 4 * (256 * i + 16 * (g + 1)) by omega_arith]
  · rw [x7, k₃.gpr _ (by decide), k₂.gpr _ (by decide), hI.x7, BitVec.ofNat_add_ofNat]; rfl
  · exact (((hI.keep.trans k₂).trans k₃).trans k₄).mono
  · rw [k₄.gpr _ (by decide)]; exact hY.x5
  · rw [m₄]; exact hY.y
  · rw [m₄]; exact hY.frame
  · rw [x10, k₃.gpr _ (by decide), k₂.gpr _ (by decide), hI.x7]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using [hg]

/-! ## A polynomial -/

theorem hbpPolyEnd_run (s : State) :
    WP isa (.block [.sub .x .x10 .x5 .x3, .extr .x .x9 .x10 .x9 8, .subImm .x .x12 .x12 1]) s fun s' =>
      (s'.gpr .x9 = ((s.gpr .x5 - s.gpr .x3) ++ s.gpr .x9).extractLsb' 8 64 ∧ s'.gpr .x12 = s.gpr .x12 - BitVec.ofNat 64 1 ∧
        s'.mem = s.mem) ∧ Keep [.x9, .x10, .x12] s s' := by
  refine Arith.WP.keep _ ?_ (by decide)
  arun [reduceExec]

theorem extr_byte {x v : BitVec 64} {b : Nat} (hb : b < 8) :
    ((x ++ v).extractLsb' 8 64).extractLsb' (8 * b) 8 = if b < 7 then v.extractLsb' (8 * (b + 1)) 8 else x.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true hr, decide_eq_true (show 8 * b + r < 64 by omega_using [hb, hr]),
    BitVec.getLsbD_append, Bool.true_and, Bool.true_and]
  by_cases h : b < 7
  · rw [ite_eq_left (by omega_using [h, hr]), ite_eq_left h, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
    congr 1; omega_using []
  · rw [ite_eq_right (by omega_using [h]), ite_eq_right h, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
    congr 1; omega_using [h, hb]

/-- Before polynomial `i`, since `s₁`. -/
structure HPInv (s₀ s₁ : State) (i : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = s₀.gpr .x0 + BitVec.ofNat 64 (4 * (256 * i))
  x9 : CN (hω s₀) (hk s₀) (hH s₀) i (s.gpr .x9)
  x12 : (s.gpr .x12).toNat = hk s₀ - i
  keep : Keep [.x0, .x5, .x7, .x8, .x9, .x10, .x12, .x15] s₁ s
  y : YInv s₀ i 0 s

include hp in
theorem poly_ok {i : Nat} (hi : i < hk s₀) {s₁ s : State} (h6 : s₁.gpr .x6 = nibs) (h3 : s₁.gpr .x3 = s₀.gpr .x3) (hrd : s₁.rd = s₀.rd)
    (hwr : s₁.wr = s₀.wr) (hP : HPInv s₀ s₁ i s) :
    WP isa hbpPoly s fun s' => HPInv s₀ s₁ (i + 1) s' ∧ ((s'.gpr .x12).toNat ≠ 0 ↔ i + 1 ≠ hk s₀) := by
  have ho := hok hp
  have hk8 := ho.k8; have hω80 := ho.hi
  unfold hbpPoly
  refine WP.seq (wp_movz fun s₂ o₂ e₂ => wp_nil ?_)
  refine WP.seq (WP.mono (count_loop (n := 16) (by decide) (GInv s₀ s₂ i)
    (fun g hg s hI => group_ok hp hi hg (by rw [o₂.get .x6, hP.keep.gpr _ (by decide), h6]) (by rw [o₂.rd, hP.keep.rd, hrd])
      (by rw [o₂.wr, hP.keep.wr, hwr]) hI) (s := s₂) ⟨by rw [o₂.get .x0, hP.x0]; rfl, by rw [e₂]; rfl, Keep.refl _ _,
      by rw [o₂.get .x5]; exact hP.y.x5, by rw [o₂.mem]; exact hP.y.y, by rw [o₂.mem]; exact hP.y.frame⟩) fun s₃ hI => ?_)
  have k₃ := o₂.keep.trans hI.keep
  have hle := ho.idx_le hi (Nat.le_refl 256)
  have eS : (hpS (hω s₀) (hk s₀) (hH s₀) (i + 1)).2 = (hpT (hω s₀) (hk s₀) (hH s₀) i 256).2 := by rw [hpS_succ]
  refine WP.mono (hbpPolyEnd_run s₃) fun s₄ ⟨⟨x9, x12, m₄⟩, k₄⟩ => ?_
  have hx12 : (s₄.gpr .x12).toNat = hk s₀ - (i + 1) := by
    rw [x12, k₃.gpr _ (by decide)]; exact count_step hP.x12 hi
  refine ⟨⟨?_, ?_, hx12, ((hP.keep.trans k₃).trans k₄).mono, ?_, ?_, ?_⟩, by rw [hx12]; omega_using [hi]⟩
  · rw [k₄.gpr _ (by decide), hI.x0, show 256 * i + 16 * 16 = 256 * (i + 1) by omega_arith]
  · refine cn_step (by omega_using [hi, hk8]) hP.x9 fun _ b hb => ?_
    rw [x9, extr_byte hb, k₃.gpr _ (by decide)]
    congr 1
    rw [show s₃.gpr .x5 = s₀.gpr .x3 + BitVec.ofNat 64 (hpT (hω s₀) (hk s₀) (hH s₀) i 256).2 from hI.y.x5,
      k₃.gpr _ (by decide), hP.keep.gpr _ (by decide), h3, BitVec.add_comm, BitVec.add_sub_cancel, eS]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega_using []
  · rw [k₄.gpr _ (by decide), hpT_zero, eS]; exact hI.y.x5
  · rw [m₄]; exact ho.next hi hI.y.y
  · rw [m₄]; exact hI.y.frame

/-! ## The whole function -/

theorem hbpEnd_run (s : State) {a b : Addr} (ha : s.gpr .x5 = a) (hb : s.gpr .x2 + BitVec.ofNat 64 40 = b)
    (h1 : InRegions s.wr a 1) (h2 : InRegions s.wr b 8) (h3 : InRegions (s.rd ++ s.wr) b 8) :
    WP isa (.block hbpEnd) s fun s' =>
      s'.mem = (s.mem.writeW a (0 : Byte)).writeW b (s.gpr .x9 ||| (s.mem.writeW a (0 : Byte)).readW b 64) := by
  unfold hbpEnd
  arun [reduceExec, addr, State.store, State.load, Option.bind_some, Option.map_some, Size.bytes, ha, hb, h1, h2, h3]
  rfl

include hp in
theorem end_ok {s₁ s : State} (h2 : s₁.gpr .x2 = s₀.gpr .x3 + BitVec.ofNat 64 (hLen s₀ - 48)) (hwr : s₁.wr = s₀.wr) (hP : HPInv s₀ s₁ (hk s₀) s) : WP isa (.block hbpEnd) s fun s' => hintBitPackK.post s₀ s' := by
  have ho := hok hp
  have hk4 := ho.k4; have hk8 := ho.k8; have hω80 := ho.hi; have hL1 := ho.lo
  have hsum := (hp_facts hp).2.2.2.1
  have hle := ho.idxS_le (Nat.le_refl (hk s₀))
  have c1 : (yR s₀).Contains (s₀.gpr .x3 + BitVec.ofNat 64 (hpS (hω s₀) (hk s₀) (hH s₀) (hk s₀)).2) 1 :=
    Offset.contains_base _ (by omega_using [hle, hsum, hk4]) (by omega_using [hle, hω80])
  have c2 : (yR s₀).Contains (s₀.gpr .x3 + BitVec.ofNat 64 (hω s₀ + hk s₀ - 8)) 8 :=
    Offset.contains_base _ (by omega_using [hL1, hsum]) (by omega_using [hω80, hk8])
  refine WP.mono (hbpEnd_run s (a := s₀.gpr .x3 + BitVec.ofNat 64 (hpS (hω s₀) (hk s₀) (hH s₀) (hk s₀)).2)
    (b := s₀.gpr .x3 + BitVec.ofNat 64 (hω s₀ + hk s₀ - 8)) (by rw [hP.y.x5, hpT_zero]) (by
      rw [hP.keep.gpr _ (by decide), h2, ptr_add, show hLen s₀ - 48 + 40 = hω s₀ + hk s₀ - 8 by omega_using [hL1, hsum]])
    (by rw [hP.keep.wr, hwr, hp.2.1]; exact ⟨_, List.mem_singleton_self _, c1⟩)
    (by rw [hP.keep.wr, hwr, hp.2.1]; exact ⟨_, List.mem_singleton_self _, c2⟩)
    (by rw [hP.keep.wr, hP.keep.rd, hwr, hp.2.1]; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), c2⟩)) fun s' hm => ?_
  have := ho.fin hP.y.y hP.x9
  rw [← hm, hsum] at this
  exact this

theorem hbpPro_run (s : State) :
    WP isa (.block hbpPro) s fun s' => (s'.gpr .x12 = s.gpr .x1 >>> 8 ∧ s'.gpr .x5 = s.gpr .x3 ∧ s'.gpr .x9 = 0 ∧
      s'.gpr .x6 = nibs ∧ s'.mem = s.mem) ∧ Keep [.x5, .x6, .x9, .x12] s s' := by
  refine Arith.WP.keep _ ?_ (by decide)
  unfold hbpPro
  arun [reduceExec, Impl.MlKem.AArch64.mov]

include hp in
theorem hbpRest_ok {s : State} (hI : hbpZeroPost s₀ s) :
    WP isa (.seq (.block hbpPro) (.seq (.loop hbpPoly (.nonzero .x .x12)) (.block hbpEnd))) s fun s' => hintBitPackK.post s₀ s' := by
  obtain ⟨hk4, hk8, hω80, hsum, hr1⟩ := hp_facts hp
  obtain ⟨hz, hf, h2, hkp⟩ := hI
  refine WP.seq (WP.mono (hbpPro_run s) fun s₁ ⟨⟨x12, x5, x9, x6, m₁⟩, k₁⟩ => ?_)
  have h3 : s₁.gpr .x3 = s₀.gpr .x3 := by rw [k₁.gpr _ (by decide), hkp.gpr _ (by decide)]
  have hrd : s₁.rd = s₀.rd := by rw [k₁.rd, hkp.rd]
  have hwr : s₁.wr = s₀.wr := by rw [k₁.wr, hkp.wr]
  refine WP.seq (WP.mono (count_loop (n := hk s₀) (by omega_using [hk4]) (HPInv s₀ s₁)
    (fun i hi s hP => poly_ok hp hi x6 h3 hrd hwr hP) ⟨?_, ?_, ?_, Keep.refl _ _, ?_, ?_, ?_⟩) fun s₂ hP =>
      end_ok hp (by rw [k₁.gpr _ (by decide), h2]) hwr hP)
  · rw [k₁.gpr _ (by decide), hkp.gpr _ (by decide)]; exact (ptr_zero _).symm
  · rw [x9]; exact cn_zero
  · rw [x12, hkp.gpr _ (by decide), lsr8_toNat, hr1]; omega_using []
  · rw [x5, hkp.gpr _ (by decide)]; exact (ptr_zero _).symm
  · rw [m₁]
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun u _ hu => hz u (by omega_using [hu, hsum])⟩
  · rw [m₁]; exact hf

end

theorem hintBitPack_correct (s : State) (hs : hintBitPackK.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.AArch64.Pack.hintBitPack s t s' ∧ abiPreserved s s' ∧ hintBitPackK.post s s' := by
  obtain ⟨t, s', he, hb⟩ := WP.seq (c₁ := hbpZero) (WP.mono (hbpZero_ok hs) fun _ h => hbpRest_ok hs h)
  exact ⟨t, s', he, abi_of rfl (by decide +kernel) he, hb⟩

/-! ## Constant time -/

/-- The bytes of words that agree. -/
theorem bytes_of_words {m₁ m₂ : Mem} {p : Addr} {N : Nat}
    (h : (List.range N).map (fun i => (coeffAt m₁ p i).toNat) = (List.range N).map (fun i => (coeffAt m₂ p i).toNat))
    {a : Addr} (ha : (⟨p, N * 4⟩ : Region).Contains a 1) : m₁ a = m₂ a := by
  simp only [Region.Contains] at ha
  have hw : ∀ i < N, coeffAt m₁ p i = coeffAt m₂ p i := fun i hi =>
    BitVec.eq_of_toNat_eq (List.map_inj_left.mp h i (List.mem_range.mpr hi))
  have hi : (a - p).toNat / 4 < N := by omega_using [ha]
  have ht : (a - p).toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have ea : a = coeffAddr p ((a - p).toNat / 4) + BitVec.ofNat 64 ((a - p).toNat % 4) := by
    rw [coeffAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [ea, Mem.readW_byte m₁ (coeffAddr p _) ht, Mem.readW_byte m₂ (coeffAddr p _) ht, ← coeffAt_eq, ← coeffAt_eq,
    hw _ hi]

namespace VTaint

/-- A step of `memTaint` on a scalar instruction, and public vectors made
from public vectors and memory. -/
def step (τ : VectorTaint.T) : Instr → Option VectorTaint.T
  | .vop (.movi0 d) => some (τ.1, VectorTaint.setV τ.2 d true)
  | .vop (.cmp _ _ d n m) | .vop (.perm _ _ d n m) => some (τ.1, VectorTaint.setV τ.2 d (τ.2.mem n && τ.2.mem m))
  | .vop (.shift .ushr _ d n _) => some (τ.1, VectorTaint.setV τ.2 d (τ.2.mem n && τ.2.mem d))
  | .ldpq t1 t2 n _ =>
    if Taint.pub τ.1 n then some (τ.1, VectorTaint.setV (VectorTaint.setV τ.2 t1 true) t2 true) else none
  | .umov _ d n _ => some (Taint.set τ.1 d (τ.2.mem n), τ.2)
  | i => if MlKem.AArch64.writesV i then none else (MemTaint.step τ.1 i).map fun g => (g, τ.2)

def Agree (τ : VectorTaint.T) (s₁ s₂ : State) : Prop :=
  MemTaint.Agree τ.1 s₁ s₂ ∧ ∀ v ∈ τ.2, s₁.v v = s₂.v v

private theorem setV_sound {τ : RegSet VReg} {f₁ f₂ : VReg → BitVec 128} (h : ∀ v ∈ τ, f₁ v = f₂ v) (d : VReg) {p : Bool}
    {x₁ x₂ : BitVec 128} (hx : p = true → x₁ = x₂) :
    ∀ v ∈ VectorTaint.setV τ d p, (if v = d then x₁ else f₁ v) = (if v = d then x₂ else f₂ v) := by
  intro v hv
  unfold VectorTaint.setV at hv
  by_cases hp : p = true
  · simp only [hp, ite_true, RegSet.mem_insert] at hv
    by_cases hd : v = d
    · rw [ite_eq_left hd, ite_eq_left hd, hx hp]
    · rw [ite_eq_right hd, ite_eq_right hd, h v (hv.resolve_left hd)]
  · simp only [hp, Bool.false_eq_true, ite_false, RegSet.mem_erase] at hv
    rw [ite_eq_right hv.1, ite_eq_right hv.1, h v hv.2]

private theorem scalar_sound {τ τ' : VectorTaint.T} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : Agree τ s₁ s₂)
    (hs : (if MlKem.AArch64.writesV i then none else (MemTaint.step τ.1 i).map fun g => (g, τ.2)) = some τ')
    (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') : addrs i s₁ = addrs i s₂ ∧ Agree τ' s₁' s₂' := by
  split at hs <;> [cases hs; rename_i hw]
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hs
  have hw := Bool.eq_false_iff.mpr hw
  obtain ⟨h₁, h₂⟩ := MemTaint.step_sound ha.1 hg e₁ e₂
  exact ⟨h₁, h₂, fun v hv => by rw [MlKem.AArch64.exec_v hw e₁, MlKem.AArch64.exec_v hw e₂]; exact ha.2 v hv⟩

private theorem vec_sound {τ : VectorTaint.T} {s₁ s₂ : State} (ha : Agree τ s₁ s₂) (d : VReg) {p : Bool} {x₁ x₂ : BitVec 128}
    (hx : p = true → x₁ = x₂) : Agree (τ.1, VectorTaint.setV τ.2 d p) (s₁.setV d x₁) (s₂.setV d x₂) :=
  ⟨⟨⟨ha.1.1.1, ha.1.1.2⟩, ha.1.2⟩, fun v hv => by
    rw [RegUpd.v_setV, RegUpd.v_setV]; exact setV_sound ha.2 d hx v hv⟩

private theorem load_eq {τ : AArch64.Taint.T} {s₁ s₂ : State} (ha : MemTaint.Agree τ s₁ s₂) {a : Addr} {n : Nat}
    {v₁ v₂ : BitVec (8 * n)} (l₁ : s₁.load a n = some v₁) (l₂ : s₂.load a n = some v₂) (hn : n < 2 ^ 64) : v₁ = v₂ := by
  simp only [State.load] at l₁ l₂
  split at l₁ <;> [rename_i hi; cases l₁]
  split at l₂ <;> [skip; cases l₂]
  cases l₁; cases l₂
  exact ha.2.2.2.read hi hn

theorem step_sound {τ τ' : VectorTaint.T} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : Agree τ s₁ s₂)
    (hs : step τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ Agree τ' s₁' s₂' := by
  cases i with
  | vop op =>
    cases op <;> try exact scalar_sound ha hs e₁ e₂
    case movi0 d =>
      simp only [step, Option.some.injEq] at hs; subst hs
      simp only [reduceExec, reduceVOpEval, Option.map_some, Option.some.injEq] at e₁ e₂
      subst e₁; subst e₂
      exact ⟨rfl, vec_sound ha d fun _ => rfl⟩
    case cmp o a d n m =>
      simp only [step, Option.some.injEq] at hs; subst hs
      simp only [reduceExec, reduceVOpEval, Option.map_some, Option.some.injEq] at e₁ e₂
      subst e₁; subst e₂
      refine ⟨rfl, vec_sound ha d fun hp => ?_⟩
      simp only [Bool.and_eq_true] at hp
      rw [ha.2 n hp.1, ha.2 m hp.2]
    case perm o a d n m =>
      simp only [step, Option.some.injEq] at hs; subst hs
      simp only [reduceExec, reduceVOpEval, Option.map_some, Option.some.injEq] at e₁ e₂
      subst e₁; subst e₂
      refine ⟨rfl, vec_sound ha d fun hp => ?_⟩
      simp only [Bool.and_eq_true] at hp
      rw [ha.2 n hp.1, ha.2 m hp.2]
    case shift o a d n k =>
      cases o <;> try exact scalar_sound ha hs e₁ e₂
      simp only [step, Option.some.injEq] at hs; subst hs
      simp only [reduceExec, reduceVOpEval] at e₁ e₂
      split at e₁ <;> [rename_i hk; cases e₁]
      rw [ite_eq_left hk] at e₂
      simp only [Option.map_some, Option.some.injEq] at e₁ e₂
      subst e₁; subst e₂
      refine ⟨rfl, vec_sound ha d fun hp => ?_⟩
      simp only [Bool.and_eq_true] at hp
      rw [ha.2 n hp.1, ha.2 d hp.2]
  | umov sz d n k =>
    simp only [step, Option.some.injEq] at hs; subst hs
    simp only [reduceExec] at e₁ e₂
    split at e₁ <;> [skip; cases e₁]
    rename_i hk
    simp only [hk, ite_true, Option.some.injEq] at e₁ e₂
    subst e₁; subst e₂
    refine ⟨rfl, ⟨ha.1.1.write sz d (fun hp => ?_), ha.1.2⟩, fun v hv => ha.2 v hv⟩
    rw [ha.2 n hp]
  | ldpq t1 t2 n off =>
    simp only [step] at hs
    split at hs <;> [rename_i hn; cases hs]
    cases hs
    refine ⟨by simp [addrs, ha.1.1.reg hn], ?_⟩
    simp only [reduceExec] at e₁ e₂
    split at e₁ <;> [rename_i hk; cases e₁]
    rw [ite_eq_left hk, ← ha.1.1.reg hn] at e₂
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨x₁, l₁, y₁, l₁', rfl⟩ := e₁; obtain ⟨x₂, l₂, y₂, l₂', rfl⟩ := e₂
    have hx := load_eq ha.1 l₁ l₂ (by decide)
    have hy := load_eq ha.1 l₁' l₂' (by decide)
    exact vec_sound (vec_sound ha t1 fun _ => hx) t2 fun _ => hy
  | _ => exact scalar_sound ha hs e₁ e₂

end VTaint

/-- `memTaint`, with the vector registers that the two runs agree on. -/
def memTaintV : VG.Taint isa where
  T := VectorTaint.T
  Agree := VTaint.Agree
  step := VTaint.step
  step_sound := VTaint.step_sound
  condPub τ := AArch64.Taint.condPub τ.1
  cond_sound ha hc := MemTaint.cond_sound ha.1 hc
  meet τ₁ τ₂ := (τ₁.1.inter τ₂.1, τ₁.2.inter τ₂.2)
  meet_left h := ⟨memTaint.meet_left h.1, fun v hv => h.2 v (RegSet.mem_inter.mp hv).1⟩
  meet_right h := ⟨memTaint.meet_right h.1, fun v hv => h.2 v (RegSet.mem_inter.mp hv).2⟩
  le τ σ := τ.1.subset σ.1 && τ.2.subset σ.2
  le_sound hle h := by
    simp only [Bool.and_eq_true] at hle
    exact ⟨memTaint.le_sound hle.1 h.1, fun v hv => h.2 v (RegSet.mem_of_subset hle.2 hv)⟩
  call _ := none
  call_sound _ hs _ _ := by cases hs
  ret _ := none
  ret_sound _ hs _ _ := by cases hs
  push _ _ := none
  push_sound _ hs _ _ := by cases hs
  pop _ _ := none
  pop_sound _ hs _ _ := by cases hs

/-- The registers that are public once `y` is zeroed. -/
abbrev hbpTaint : VectorTaint.T := (AArch64.Taint.ofRegs [.x0, .x1, .x2, .x3], RegSet.ofList [])

theorem hintBitPack_ct :
    ConstantTime isa hintBitPackK.pre hintBitPackK.pub Impl.MlDsa.AArch64.Pack.hintBitPack := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.seq (R := memTaintV.Agree hbpTaint) ?_
    (RelCT.taint (A := memTaintV) hbpTaint (fun _ _ h => h) (by taint_decide))
  refine RelCT.mono (RelCT.wpDep (F := hbpZeroPost)
    (RelCT.taint (A := taint) (Taint.ofRegs [.x0, .x1, .x3, .x4])
      (fun _ _ ⟨_, _, h0, h1, h3, h4, hsp, _⟩ => agree_of hsp (by simp [h0, h1, h3, h4])) (by taint_decide))
    (fun x y ⟨hx, hy, _⟩ => ⟨hbpZero_ok hx, hbpZero_ok hy⟩)) (fun _ _ h => h) fun x' y' ⟨_, x, y, ⟨hx, hy, hp⟩, fx, fy⟩ => ?_
  obtain ⟨hz₁, hf₁, a2, k₁⟩ := fx
  obtain ⟨hz₂, hf₂, b2, k₂⟩ := fy
  obtain ⟨p0, p1, p3, p4, psp, hleak⟩ := hp
  have hrd : x'.rd = y'.rd := by rw [k₁.rd, k₂.rd, hx.1, hy.1, p0, p1]
  have hwr : x'.wr = y'.wr := by rw [k₁.wr, k₂.wr, hx.2.1, hy.2.1, p3, p4]
  refine ⟨⟨agree_of (by rw [k₁.sp, k₂.sp, psp]) fun r hr => ?_, hrd, hwr, fun a ha => ?_⟩, fun v hv => by
    simp only [RegSet.mem_ofList, List.not_mem_nil] at hv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [k₁.gpr _ (by decide), k₂.gpr _ (by decide), p0]
    · rw [k₁.gpr _ (by decide), k₂.gpr _ (by decide), p1]
    · rw [a2, b2, p3]; simp only [hLen, p4]
    · rw [k₁.gpr _ (by decide), k₂.gpr _ (by decide), p3]
  · rw [k₁.rd, k₁.wr, hx.1, hx.2.1] at ha
    obtain ⟨r, hr, hc⟩ := ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · -- The hint: as on entry, where the runs agree.
      rw [hf₁ a (fun r hr hc' => by
          simp only [List.mem_singleton] at hr; subst hr; exact hx.2.2.1 a hc hc'),
        hf₂ a (fun r hr hc' => by
          simp only [List.mem_singleton] at hr; subst hr
          simp only [yR, hLen, ← p3, ← p4] at hc'
          exact hx.2.2.1 a hc hc')]
      exact bytes_of_words (by rw [← p0, ← p1] at hleak; exact hleak) hc
    · -- `y`: zeros.
      have hlt : (a - x.gpr .x3).toNat < (x.gpr .x4).toNat := by simp only [Region.Contains] at hc; omega_arith
      have ea : a = x.gpr .x3 + BitVec.ofNat 64 (a - x.gpr .x3).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have h₁ := hz₁ _ hlt
      have h₂ := hz₂ _ (show _ < (y.gpr .x4).toNat by rw [← p4]; exact hlt)
      rw [← p3, ← ea] at h₂
      rw [← ea] at h₁
      rw [h₁, h₂]

/-- A state satisfying the precondition. -/
def hintBitPackSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 1024 | .x2 => 80 | .x3 => 0x3000 | .x4 => 84 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 4096⟩]
  wr := [⟨0x3000, 84⟩]

theorem hintBitPack_verified :
    Verified AArch64.target Impl.MlDsa.AArch64.Pack.hintBitPack (hintBitPackContract AArch64.abi) :=
  Verified.of_correct hintBitPack_correct hintBitPack_ct
    { pre := by sig_implies_pre [hintBitPackContract, hintBitPackSig, hintBitPackK, AArch64.abi, AArch64.argRegs]
      post := by sig_implies_post [hintBitPackContract, hintBitPackSig, hintBitPackK, AArch64.abi, AArch64.argRegs]
      pub := by sig_implies_pub [hintBitPackContract, hintBitPackSig, hintBitPackK, AArch64.abi, AArch64.argRegs]
      sat := by
        refine ⟨hintBitPackSat, ?_⟩
        sig_pre [hintBitPackContract, hintBitPackSig, AArch64.abi, AArch64.argRegs]
        and_intros
        all_goals first
          | (rw [hintOnes_zero]; exact Nat.zero_le _)
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }

end VG.Proof.MlDsa.AArch64.Pack
