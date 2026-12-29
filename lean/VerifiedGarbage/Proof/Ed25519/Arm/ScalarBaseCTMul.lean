module

public import VerifiedGarbage.Proof.Ed25519.Arm.FnLit
public import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTSupport
meta import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTSupport
import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTLit
meta import VerifiedGarbage.Proof.Ed25519.Arm.FnLit
meta import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTLit
import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Framework.Arm.TaintMono
meta import VerifiedGarbage.Proof.Framework.Arm.TaintMono
import VerifiedGarbage.Proof.Ed25519.Arm.Points
meta import VerifiedGarbage.Proof.Ed25519.Arm.Points
import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Impl.Ed25519.Arm.ScalarBase
import VerifiedGarbage.Proof.Ed25519.Arm.FieldMemory
import VerifiedGarbage.Proof.Ed25519.Arm.FnCall
public import VerifiedGarbage.Proof.Ed25519.Arm.FieldProg
import VerifiedGarbage.Proof.Ed25519.Arm.PackField
import VerifiedGarbage.Proof.Ed25519.Arm.PointAffine
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Ed25519.Group.Double
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.X25519.Arm.Mul
import VerifiedGarbage.Proof.X25519.Arm.Invert
meta import VerifiedGarbage.Impl.Ed25519.Arm.ScalarBase
meta import VerifiedGarbage.Proof.Ed25519.Arm.FieldMemory
meta import VerifiedGarbage.Proof.Ed25519.Arm.FnCall
meta import VerifiedGarbage.Proof.Ed25519.Arm.FieldProg
meta import VerifiedGarbage.Proof.Ed25519.Arm.PackField
meta import VerifiedGarbage.Proof.Ed25519.Arm.PointAffine
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Arm.Call
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.NativeTaint
meta import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.X25519.Arm.Mul
meta import VerifiedGarbage.Proof.X25519.Arm.Invert
import Batteries.Logic
public import VerifiedGarbage.Impl.Ed25519.Arm.PointTableIO
public import VerifiedGarbage.Proof.Ed25519.Arm.Field
public import VerifiedGarbage.Proof.Ed25519.Arm.MulKeep
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Impl.Ed25519.Arm.Comb
public import VerifiedGarbage.Proof.Ed25519.CombDigits64
public import VerifiedGarbage.Proof.Ed25519.Comb26
public import VerifiedGarbage.Proof.Ed25519.Group.Extended
public import VerifiedGarbage.Spec.Ed25519.Contract
import VerifiedGarbage.Proof.Ed25519.CombDigits
import VerifiedGarbage.Proof.Ed25519.ScalarBytes
import VerifiedGarbage.Proof.Ed25519.WindowNibble
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.ReadHalves
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.X25519.Arm.Limbs
import VerifiedGarbage.Proof.X25519.Arm.Setup
import VerifiedGarbage.Proof.X25519.Field

/-! ### `Ed25519.Arm.LrSlot`, which the modules that import this one used -/

section

/-! ### `Ed25519.Arm.CombLoop`, which the modules that import this one used -/

section

/-! ### `Ed25519.Arm.PointKeep`, which this module and modules that import it used -/

section

/-! Point engines preserve register saves, the output pointer, and
the three packed points reserved for verification. -/

@[expose] public section

namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

abbrev pointRegions (b : BitVec 32) : List Region :=
  [⟨State.addr b + BitVec.ofNat 64 32, 16⟩, ⟨State.addr b + BitVec.ofNat 64 52, 7724⟩]

structure PointKeep (b : BitVec 32) (s t : State) : Prop where
  rest : Rest powersClob s t
  frame : Frame (pointRegions b) s.mem t.mem

theorem PointKeep.refl (b : BitVec 32) (s : State) : PointKeep b s s := ⟨Rest.refl _ _, Frame.refl _ _⟩
theorem PointKeep.ctx {b : BitVec 32} {s t : State} (h : PointKeep b s t) (hc : Ctx b s) : Ctx b t :=
  hc.of_rest h.rest (by decide)
theorem PointKeep.trans {b : BitVec 32} {s t u : State} (h : PointKeep b s t) (k : PointKeep b t u) :
    PointKeep b s u := ⟨h.rest.trans k.rest, h.frame.trans k.frame⟩
theorem PointKeep.of_mul {b : BitVec 32} {s t : State} (h : MulKeep b 1632 6144 s t) : PointKeep b s t := by
  refine ⟨h.rest, h.frame.sub fun r hr => ?_⟩
  simp only [mulRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
  all_goals exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Offset.sub _ (by decide) (by decide)⟩
theorem PointKeep.of_ikeep {b : BitVec 32} {s t : State} (h : IKeep b s t) : PointKeep b s t :=
  ⟨h.rest.mono (by decide), h.frame.sub fun r hr => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
    rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by decide) (by decide)⟩⟩
theorem PointKeep.of_keep {b : BitVec 32} {s t : State} (h : Keep b s t) : PointKeep b s t :=
  PointKeep.of_ikeep (IKeep.of_keep h)
theorem PointKeep.of_small {b : BitVec 32} {s t : State} {o n : Nat} {ws : List Reg}
    (hr : Rest ws s t) (hw : ∀ r ∈ ws, r ∈ powersClob)
    (hf : Frame [⟨State.addr b + BitVec.ofNat 64 o, n⟩] s.mem t.mem) (ho : 52 ≤ o) (hn : o + n ≤ 7776) :
    PointKeep b s t := ⟨hr.mono hw, hf.sub fun r hm => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
      rw [List.mem_singleton.mp hm]; exact Offset.sub _ ho hn⟩⟩

theorem PointKeep.word {b : BitVec 32} {s t : State} (h : PointKeep b s t)
    (d : Nat) (hd : d = 48 ∨ 7776 ≤ d) (hn : d + 4 ≤ 8192) :
    t.mem.readW (State.addr b + BitVec.ofNat 64 d) 32 = s.mem.readW (State.addr b + BitVec.ofNat 64 d) 32 := by
  apply BitVec.eq_of_toNat_eq
  exact wd_frame h.frame fun r hr => by
    simp only [pointRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Offset.disjoint _ (by omega_using [hd]) (by omega_using [hn]) (by decide)

theorem PointKeep.table {b : BitVec 32} {s t : State} (h : PointKeep b s t) {d : Nat}
    (hd : 7776 ≤ d) (hn : d + 128 ≤ 8192) : tablePoint t.mem b d = tablePoint s.mem b d := by
  refine tablePoint_frame h.frame fun r hr => ?_
  simp only [pointRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact Offset.disjoint _ (.inr (by omega_using [hd])) (by omega_using [hn]) (by decide)

end VG.Proof.Ed25519.Arm

end

end

/-!
# Ed25519's base-point multiplication on ARMv7: the comb

What `combMultiply` computes: x86-64's comb of 26 tables of 16 (`Proof/Ed25519/Comb26.lean`).

*The bits.* `combBits` spreads the scalar's copy, one bit a byte, over the 256 bytes at `BIT`
(`combBits_ok`, `BitAt`).

*The digits.* The step at bit `p = 5 i` reads chunk `i` of five bits (Horner's rule), the radix-32
digit `n_i` (`Comb26.nib`); `combDigit` leaves the mask of the sign of `n_i - 16` at byte `SGN`
and its magnitude in `r8` (`combDigit_ok`), and `combMasks` the masks of the magnitudes `1 … 16`
at `MSK` and the identity's limbs at `IDF` (`combMasks_ok`). The bit arithmetic is checked by
`decide` over the chunks and magnitudes.

*The selection.* The static `combSym` at `T` holds, as 32-bit words, the limbs of the comb's
entries two to a word (`tbl_read`, from the 64-bit words a contract states). `selectCoord`
selects each word of coordinate `c` of entry `a` of table `j` (`selPacked`) and stores its two
limbs, `selLimb`, into slot `4 + c` (`selectCoord_ok`), for each of the three coordinates
(`combSelect_ok`); entry 0 is the identity's `[1, 1, 0]`.

*The passes.* After the selection, slots 4–6 hold the entry's coordinates (`sel_env`);
`combNeg` negates it for a negative digit, and `addAffineOps` adds it to the accumulator
exactly as the specification's `pointAdd` (`mixedResult_eq`), `combStep_ok`. From the start for
bit 255 (`Comb26.combStart`, `start_ok`), the odd chunks' steps (`OddInv`), five doublings
(`doublings_ok`) and the even chunks' (`EvenInv`) give the scalar's multiple
(`Comb26.combValS_sum`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.Arm

open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

/-- All ones for `true`, zero for `false`. -/
def maskB (b : Bool) : BitVec 32 := if b then BitVec.allOnes 32 else 0

theorem maskB_eq (b : Bool) : maskB b = 0 - BitVec.ofNat 32 b.toNat := by cases b <;> decide

/-- The scalar's copy in the workspace. -/
abbrev scalR (b : BitVec 32) : Region := ⟨State.addr b + BitVec.ofNat 64 SCAL, 32⟩

/-- The scalar's bits, one a byte. -/
abbrev BITR (b : BitVec 32) : Region := ⟨State.addr b + BitVec.ofNat 64 BIT, 256⟩

/-- The bytes at `BIT` hold the bits of `S`, one a byte. -/
def BitAt (m : Mem) (b : BitVec 32) (S : Nat) : Prop :=
  ∀ i < 256, m (State.addr b + BitVec.ofNat 64 (BIT + i)) = BitVec.ofNat 8 (S / 2 ^ i % 2)

/-! ## The bits -/

private theorem bit_fact (v k : Nat) (hv : v < 256) :
    (BitVec.ofNat 32 v >>> k &&& (1 : BitVec 32)).setWidth 8 = BitVec.ofNat 8 (v / 2 ^ k % 2) := by
  apply BitVec.eq_of_toNat_eq
  obtain hb : v / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega_using [hv])]

private theorem bit0_fact (v : Nat) (hv : v < 256) :
    (BitVec.ofNat 32 v &&& (1 : BitVec 32)).setWidth 8 = BitVec.ofNat 8 (v / 2 ^ 0 % 2) := by
  rw [← bit_fact v 0 hv, BitVec.ushiftRight_zero]

/-- Bit `8 q + k` of the scalar from its bytes is bit `k` of byte `q`. -/
theorem decodeLE_bit (m : Mem) (p : Addr) {q k : Nat} (hq : q < 32) (hk : k < 8) :
    Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt m p 32) / 2 ^ (8 * q + k) % 2 =
      (m (p + BitVec.ofNat 64 q)).toNat / 2 ^ k % 2 := by
  obtain hb := decodeLE_byte (Spec.Ed25519.bytesAt m p 32) q
  obtain hg : (Spec.Ed25519.bytesAt m p 32).getD q 0 = m (p + BitVec.ofNat 64 q) := by
    simp [Spec.Ed25519.bytesAt, List.getD_eq_getElem?_getD, hq]
  rw [hg] at hb
  obtain e : Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt m p 32) / 2 ^ (8 * q + k) =
      Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt m p 32) / 256 ^ q / 2 ^ k := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl]
  rw [e, ← hb]
  generalize Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt m p 32) / 256 ^ q = x
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.div_one] <;> omega_using []

private theorem bitsIdx_fact : ∀ q < 32,
    BitVec.ofNat 32 q <<< 3 = BitVec.ofNat 32 (8 * q) ∧
      BitVec.ofNat 32 q + (1 : BitVec 32) = BitVec.ofNat 32 (q + 1) ∧
      (BitVec.ofNat 32 (q + 1) - (32 : BitVec 32) == 0) = decide (q + 1 = 32) := by decide

/-- The bits' loop's invariant after `q` bytes. -/
structure BitsInv (s₀ : State) (b : BitVec 32) (q : Nat) (s : State) : Prop where
  ctx : Ctx b s
  r10 : s.gpr .r10 = BitVec.ofNat 32 q
  rest : Rest [.r2, .r3, .r4, .r10, .r12] s₀ s
  frame : Frame [BITR b] s₀.mem s.mem
  bits : ∀ i < 8 * q, s.mem (State.addr b + BitVec.ofNat 64 (BIT + i)) =
    BitVec.ofNat 8 ((s₀.mem (State.addr b + BitVec.ofNat 64 (SCAL + i / 8))).toNat / 2 ^ (i % 8) % 2)

theorem bitsBody_ok {s₀ s : State} {b : BitVec 32} {q : Nat} (hq : q < 32) (h : BitsInv s₀ b q s) :
    WP isa (.block bitsBody) s fun t => isa.eval .ne t = some (decide (q + 1 ≠ 32)) ∧
      BitsInv s₀ b (q + 1) t := by
  obtain cf := bitsIdx_fact q hq
  have fit := h.ctx.fit
  unfold bitsBody
  rw [WP.block_append_iff, WP.block_append_iff]
  refine wp_dp (op2_reg _ _) fun s₁ u₁ => ?_
  obtain e1 : s₁.gpr .r12 = b + BitVec.ofNat 32 q := by rw [u₁.gpr, dpVal, h.ctx.r0, h.r10]
  let a := State.addr b + BitVec.ofNat 64 (SCAL + q)
  obtain ea : State.addr (s₁.gpr .r12 + BitVec.ofNat 32 SCAL) = a := by
    rw [e1, BitVec.add_assoc, ← BitVec.ofNat_add, addr_add (by simp only [SCAL]; omega_using [fit, hq]),
      Nat.add_comm]
  refine wp_ldrb (a := a) (by decide) ea (by
    rw [u₁.rd, u₁.wr]
    exact in_base (List.mem_append_right _ h.ctx.wr) (by simp only [SCAL]; omega_using [hq])
      (by simp only [SCAL]; omega_using [hq])) fun s₂ u₂ => ?_
  obtain sa : s.mem a = s₀.mem a := h.frame a fun r hr hc => by
    rw [List.mem_singleton.mp hr] at hc
    exact Offset.disjoint (State.addr b) (d := SCAL + q) (n := 1) (e := BIT) (k := 256)
      (.inl (by simp only [SCAL, BIT]; omega_using [hq])) (by simp only [SCAL]; omega_using [hq]) (by decide) _
      (Region.contains_self _ _) hc
  obtain v_lt := (s₀.mem a).isLt
  obtain e2 : s₂.gpr .r3 = BitVec.ofNat 32 (s₀.mem a).toNat := by
    rw [u₂.gpr, u₁.mem, sa]
    exact BitVec.eq_of_toNat_eq (by rw [toNat_setWidth8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [v_lt])])
  refine wp_mov (op2_lsl (by decide)) fun s₃ u₃ => wp_dp (op2_reg _ _) fun s₄ u₄ => ?_
  obtain e4 : s₄.gpr .r2 = b + BitVec.ofNat 32 (8 * q) := by
    rw [u₄.gpr, dpVal, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h.ctx.r0, u₃.gpr,
      u₂.other _ (by decide), u₁.other _ (by decide), h.r10, cf.1]
  obtain r4 : Rest [.r2, .r3, .r12] s s₄ := (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans
    ((u₃.rest (by decide)).trans (u₄.rest (by decide))))
  obtain m4 : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain e43 : s₄.gpr .r3 = BitVec.ofNat 32 (s₀.mem a).toNat := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), e2]
  -- The byte's bits, at `BIT + 8 q + k`.
  let R : Region := ⟨State.addr b + BitVec.ofNat 64 (BIT + 8 * q), 8⟩
  obtain eaddr : ∀ k < 8, State.addr (b + BitVec.ofNat 32 (8 * q) + BitVec.ofNat 32 (BIT + k)) =
      State.addr b + BitVec.ofNat 64 (BIT + (8 * q + k)) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr_add (by simp only [BIT]; omega_using [fit, hq, hk])]
    congr 2; omega_using []
  obtain inW : ∀ k < 8, ∀ t : State, t.wr = s.wr →
      InRegions t.wr (State.addr b + BitVec.ofNat 64 (BIT + (8 * q + k))) 1 := fun k hk t ht => by
    rw [ht]; exact in_base h.ctx.wr (by simp only [BIT]; omega_using [hq, hk]) (by simp only [BIT]; omega_using [hq, hk])
  obtain inR : ∀ k < 8, R.Contains (State.addr b + BitVec.ofNat 64 (BIT + (8 * q + k))) 1 := fun k hk =>
    Offset.contains _ (by omega_using []) (by omega_using [hk]) (by simp only [BIT]; omega_using [hq])
  obtain ne_addr : ∀ j < 8, ∀ k < 8, j ≠ k →
      State.addr b + BitVec.ofNat 64 (BIT + (8 * q + j)) ≠ State.addr b + BitVec.ofNat 64 (BIT + (8 * q + k)) :=
    fun j hj k hk hjk he => Offset.disjoint (State.addr b) (d := BIT + (8 * q + j)) (n := 1) (e := BIT + (8 * q + k)) (k := 1)
      (by omega_using [hjk]) (by simp only [BIT]; omega_using [hq, hj]) (by simp only [BIT]; omega_using [hq, hk]) _
      (Region.contains_self _ _) (he ▸ Region.contains_self _ _)
  -- Bit 0.
  refine wp_dp (op2_imm (by decide)) fun s₅ u₅ => ?_
  refine wp_strb (a := State.addr b + BitVec.ofNat 64 (BIT + (8 * q + 0))) (by decide)
    (by rw [u₅.other _ (by decide), e4]; exact eaddr 0 (by decide)) (inW 0 (by decide) _ (by rw [u₅.wr, r4.wr]))
    fun s₆ u₆ => ?_
  obtain g6 : s₆.mem = s.mem.writeW (State.addr b + BitVec.ofNat 64 (BIT + (8 * q + 0)))
      (BitVec.ofNat 8 ((s₀.mem a).toNat / 2 ^ 0 % 2)) := by
    rw [u₆.mem, u₅.gpr, dpVal, e43, bit0_fact _ v_lt, u₅.mem, m4]
  -- Bits 1 … 7.
  refine WP.block_nil (WP.mono (wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) => Rest [.r4] s₆ t ∧
      Frame [R] s.mem t.mem ∧
      ∀ j < k + 1, t.mem (State.addr b + BitVec.ofNat 64 (BIT + (8 * q + j))) =
        BitVec.ofNat 8 ((s₀.mem a).toNat / 2 ^ j % 2))
    (fun (k : Nat) (t : State) hk ⟨rt, ft, bt⟩ => ?_) 7 le_rfl s₆
    ⟨Rest.refl _ _, by rw [g6]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (inR 0 (by decide)),
      fun j hj => by
        rw [show j = 0 by omega_using [hj], g6, VG.WriteBytes.writeW8_apply, ite_eq_left rfl]⟩)
    fun t ⟨rt, ft, bt⟩ => ?_)
  · obtain g2 : t.gpr .r2 = b + BitVec.ofNat 32 (8 * q) := by
      rw [rt.gpr _ (by decide), u₆.gpr, u₅.other _ (by decide), e4]
    obtain g3 : t.gpr .r3 = BitVec.ofNat 32 (s₀.mem a).toNat := by
      rw [rt.gpr _ (by decide), u₆.gpr, u₅.other _ (by decide), e43]
    refine wp_mov (op2_lsr (by omega_using [hk])) fun t₁ v₁ => wp_dp (op2_imm (by decide)) fun t₂ v₂ => ?_
    refine wp_strb (a := State.addr b + BitVec.ofNat 64 (BIT + (8 * q + (k + 1)))) (by simp only [BIT]; omega_using [hk])
      (by rw [v₂.other _ (by decide), v₁.other _ (by decide), g2, show BIT + k + 1 = BIT + (k + 1) by omega_using []]
          exact eaddr (k + 1) (by omega_using [hk]))
      (inW (k + 1) (by omega_using [hk]) _ (by rw [v₂.wr, v₁.wr, rt.wr, u₆.wr, u₅.wr, r4.wr])) fun t₃ v₃ => WP.block_nil ?_
    obtain m3 : t₃.mem = t.mem.writeW (State.addr b + BitVec.ofNat 64 (BIT + (8 * q + (k + 1))))
        (BitVec.ofNat 8 ((s₀.mem a).toNat / 2 ^ (k + 1) % 2)) := by
      rw [v₃.mem, v₂.gpr, dpVal, v₁.gpr, g3, bit_fact _ _ v_lt, v₂.mem, v₁.mem]
    refine ⟨rt.trans ((v₁.rest (by decide)).trans ((v₂.rest (by decide)).trans (v₃.rest _))), ?_, fun j hj => ?_⟩
    · rw [m3]; exact ft.writeW (List.mem_singleton_self _) _ (inR (k + 1) (by omega_using [hk]))
    · rw [m3, VG.WriteBytes.writeW8_apply]
      by_cases hjk : j = k + 1
      · subst hjk; rw [ite_eq_left rfl]
      · rw [ite_eq_right (ne_addr j (by omega_using [hj, hk]) (k + 1) (by omega_using [hk]) hjk)]
        exact bt j (by omega_using [hj, hjk])
  -- The counter.
  refine wp_dp (op2_imm (by decide)) fun w₁ x₁ => wp_cmp (op2_imm (by decide)) fun w fw zw => WP.block_nil ?_
  obtain g10 : w.gpr .r10 = BitVec.ofNat 32 (q + 1) := by
    rw [fw.gpr, x₁.gpr, dpVal, rt.gpr _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h.r10, cf.2.1]
  obtain mw : w.mem = t.mem := by rw [fw.mem, x₁.mem]
  obtain rw' : Rest [.r2, .r3, .r4, .r10, .r12] s w :=
    (r4.mono (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest _).trans ((rt.mono (by decide)).trans
      ((x₁.rest (by decide)).trans (fw.rest _)))))
  refine ⟨by rw [eval_ne, zw, x₁.gpr, dpVal, rt.gpr _ (by decide), u₆.gpr, u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h.r10, cf.2.1,
      cf.2.2]; simp,
    h.ctx.of_rest rw' (by decide), g10, h.rest.trans rw', ?_, fun i hi => ?_⟩
  · rw [mw]
    exact h.frame.trans (ft.sub fun r hr => ⟨BITR b, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]
      exact Offset.sub _ (by simp only [BIT]; omega_using []) (by simp only [BIT]; omega_using [hq])⟩)
  · rw [mw]
    rcases (by omega_using [hi] : i < 8 * q ∨ 8 * q ≤ i) with hi' | hi'
    · obtain e := ft (State.addr b + BitVec.ofNat 64 (BIT + i)) fun r hr hc => by
        rw [List.mem_singleton.mp hr] at hc
        exact Offset.disjoint (State.addr b) (d := BIT + i) (n := 1) (e := BIT + 8 * q) (k := 8)
          (.inl (by omega_using [hi'])) (by simp only [BIT]; omega_using [hi, hq]) (by simp only [BIT]; omega_using [hq]) _
          (Region.contains_self _ _) hc
      rw [e]; exact h.bits i hi'
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 * q + j := ⟨i - 8 * q, by omega_using [hi']⟩
      rw [bt j (by omega_using [hi]), show (8 * q + j) / 8 = q by omega_using [hi],
        show (8 * q + j) % 8 = j by omega_using [hi]]

theorem combBits_ok {s : State} {b : BitVec 32} (hc : Ctx b s) :
    WP isa combBits s fun t => Rest [.r2, .r3, .r4, .r10, .r12] s t ∧ Frame [BITR b] s.mem t.mem ∧
      BitAt t.mem b (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem (State.addr b + BitVec.ofNat 64 SCAL) 32)) := by
  rw [combBits]
  refine WP.seq (wp_movw fun s₁ u₁ => WP.block_nil ?_)
  obtain I₀ : BitsInv s₁ b 0 s₁ :=
    ⟨hc.of_rest (u₁.rest (ws := [.r10]) (by decide)) (by decide), by rw [u₁.gpr]; rfl, Rest.refl _ _,
      Frame.refl _ _, fun i hi => absurd hi (by omega_using [])⟩
  refine WP.mono (Q := BitsInv s₁ b 32) ?_ fun t ht => ?_
  · apply WP.loop (fun n t => BitsInv s₁ b (32 - n) t ∧ 0 < n ∧ n ≤ 32) (n := 32)
    swap
    · exact ⟨I₀, by decide, by decide⟩
    intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (bitsBody_ok (by omega_using []) ht) fun u ⟨ue, hu⟩ => ?_
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 32 - (k + 1) + 1 ≠ 32 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 32 - k = 32 - (k + 1) + 1 by omega_using [hn]]; exact hu
  · refine ⟨(u₁.rest (by decide)).trans ht.rest, by rw [← u₁.mem]; exact ht.frame, fun i hi => ?_⟩
    obtain e := decodeLE_bit s.mem (State.addr b + BitVec.ofNat 64 SCAL) (q := i / 8) (k := i % 8)
      (by omega_using [hi]) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at e
    rw [ht.bits i (by omega_using [hi]), u₁.mem, ← Offset.add_add, e]

/-! ## The digit -/

private def hstep (x y : BitVec 32) : BitVec 32 := x + x + y

private theorem horner_fact : ∀ n < 32,
    hstep (hstep (hstep (hstep ((BitVec.ofNat 8 (n / 2 ^ 4 % 2)).setWidth 32)
      ((BitVec.ofNat 8 (n / 2 ^ 3 % 2)).setWidth 32)) ((BitVec.ofNat 8 (n / 2 ^ 2 % 2)).setWidth 32))
      ((BitVec.ofNat 8 (n / 2 ^ 1 % 2)).setWidth 32)) ((BitVec.ofNat 8 (n / 2 ^ 0 % 2)).setWidth 32) =
      BitVec.ofNat 32 n := by decide

private theorem sign_fact : ∀ n < 32,
    (0 : BitVec 32) - ((BitVec.ofNat 32 n - (16 : BitVec 32)) >>> 31) = maskB (decide (n < 16)) ∧
      ((BitVec.ofNat 32 n - (16 : BitVec 32)) ^^^ maskB (decide (n < 16))) - maskB (decide (n < 16)) =
        BitVec.ofNat 32 (Comb26.mag n) := by decide

/-- Bit `t < 5` of digit `j` of `S` in radix 32 is bit `5 j + t` of `S`. -/
theorem chunk_bit (S j t : Nat) (ht : t < 5) : Comb26.nib S j / 2 ^ t % 2 = S / 2 ^ (5 * j + t) % 2 := by
  obtain e : S / 2 ^ (5 * j + t) = S / 32 ^ j / 2 ^ t := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul, show (2 : Nat) ^ 5 = 32 from rfl]
  rw [e, Comb26.nib]
  generalize S / 32 ^ j = x
  rcases (by omega_using [ht] : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.div_one] <;> omega_using []

theorem combDigit_ok {b : BitVec 32} {s : State} (hc : Ctx b s) {S i : Nat} (hi : i < 51)
    (hbits : BitAt s.mem b S) (h10 : s.gpr .r10 = BitVec.ofNat 32 (5 * i)) :
    WP isa (.block combDigit) s fun t =>
      Rest [.r2, .r5, .r9, .r8, .r12] s t ∧
      t.mem = s.mem.writeW (State.addr b + BitVec.ofNat 64 SGN) (maskB (decide (Comb26.nib S i < 16))) ∧
      t.gpr .r9 = 0 ∧ t.gpr .r8 = BitVec.ofNat 32 (Comb26.mag (Comb26.nib S i)) := by
  have fit := hc.fit
  obtain n_lt : Comb26.nib S i < 32 := Nat.mod_lt _ (by decide)
  obtain ea : ∀ k < 5, State.addr (b + BitVec.ofNat 32 (5 * i) + BitVec.ofNat 32 (BIT + k)) =
      State.addr b + BitVec.ofNat 64 (BIT + (5 * i + k)) := fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr_add (by simp only [BIT]; omega_using [fit, hi, hk])]
    congr 2; omega_using []
  obtain inR : ∀ k < 5, ∀ t : State, t.rd ++ t.wr = s.rd ++ s.wr →
      InRegions (t.rd ++ t.wr) (State.addr b + BitVec.ofNat 64 (BIT + (5 * i + k))) 1 := fun k hk t ht => by
    rw [ht]
    exact in_base (List.mem_append_right _ hc.wr) (by simp only [BIT]; omega_using [hi, hk])
      (by simp only [BIT]; omega_using [hi, hk])
  obtain hv : ∀ k < 5, (s.mem (State.addr b + BitVec.ofNat 64 (BIT + (5 * i + k)))).setWidth 32 =
      (BitVec.ofNat 8 (Comb26.nib S i / 2 ^ k % 2)).setWidth 32 := fun k hk => by
    rw [hbits _ (by omega_using [hi, hk]), chunk_bit _ _ _ hk]
  obtain hh := horner_fact _ n_lt
  simp only [hstep] at hh
  obtain sf := sign_fact _ n_lt
  simp only [combDigit, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil]
  refine wp_dp (op2_reg _ _) fun s₁ u₁ => ?_
  obtain e1 : s₁.gpr .r12 = b + BitVec.ofNat 32 (5 * i) := by rw [u₁.gpr, dpVal, hc.r0, h10]
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (BIT + (5 * i + 4))) (by decide)
    (by rw [e1]; exact ea 4 (by decide)) (inR 4 (by decide) _ (by rw [u₁.rd, u₁.wr])) fun s₂ u₂ => ?_
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (BIT + (5 * i + 3))) (by decide)
    (by rw [u₂.other _ (by decide), e1]; exact ea 3 (by decide))
    (inR 3 (by decide) _ (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr])) fun s₃ u₃ => ?_
  refine wp_dp (op2_reg _ _) fun s₄ u₄ => wp_dp (op2_reg _ _) fun s₅ u₅ => ?_
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (BIT + (5 * i + 2))) (by decide)
    (by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), e1]
        exact ea 2 (by decide))
    (inR 2 (by decide) _ (by rw [u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]))
    fun s₆ u₆ => ?_
  refine wp_dp (op2_reg _ _) fun s₇ u₇ => wp_dp (op2_reg _ _) fun s₈ u₈ => ?_
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (BIT + (5 * i + 1))) (by decide)
    (by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
          u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), e1]
        exact ea 1 (by decide))
    (inR 1 (by decide) _ (by rw [u₈.rd, u₈.wr, u₇.rd, u₇.wr, u₆.rd, u₆.wr, u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd,
      u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr])) fun s₉ u₉ => ?_
  refine wp_dp (op2_reg _ _) fun s₁₀ u₁₀ => wp_dp (op2_reg _ _) fun s₁₁ u₁₁ => ?_
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (BIT + (5 * i + 0))) (by decide)
    (by rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
          u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
          u₃.other _ (by decide), u₂.other _ (by decide), e1]
        exact ea 0 (by decide))
    (inR 0 (by decide) _ (by rw [u₁₁.rd, u₁₁.wr, u₁₀.rd, u₁₀.wr, u₉.rd, u₉.wr, u₈.rd, u₈.wr, u₇.rd, u₇.wr, u₆.rd,
      u₆.wr, u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr])) fun s₁₂ u₁₂ => ?_
  refine wp_dp (op2_reg _ _) fun s₁₃ u₁₃ => wp_dp (op2_reg _ _) fun s₁₄ u₁₄ => ?_
  obtain m14 : s₁₄.mem = s.mem := by
    rw [u₁₄.mem, u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem,
      u₂.mem, u₁.mem]
  obtain g14 : s₁₄.gpr .r8 = BitVec.ofNat 32 (Comb26.nib S i) := by
    simp (disch := decide) only [u₁₄.gpr, dpVal, u₁₃.gpr, u₁₃.other, u₁₂.gpr, u₁₂.other, u₁₁.gpr,
      u₁₀.gpr, u₁₀.other, u₉.gpr, u₉.other, u₈.gpr, u₇.gpr, u₇.other, u₆.gpr, u₆.other, u₅.gpr,
      u₄.gpr, u₄.other, u₃.gpr, u₃.other, u₂.gpr, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem,
      u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, hv 0 (by decide), hv 1 (by decide), hv 2 (by decide),
      hv 3 (by decide), hv 4 (by decide)]
    exact hh
  obtain r14 : Rest [.r2, .r8, .r12] s s₁₄ :=
    (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans
      ((u₁₀.rest (by decide)).trans ((u₁₁.rest (by decide)).trans ((u₁₂.rest (by decide)).trans
      ((u₁₃.rest (by decide)).trans (u₁₄.rest (by decide))))))))))))))
  refine wp_dp (op2_imm (by decide)) fun s₁₅ u₁₅ => wp_mov (op2_lsr (by decide)) fun s₁₆ u₁₆ =>
    wp_mov (op2_imm (by decide)) fun s₁₇ u₁₇ => wp_dp (op2_reg _ _) fun s₁₈ u₁₈ => ?_
  obtain r18 : Rest [.r2, .r5, .r9, .r8, .r12] s s₁₈ :=
    (r14.mono (by decide)).trans ((u₁₅.rest (by decide)).trans ((u₁₆.rest (by decide)).trans
      ((u₁₇.rest (by decide)).trans (u₁₈.rest (by decide)))))
  obtain g18 : s₁₈.gpr .r5 = maskB (decide (Comb26.nib S i < 16)) := by
    simp (disch := decide) only [u₁₈.gpr, dpVal, u₁₇.gpr, u₁₇.other, u₁₆.gpr, u₁₅.gpr, g14]
    exact sf.1
  refine str0_ok (hc.of_rest r18 (by decide)) (by decide) fun s₁₉ u₁₉ =>
    wp_dp (op2_reg _ _) fun s₂₀ u₂₀ => wp_dp (op2_reg _ _) fun s₂₁ u₂₁ => WP.block_nil ?_
  refine ⟨r18.trans ((u₁₉.rest _).trans ((u₂₀.rest (by decide)).trans (u₂₁.rest (by decide)))), ?_, ?_, ?_⟩
  · rw [u₂₁.mem, u₂₀.mem, u₁₉.mem, g18, u₁₈.mem, u₁₇.mem, u₁₆.mem, u₁₅.mem, m14]
  · rw [u₂₁.other _ (by decide), u₂₀.other _ (by decide), u₁₉.gpr, u₁₈.other _ (by decide), u₁₇.gpr]
  · simp (disch := decide) only [u₂₁.gpr, dpVal, u₂₀.gpr, u₂₀.other, u₁₉.gpr, g18, u₁₈.other, u₁₇.other,
      u₁₆.other, u₁₅.gpr, g14]
    exact sf.2

/-! ## The masks -/

/-- The masks of the magnitudes at `MSK`. -/
abbrev MSKR (b : BitVec 32) : Region := ⟨State.addr b + BitVec.ofNat 64 MSK, 64⟩

/-- The identity's limbs at `IDF`, `IDF + 64` and `IDF + 128`. -/
abbrev IDFR (b : BitVec 32) : Region := ⟨State.addr b + BitVec.ofNat 64 IDF, 132⟩

/-- What the masks leave in memory, for the magnitude `a`. -/
structure MasksAt (m : Mem) (b : BitVec 32) (a : Nat) : Prop where
  msk : ∀ k < 16, m.readW (State.addr b + BitVec.ofNat 64 (MSK + 4 * k)) 32 = maskB (decide (a = k + 1))
  idf : ∀ c < 3, m.readW (State.addr b + BitVec.ofNat 64 (IDF + 64 * c)) 32 =
    BitVec.ofNat 32 (if a = 0 ∧ c < 2 then 1 else 0)

private theorem mask_fact : ∀ a ≤ 16, ∀ k < 16,
    (0 : BitVec 32) - (((BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 (k + 1)) - (1 : BitVec 32)) >>> 31) =
      maskB (decide (a = k + 1)) := by decide

private theorem idf_fact : ∀ a ≤ 16,
    (BitVec.ofNat 32 a - (1 : BitVec 32)) >>> 31 = BitVec.ofNat 32 (if a = 0 then 1 else 0) := by decide

private theorem enc_fact : ∀ k < 16, encodable (BitVec.ofNat 32 (k + 1)) = true := by decide

theorem combMasks_ok {b : BitVec 32} {s : State} (hc : Ctx b s) {a : Nat} (ha : a ≤ 16)
    (h8 : s.gpr .r8 = BitVec.ofNat 32 a) :
    WP isa (.block combMasks) s fun t =>
      Rest [.r1, .r9] s t ∧ Frame [MSKR b, IDFR b] s.mem t.mem ∧ MasksAt t.mem b a := by
  obtain idfC : ∀ c < 3, IDF + 64 * c = IDF ∨ IDF + 64 * c = IDF + 64 ∨ IDF + 64 * c = IDF + 128 := by decide
  obtain inI : ∀ d, IDF ≤ d → d + 4 ≤ IDF + 132 → (IDFR b).Contains (State.addr b + BitVec.ofNat 64 d) (32 / 8) :=
    fun d h1 h2 => Offset.contains _ h1 (by omega_using [h2]) (by decide)
  obtain inM : ∀ d, MSK ≤ d → d + 4 ≤ MSK + 64 → (MSKR b).Contains (State.addr b + BitVec.ofNat 64 d) (32 / 8) :=
    fun d h1 h2 => Offset.contains _ h1 (by omega_using [h2]) (by decide)
  unfold combMasks
  rw [WP.block_append_iff]
  refine wp_dp (op2_imm (by decide)) fun s₁ u₁ => wp_mov (op2_lsr (by decide)) fun s₂ u₂ => ?_
  obtain g2 : s₂.gpr .r9 = BitVec.ofNat 32 (if a = 0 then 1 else 0) := by
    rw [u₂.gpr, u₁.gpr, dpVal, h8]; exact idf_fact a ha
  obtain r2 : Rest [.r9] s s₂ := (u₁.rest (by decide)).trans (u₂.rest (by decide))
  refine str0_ok (hc.of_rest r2 (by decide)) (by decide) fun s₃ u₃ =>
    str0_ok (hc.of_rest (r2.trans (u₃.rest _)) (by decide)) (by decide) fun s₄ u₄ =>
    wp_mov (op2_imm (by decide)) fun s₅ u₅ =>
    str0_ok (hc.of_rest (r2.trans ((u₃.rest _).trans ((u₄.rest _).trans (u₅.rest (by decide))))) (by decide))
      (by decide) fun s₆ u₆ => WP.block_nil ?_
  obtain r6 : Rest [.r9] s s₆ :=
    r2.trans ((u₃.rest _).trans ((u₄.rest _).trans ((u₅.rest (by decide)).trans (u₆.rest _))))
  obtain v4 : s₃.gpr .r9 = BitVec.ofNat 32 (if a = 0 then 1 else 0) := by rw [u₃.gpr, g2]
  obtain m6 : s₆.mem = ((s.mem.writeW (State.addr b + BitVec.ofNat 64 IDF) (BitVec.ofNat 32 (if a = 0 then 1 else 0))).writeW
      (State.addr b + BitVec.ofNat 64 (IDF + 64)) (BitVec.ofNat 32 (if a = 0 then 1 else 0))).writeW
      (State.addr b + BitVec.ofNat 64 (IDF + 128)) (0 : BitVec 32) := by
    rw [u₆.mem, u₅.gpr, u₅.mem, u₄.mem, v4, u₃.mem, u₂.mem, u₁.mem, g2]
  obtain I6 : ∀ c < 3, s₆.mem.readW (State.addr b + BitVec.ofNat 64 (IDF + 64 * c)) 32 =
      BitVec.ofNat 32 (if a = 0 ∧ c < 2 then 1 else 0) := fun c hc => by
    rw [m6]
    rcases (by omega_using [hc] : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · rw [Mem.readW_writeW_sep (Offset.sep _ (.inl (by decide)) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_sep (Offset.sep _ (.inl (by decide)) (by decide) (by decide)) (by decide),
        Nat.mul_zero, Nat.add_zero, Mem.readW_writeW_self32]
      by_cases a0 : a = 0 <;> simp [a0]
    · rw [Mem.readW_writeW_sep (Offset.sep _ (.inl (by decide)) (by decide) (by decide)) (by decide),
        Nat.mul_one, Mem.readW_writeW_self32]
      by_cases a0 : a = 0 <;> simp [a0]
    · rw [Mem.readW_writeW_self32]
      simp
  obtain F6 : Frame [MSKR b, IDFR b] s.mem s₆.mem := by
    rw [m6]
    exact (((Frame.refl _ _).writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (inI IDF (by decide) (by decide))).writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (inI (IDF + 64) (by decide) (by decide))).writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (inI (IDF + 128) (by decide) (by decide))
  refine WP.mono (wp_range_flatMap (M := isa) (fun (m : Nat) (t : State) => Rest [.r1, .r9] s t ∧
      Frame [MSKR b, IDFR b] s.mem t.mem ∧
      (∀ c < 3, t.mem.readW (State.addr b + BitVec.ofNat 64 (IDF + 64 * c)) 32 =
        BitVec.ofNat 32 (if a = 0 ∧ c < 2 then 1 else 0)) ∧
      ∀ k < m, t.mem.readW (State.addr b + BitVec.ofNat 64 (MSK + 4 * k)) 32 = maskB (decide (a = k + 1)))
    (fun (m : Nat) (t : State) hm ⟨rt, ft, it, kt⟩ => ?_) 16 le_rfl s₆
    ⟨r6.mono (by decide), F6, I6, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)
    fun t ⟨rt, ft, it, kt⟩ => ⟨rt, ft, kt, it⟩
  obtain g8 : t.gpr .r8 = BitVec.ofNat 32 a := (rt.gpr _ (by decide)).trans h8
  refine wp_dp (op2_imm (enc_fact m hm)) fun t₁ v₁ => wp_dp (op2_imm (by decide)) fun t₂ v₂ =>
    wp_mov (op2_lsr (by decide)) fun t₃ v₃ => wp_mov (op2_imm (by decide)) fun t₄ v₄ =>
    wp_dp (op2_reg _ _) fun t₅ v₅ => ?_
  obtain r5 : Rest [.r1, .r9] s t₅ := rt.trans ((v₁.rest (by decide)).trans ((v₂.rest (by decide)).trans
    ((v₃.rest (by decide)).trans ((v₄.rest (by decide)).trans (v₅.rest (by decide))))))
  obtain g5 : t₅.gpr .r9 = maskB (decide (a = m + 1)) := by
    rw [v₅.gpr, dpVal, v₄.gpr, v₄.other _ (by decide), v₃.gpr, v₂.gpr, dpVal, v₁.gpr, dpVal, g8]
    exact mask_fact a ha m hm
  obtain m5 : t₅.mem = t.mem := by rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  refine str0_ok (hc.of_rest r5 (by decide)) (by simp only [MSK]; omega_using [hm]) fun t₆ v₆ => WP.block_nil ?_
  obtain m6' : t₆.mem = t.mem.writeW (State.addr b + BitVec.ofNat 64 (MSK + 4 * m)) (maskB (decide (a = m + 1))) := by
    rw [v₆.mem, g5, m5]
  refine ⟨r5.trans (v₆.rest _), ?_, fun c hc => ?_, fun k hk => ?_⟩
  · rw [m6']; exact ft.writeW (List.mem_cons_self ..) _
      (inM _ (by omega_using []) (by simp only [MSK]; omega_using [hm]))
  · rw [m6', Mem.readW_writeW_sep (Offset.sep _ (.inr (by simp only [MSK, IDF]; omega_using [hm])) (by simp only [IDF]; omega_using [hc])
      (by simp only [MSK]; omega_using [hm])) (by decide)]
    exact it c hc
  · rw [m6']
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [Mem.readW_writeW_sep (Offset.sep _ (.inl (by omega_using [hk])) (by simp only [MSK]; omega_using [hk, hm])
        (by simp only [MSK]; omega_using [hm])) (by decide)]
      exact kt k hk
    · exact Mem.readW_writeW_self32 _ _ _

/-! ## The tables -/

/-- The comb's tables at `T` in `s`: not wrapping around, readable, and their words. -/
structure TblAt (s : State) (T : BitVec 32) : Prop where
  fit : T.toNat + 39936 ≤ 2 ^ 32
  rd : InRegions (s.rd ++ s.wr) (State.addr T) 39936
  words : ∀ j < 26 * 192, s.mem.readW (State.addr T + BitVec.ofNat 64 (8 * j)) 64 = combWord j

/-- The region of the comb's tables at `T`. -/
abbrev TBL (T : BitVec 32) : Region := ⟨State.addr T, 39936⟩

theorem TblAt.of_frame {s t : State} {T : BitVec 32} {L : List Region} (h : TblAt s T)
    (hr : t.rd ++ t.wr = s.rd ++ s.wr) (hf : Frame L s.mem t.mem) (hd : ∀ r ∈ L, (TBL T).Disjoint r) :
    TblAt t T :=
  ⟨h.fit, hr ▸ h.rd, fun j hj => by
    rw [← h.words j hj]
    refine hf.readW (r := TBL T) ?_ hd (by decide)
    simp only [Region.Contains]
    rw [Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj])]
    omega_using [hj]⟩

theorem combLimb_lt (i m c k : Nat) : combLimb i m c k < 2 ^ 16 := Nat.mod_lt _ (by decide)

theorem combPackedAt_lt (q : Nat) : combPackedAt q < 2 ^ 32 := by
  obtain lo := combLimb_lt (q / 384) (q % 384 / 24) (q % 24 / 8) (2 * (q % 8))
  obtain hi := combLimb_lt (q / 384) (q % 384 / 24) (q % 24 / 8) (2 * (q % 8) + 1)
  unfold combPackedAt
  omega_using [lo, hi]

/-- Word `q` (of 32 bits) of the tables. -/
theorem tbl_read {m : Mem} {T : Addr}
    (hw : ∀ j < 26 * 192, m.readW (T + BitVec.ofNat 64 (8 * j)) 64 = combWord j) {q : Nat}
    (hq : q < 26 * 384) : m.readW (T + BitVec.ofNat 64 (4 * q)) 32 = BitVec.ofNat 32 (combPackedAt q) := by
  obtain lo := combPackedAt_lt (2 * (q / 2))
  obtain hi := combPackedAt_lt (2 * (q / 2) + 1)
  obtain w := hw (q / 2) (by omega_using [hq])
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have e : 4 * q = 8 * (q / 2) := by omega_using [h]
    rw [e, Mem.readW_lo32 w, combWord]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show 2 * (q / 2) = q by omega_using [h]] at lo ⊢
    omega_using [hi]
  · have e : T + BitVec.ofNat 64 (4 * q) = T + BitVec.ofNat 64 (8 * (q / 2)) + BitVec.ofNat 64 4 := by
      rw [Offset.add_add]; congr 2; omega_using [h]
    rw [e, Mem.readW_hi32 w, combWord]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show 2 * (q / 2) + 1 = q by omega_using [h]] at hi ⊢
    omega_using [lo]

/-- Limb `k` of coordinate `c` of entry `a` of table `j`: the identity's `[1, 1, 0]` for
`a = 0`. -/
def selLimb (j a c k : Nat) : Nat := (combCoord (Impl.Ed25519.Comb26.combCached j a) c).val / 2 ^ (16 * k) % 2 ^ 16

theorem selLimb_lt (j a c k : Nat) : selLimb j a c k < 2 ^ 16 := Nat.mod_lt _ (by decide)

theorem selLimb_succ (j m c k : Nat) : selLimb j (m + 1) c k = combLimb j m c k := rfl

private theorem selLimb_zero_fact : ∀ c < 3, ∀ k < 16,
    (combCoord ⟨1, 1, 0, 2⟩ c).val / 2 ^ (16 * k) % 2 ^ 16 = if c < 2 ∧ k = 0 then 1 else 0 := by
  decide

theorem selLimb_zero (j c k : Nat) (hc : c < 3) (hk : k < 16) :
    selLimb j 0 c k = if c < 2 ∧ k = 0 then 1 else 0 := by
  obtain e : Impl.Ed25519.Comb26.combCached j 0 = ⟨1, 1, 0, 2⟩ := by
    unfold Impl.Ed25519.Comb26.combCached; rfl
  rw [selLimb, e]
  exact selLimb_zero_fact c hc k hk

/-- Word `w` of coordinate `c` of entry `a` of table `j`: its limbs `2 w` and `2 w + 1`. -/
def selPacked (j a c w : Nat) : Nat := selLimb j a c (2 * w) + 2 ^ 16 * selLimb j a c (2 * w + 1)

theorem selPacked_lt (j a c w : Nat) : selPacked j a c w < 2 ^ 32 := by
  obtain lo := selLimb_lt j a c (2 * w)
  obtain hi := selLimb_lt j a c (2 * w + 1)
  unfold selPacked
  omega_using [lo, hi]

theorem selPacked_zero (j c w : Nat) (hc : c < 3) (hw : w < 8) :
    selPacked j 0 c w = if c < 2 ∧ w = 0 then 1 else 0 := by
  rw [selPacked, selLimb_zero j c _ hc (by omega_using [hw]), selLimb_zero j c _ hc (by omega_using [hw])]
  by_cases h : c < 2 ∧ w = 0
  · rw [ite_eq_left (show c < 2 ∧ 2 * w = 0 from ⟨h.1, by omega_using [h]⟩),
      ite_eq_right (show ¬(c < 2 ∧ 2 * w + 1 = 0) by omega_using []), ite_eq_left h]
    rfl
  · rw [ite_eq_right (show ¬(c < 2 ∧ 2 * w = 0) by omega_using [h]),
      ite_eq_right (show ¬(c < 2 ∧ 2 * w + 1 = 0) by omega_using []), ite_eq_right h]
    rfl

/-- A word's low limb, by shifting it to the top and back. -/
theorem unpack_lo {x y : Nat} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) :
    BitVec.ofNat 32 (x + 2 ^ 16 * y) <<< 16 >>> 16 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega_using [hx, hy]

/-- A word's high limb. -/
theorem unpack_hi {x y : Nat} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) :
    BitVec.ofNat 32 (x + 2 ^ 16 * y) >>> 16 = BitVec.ofNat 32 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega_using [hx, hy]

private theorem cand_fact (a m : Nat) (x w : BitVec 32) :
    x ||| (w &&& maskB (decide (a = m + 1))) = if a = m + 1 then x ||| w else x := by
  by_cases h : a = m + 1
  · rw [ite_eq_left h, maskB, ite_eq_left (decide_eq_true h), BitVec.and_allOnes]
  · rw [ite_eq_right h, maskB, ite_eq_right (by simp [h])]
    show x ||| (w &&& 0#32) = x
    rw [BitVec.and_zero, BitVec.or_zero]

/-! ## The selection -/

/-- The slots 4–6 the selection writes. -/
abbrev selR (b : BitVec 32) : Region := ⟨State.addr b + BitVec.ofNat 64 320, 192⟩

/-- What the selection of coordinate `c` reads: the workspace at `b`, coordinate `c` in
`r10`'s high half, over a position `p`, the table `j` at `r12`, and the masks of `a` in memory. -/
structure CoordCtx (b T : BitVec 32) (p j a c : Nat) (s : State) : Prop where
  ctx : Ctx b s
  r10 : s.gpr .r10 = BitVec.ofNat 32 (p + 65536 * c)
  r12 : s.gpr .r12 = T + BitVec.ofNat 32 (1536 * j + 32 * c)
  masks : MasksAt s.mem b a
  tbl : TblAt s T
  apart : (TBL T).Disjoint ⟨State.addr b, 8192⟩

private theorem accR_mem : ∀ w < 8, Impl.Ed25519.Arm.accR w ∈ [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8] := by decide

private theorem accR_ne : ∀ w < 8, ∀ w' < 8, w ≠ w' → Impl.Ed25519.Arm.accR w ≠ Impl.Ed25519.Arm.accR w' := by decide

private theorem accR_out : ∀ w < 8, Impl.Ed25519.Arm.accR w ∉ [Reg.r0, .r9, .r10, .r10, .r12, .lr] := by decide

private theorem accR_word : ∀ w < 8, ∀ r ∈ [Reg.r0, .r10, .r10, .r12, .lr], r ∉ [Reg.r9, Impl.Ed25519.Arm.accR w] := by
  decide

private theorem accR_other : ∀ w < 8, ∀ k < 8, w ≠ k → Impl.Ed25519.Arm.accR w ∉ [Reg.r9, Impl.Ed25519.Arm.accR k] := by
  decide

private theorem accR_reg : ∀ w < 8, ∀ r ∈ [Reg.r0, .r9, .r10, .r10, .r12, .lr], r ≠ Impl.Ed25519.Arm.accR w := by
  decide

private theorem accR_r0 : ∀ w < 8, Reg.r0 ∉ [Impl.Ed25519.Arm.accR w] := by decide

private theorem accR_init : ∀ k < 7, ∀ r ∈ [Impl.Ed25519.Arm.accR (k + 1)], r ∈ [Reg.r2, .r3, .r4, .r5, .r6, .r7, .r8] := by
  decide

private theorem accR_sub : ∀ w < 8, ∀ r ∈ [Reg.r9, Impl.Ed25519.Arm.accR w],
    r ∈ [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9] := by decide

/-- The address of word `w` of candidate `m + 1` of coordinate `c` of table `j`. -/
private theorem candAddr {T : BitVec 32} {j m c w : Nat} (fit : T.toNat + 39936 ≤ 2 ^ 32) (hj : j < 26)
    (hm : m < 16) (hc : c < 3) (hw : w < 8) :
    State.addr (T + BitVec.ofNat 32 (1536 * j + 32 * c) + BitVec.ofNat 32 (96 * m + 4 * w)) =
      State.addr T + BitVec.ofNat 64 (4 * (384 * j + 24 * m + 8 * c + w)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr_add (by omega_using [fit, hj, hm, hc, hw])]
  congr 2; omega_using []

/-- Word `w` of candidate `m + 1` of coordinate `c` of table `j`, packed. -/
private theorem candWord {j m c w : Nat} (hm : m < 16) (hc : c < 3) (hw : w < 8) :
    combPackedAt (384 * j + 24 * m + 8 * c + w) = selPacked j (m + 1) c w := by
  unfold combPackedAt selPacked
  rw [selLimb_succ, selLimb_succ, show (384 * j + 24 * m + 8 * c + w) / 384 = j by omega_using [hm, hc, hw],
    show (384 * j + 24 * m + 8 * c + w) % 384 / 24 = m by omega_using [hm, hc, hw],
    show (384 * j + 24 * m + 8 * c + w) % 24 / 8 = c by omega_using [hc, hw],
    show (384 * j + 24 * m + 8 * c + w) % 8 = w by omega_using [hw]]

/-- One word of a candidate: loaded, masked by `lr` and ORed into its accumulator. -/
theorem selectWord_ok {b T : BitVec 32} {p j a c m w : Nat} {s : State} (h : CoordCtx b T p j a c s)
    (hj : j < 26) (hc : c < 3) (hm : m < 16) (hw : w < 8) (hlr : s.gpr .lr = maskB (decide (a = m + 1))) :
    WP isa (.block [.ldr .r9 .r12 (96 * m + 4 * w), .dp .and .r9 .r9 (.reg .lr),
      .dp .orr (Impl.Ed25519.Arm.accR w) (Impl.Ed25519.Arm.accR w) (.reg .r9)]) s fun t =>
      t.gpr (Impl.Ed25519.Arm.accR w) = s.gpr (Impl.Ed25519.Arm.accR w) ||| (BitVec.ofNat 32 (selPacked j (m + 1) c w) &&& maskB (decide (a = m + 1))) ∧
      Rest [.r9, Impl.Ed25519.Arm.accR w] s t ∧ t.mem = s.mem := by
  obtain q_lt : 384 * j + 24 * m + 8 * c + w < 26 * 384 := by omega_using [hj, hm, hc, hw]
  refine wp_ldr (by omega_using [hm, hw]) (by rw [h.r12]; exact candAddr h.tbl.fit hj hm hc hw)
    (CallLay.inRegions_sub h.tbl.rd (by omega_using [hj, hm, hc, hw]) (by decide)) fun s₁ u₁ =>
    wp_dp (op2_reg _ _) fun s₂ u₂ => wp_dp (op2_reg _ _) fun s₃ u₃ => WP.block_nil ?_
  obtain hv := tbl_read h.tbl.words q_lt
  obtain ho := accR_out w hw
  refine ⟨?_, (u₁.rest (List.mem_cons_self ..)).trans ((u₂.rest (List.mem_cons_self ..)).trans
    (u₃.rest (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), by rw [u₃.mem, u₂.mem, u₁.mem]⟩
  rw [u₃.gpr, dpVal, u₂.other _ (by intro e; rw [e] at ho; exact ho (by decide)),
    u₁.other _ (by intro e; rw [e] at ho; exact ho (by decide)),
    u₂.gpr, dpVal, u₁.gpr, hv, candWord hm hc hw, u₁.other _ (by decide), hlr]

/-- The accumulators after the candidates below `n + 1`: the entry's word if its magnitude is one of
them, else the identity's. -/
def accVal (j a c n w : Nat) : Nat :=
  if 1 ≤ a ∧ a ≤ n then selPacked j a c w else if a = 0 ∧ c < 2 ∧ w = 0 then 1 else 0

/-- One candidate, `m + 1`: its mask into `lr`, then its eight words. -/
theorem selectCand_ok {b T : BitVec 32} {p j a c m : Nat} {s : State} (h : CoordCtx b T p j a c s)
    (hj : j < 26) (ha : a ≤ 16) (hc : c < 3) (hm : m < 16)
    (hacc : ∀ w < 8, s.gpr (Impl.Ed25519.Arm.accR w) = BitVec.ofNat 32 (accVal j a c m w)) :
    WP isa (.block (selectCand m)) s fun t =>
      (∀ w < 8, t.gpr (Impl.Ed25519.Arm.accR w) = BitVec.ofNat 32 (accVal j a c (m + 1) w)) ∧
      Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .lr] s t ∧ t.mem = s.mem := by
  unfold selectCand
  refine ldr0_ok h.ctx (by simp only [MSK]; omega_using [hm]) fun s₁ u₁ => ?_
  obtain h₁ : CoordCtx b T p j a c s₁ := ⟨h.ctx.of_rest (u₁.rest (ws := [.lr]) (by decide)) (by decide),
    (u₁.other _ (by decide)).trans h.r10, (u₁.other _ (by decide)).trans h.r12, by rw [u₁.mem]; exact h.masks,
    h.tbl.of_frame (by rw [u₁.rd, u₁.wr]) (L := []) (by rw [u₁.mem]; exact Frame.refl _ _) (by simp), h.apart⟩
  obtain lr₁ : s₁.gpr .lr = maskB (decide (a = m + 1)) := by rw [u₁.gpr]; exact h.masks.msk m hm
  refine WP.mono (wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) =>
      CoordCtx b T p j a c t ∧ t.gpr .lr = maskB (decide (a = m + 1)) ∧
      Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9] s₁ t ∧ t.mem = s₁.mem ∧
      ∀ w < 8, t.gpr (Impl.Ed25519.Arm.accR w) = BitVec.ofNat 32 (if w < k then accVal j a c (m + 1) w else accVal j a c m w))
    (fun (k : Nat) (t : State) hk ⟨ht, hl, rt, mt, gt⟩ => ?_) 8 le_rfl s₁
    ⟨h₁, lr₁, Rest.refl _ _, rfl, fun w hw => by
      have ho := accR_out w hw
      rw [ite_eq_right (by omega_using []), u₁.other _ (by intro e; rw [e] at ho; exact ho (by decide)), hacc w hw]⟩)
    fun t ⟨_, _, rt, mt, gt⟩ => ⟨fun w hw => by rw [gt w hw, ite_eq_left hw],
      (u₁.rest (by decide)).trans (rt.mono (by decide)), by rw [mt, u₁.mem]⟩
  refine WP.mono (selectWord_ok ht hj hc hm hk hl) fun u ⟨gu, ru, mu⟩ => ?_
  obtain nw := accR_word k hk
  refine ⟨⟨ht.ctx.of_rest ru (nw _ (by decide)), (ru.gpr _ (nw _ (by decide))).trans ht.r10,
      (ru.gpr _ (nw _ (by decide))).trans ht.r12, by rw [mu]; exact ht.masks,
      ht.tbl.of_frame (by rw [ru.rd, ru.wr]) (L := []) (by rw [mu]; exact Frame.refl _ _) (by simp), ht.apart⟩,
    (ru.gpr _ (nw _ (by decide))).trans hl, rt.trans (ru.mono (accR_sub k hk)), mu.trans mt, fun w hw => ?_⟩
  by_cases hwk : w = k
  · subst hwk
    rw [gu, gt w hw, ite_eq_right (by omega_using []), ite_eq_left (by omega_using []), cand_fact]
    unfold accVal
    by_cases e : a = m + 1
    · subst e
      rw [ite_eq_left rfl, ite_eq_right (show ¬(1 ≤ m + 1 ∧ m + 1 ≤ m) by omega_using []),
        ite_eq_right (show ¬(m + 1 = 0 ∧ c < 2 ∧ w = 0) by omega_using []),
        ite_eq_left (show 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 from ⟨by omega_using [], Nat.le_refl _⟩)]
      exact BitVec.zero_or
    · rw [ite_eq_right e]
      congr 1
      by_cases h1 : 1 ≤ a ∧ a ≤ m
      · rw [ite_eq_left h1, ite_eq_left (show 1 ≤ a ∧ a ≤ m + 1 from ⟨h1.1, by omega_using [h1]⟩)]
      · rw [ite_eq_right h1, ite_eq_right (show ¬(1 ≤ a ∧ a ≤ m + 1) by omega_using [e, h1])]
  · rw [ru.gpr _ (accR_other w hw k hk hwk), gt w hw]
    by_cases hlt : w < k
    · rw [ite_eq_left hlt, ite_eq_left (by omega_using [hlt])]
    · rw [ite_eq_right hlt, ite_eq_right (by omega_using [hlt, hwk])]

private theorem coord_end : ∀ c < 3, (BitVec.ofNat 32 (c + 1) - (3 : BitVec 32) == 0) = decide (c + 1 = 3) := by
  decide

private theorem coord_hi {p c : Nat} (hp : p ≤ 260) (hc : c ≤ 3) :
    BitVec.ofNat 32 (p + 65536 * c) >>> 16 = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega_using [hp, hc]

/-- The position does not reach the slot's address. -/
private theorem coord_slot {p c : Nat} (hp : p ≤ 260) (hc : c < 3) :
    BitVec.ofNat 32 (p + 65536 * c) >>> 10 = BitVec.ofNat 32 (64 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega_using [hp, hc]

/-- Coordinate `c` of entry `a` of table `j` into slot `4 + c`. -/
theorem selectCoord_ok {b T : BitVec 32} {p j a c : Nat} {s : State} (h : CoordCtx b T p j a c s)
    (hp : p ≤ 260) (hj : j < 26) (ha : a ≤ 16) (hc : c < 3) :
    WP isa (.block selectCoord) s fun t =>
      isa.eval .ne t = some (decide (c + 1 ≠ 3)) ∧
      Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12, .lr] s t ∧
      Frame [⟨State.addr b + BitVec.ofNat 64 (320 + 64 * c), 64⟩] s.mem t.mem ∧
      t.gpr .r10 = BitVec.ofNat 32 (p + 65536 * (c + 1)) ∧
      t.gpr .r12 = T + BitVec.ofNat 32 (1536 * j + 32 * (c + 1)) ∧
      ∀ k < 16, wd t.mem (State.addr b) (320 + 64 * c + 4 * k) = selLimb j a c k := by
  have fit := h.ctx.fit
  obtain e10 : ∀ d, d + 64 * c < 4096 → State.addr (b + BitVec.ofNat 32 (64 * c) + BitVec.ofNat 32 d) =
      State.addr b + BitVec.ofNat 64 (d + 64 * c) := fun d hd => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr_add (by omega_using [fit, hd]), Nat.add_comm (64 * c)]
  let SR : Region := ⟨State.addr b + BitVec.ofNat 64 (320 + 64 * c), 64⟩
  unfold selectCoord
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  -- The identity's limb, and zero in the other accumulators.
  refine wp_dp (op2_lsr (by decide)) fun s₀ u₀ => ?_
  obtain h₀ : CoordCtx b T p j a c s₀ := ⟨h.ctx.of_rest (u₀.rest (ws := [.lr]) (by decide)) (by decide),
    (u₀.other _ (by decide)).trans h.r10, (u₀.other _ (by decide)).trans h.r12, by rw [u₀.mem]; exact h.masks,
    h.tbl.of_frame (by rw [u₀.rd, u₀.wr]) (L := []) (by rw [u₀.mem]; exact Frame.refl _ _) (by simp), h.apart⟩
  obtain l₀ : s₀.gpr .lr = b + BitVec.ofNat 32 (64 * c) := by
    rw [u₀.gpr, dpVal, h.ctx.r0, h.r10, coord_slot hp hc]
  refine wp_ldr (a := State.addr b + BitVec.ofNat 64 (IDF + 64 * c)) (by decide)
    (by rw [l₀]; exact e10 IDF (by simp only [IDF]; omega_using [hc]))
    (in_base (List.mem_append_right _ h₀.ctx.wr) (by simp only [IDF]; omega_using [hc])
      (by simp only [IDF]; omega_using [hc])) fun s₁ u₁ => ?_
  obtain h₁ : CoordCtx b T p j a c s₁ := ⟨h₀.ctx.of_rest (u₁.rest (ws := [.r1]) (by decide)) (by decide),
    (u₁.other _ (by decide)).trans h₀.r10, (u₁.other _ (by decide)).trans h₀.r12, by rw [u₁.mem]; exact h₀.masks,
    h₀.tbl.of_frame (by rw [u₁.rd, u₁.wr]) (L := []) (by rw [u₁.mem]; exact Frame.refl _ _) (by simp), h₀.apart⟩
  rw [List.map_eq_flatMap]
  refine WP.block_nil (WP.mono (wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) =>
      CoordCtx b T p j a c t ∧ Rest [.r2, .r3, .r4, .r5, .r6, .r7, .r8] s₁ t ∧ t.mem = s₁.mem ∧
      ∀ w < 8, w ≤ k → t.gpr (Impl.Ed25519.Arm.accR w) = BitVec.ofNat 32 (accVal j a c 0 w))
    (fun (k : Nat) (t : State) hk ⟨ht, rt, mt, gt⟩ => ?_) 7 le_rfl s₁
    ⟨h₁, Rest.refl _ _, rfl, fun w hw h0 => by
      rw [show w = 0 by omega_using [h0]]
      show s₁.gpr .r1 = _
      rw [u₁.gpr, h₀.masks.idf c hc, accVal, ite_eq_right (show ¬(1 ≤ a ∧ a ≤ 0) by omega_using [])]
      by_cases hz : a = 0 ∧ c < 2
      · rw [ite_eq_left hz, ite_eq_left ⟨hz.1, hz.2, rfl⟩]
      · rw [ite_eq_right hz, ite_eq_right (fun h' => hz ⟨h'.1, h'.2.1⟩)]⟩) fun t ⟨ht, rt, mt, gt⟩ => ?_)
  · refine wp_mov (op2_imm (by decide)) fun t₁ v₁ => WP.block_nil ?_
    obtain nr := accR_reg (k + 1) (by omega_using [hk])
    refine ⟨⟨ht.ctx.of_rest (v₁.rest (ws := [Impl.Ed25519.Arm.accR (k + 1)]) (List.mem_singleton_self _))
        (accR_r0 _ (by omega_using [hk])),
      (v₁.other _ (nr _ (by decide))).trans ht.r10, (v₁.other _ (nr _ (by decide))).trans ht.r12,
      by rw [v₁.mem]; exact ht.masks,
      ht.tbl.of_frame (by rw [v₁.rd, v₁.wr]) (L := []) (by rw [v₁.mem]; exact Frame.refl _ _) (by simp), ht.apart⟩,
      rt.trans ((v₁.rest (ws := [Impl.Ed25519.Arm.accR (k + 1)]) (List.mem_singleton_self _)).mono (accR_init k hk)),
      by rw [v₁.mem, mt], fun w hw hwk => ?_⟩
    rcases Nat.lt_or_ge w (k + 1) with hlt | hge
    · rw [v₁.other _ (accR_ne w hw (k + 1) (by omega_using [hk]) (by omega_using [hlt]))]
      exact gt w hw (by omega_using [hlt])
    · rw [show w = k + 1 by omega_using [hge, hwk], v₁.gpr, accVal,
        ite_eq_right (show ¬(1 ≤ a ∧ a ≤ 0) by omega_using []), ite_eq_right (show ¬(a = 0 ∧ c < 2 ∧ k + 1 = 0) by omega_using [])]
      rfl
  -- The candidates.
  refine WP.mono (wp_range_flatMap (M := isa) (fun (m : Nat) (t' : State) =>
      CoordCtx b T p j a c t' ∧ Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .lr] t t' ∧ t'.mem = t.mem ∧
      ∀ w < 8, t'.gpr (Impl.Ed25519.Arm.accR w) = BitVec.ofNat 32 (accVal j a c m w))
    (fun (m : Nat) (t' : State) hm ⟨ht', rt', mt', gt'⟩ => ?_) 16 le_rfl t
    ⟨ht, Rest.refl _ _, rfl, fun w hw => gt w hw (by omega_using [hw])⟩) fun u ⟨hu, ru, mu, gu⟩ => ?_
  · exact WP.mono (selectCand_ok ht' hj ha hc hm gt') fun v ⟨gv, rv, mv⟩ =>
      ⟨⟨ht'.ctx.of_rest rv (by decide), (rv.gpr _ (by decide)).trans ht'.r10, (rv.gpr _ (by decide)).trans ht'.r12,
        by rw [mv]; exact ht'.masks,
        ht'.tbl.of_frame (by rw [rv.rd, rv.wr]) (L := []) (by rw [mv]; exact Frame.refl _ _) (by simp), ht'.apart⟩,
        rt'.trans rv, mv.trans mt', gv⟩
  -- The selected words.
  obtain sel : ∀ w < 8, accVal j a c 16 w = selPacked j a c w := fun w hw => by
    unfold accVal
    rcases Nat.eq_zero_or_pos a with a0 | apos
    · subst a0
      rw [ite_eq_right (show ¬(1 ≤ 0 ∧ 0 ≤ 16) by omega_using []), selPacked_zero j c w hc hw]
      by_cases hcw : c < 2 ∧ w = 0
      · rw [ite_eq_left ⟨rfl, hcw⟩, ite_eq_left hcw]
      · rw [ite_eq_right (fun h => hcw h.2), ite_eq_right hcw]
    · rw [ite_eq_left ⟨apos, ha⟩]
  -- The unpacking.
  refine wp_dp (op2_lsr (by decide)) fun u' uu => WP.block_nil ?_
  obtain ru' : Rest [.lr] u u' := uu.rest (by decide)
  obtain lu' : u'.gpr .lr = b + BitVec.ofNat 32 (64 * c) := by
    rw [uu.gpr, dpVal, hu.ctx.r0, hu.r10, coord_slot hp hc]
  refine WP.mono (wp_range_flatMap (M := isa) (fun (w : Nat) (v : State) =>
      Ctx b v ∧ v.gpr .lr = b + BitVec.ofNat 32 (64 * c) ∧
      Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9] u' v ∧ Frame [SR] u.mem v.mem ∧
      (∀ w' < 8, w ≤ w' → v.gpr (Impl.Ed25519.Arm.accR w') = BitVec.ofNat 32 (selPacked j a c w')) ∧
      ∀ k < 2 * w, wd v.mem (State.addr b) (320 + 64 * c + 4 * k) = selLimb j a c k)
    (fun (w : Nat) (v : State) hw ⟨hv, vlr, rv, fv, gv, lv⟩ => ?_) 8 le_rfl u'
    ⟨hu.ctx.of_rest ru' (by decide), lu', Rest.refl _ _, by rw [uu.mem]; exact Frame.refl _ _,
      fun w' hw' _ => by rw [uu.other _ (accR_reg w' hw' _ (by decide)).symm, gu w' hw', sel w' hw'],
      fun k hk => absurd hk (by omega_using [])⟩) fun v ⟨hv, _, rv, fv, _, lv⟩ => ?_
  · obtain lo := selLimb_lt j a c (2 * w)
    obtain hi := selLimb_lt j a c (2 * w + 1)
    obtain ho := accR_out w hw
    obtain gw := gv w hw le_rfl
    refine wp_mov (op2_lsl (by decide)) fun v₁ x₁ => wp_mov (op2_lsr (by decide)) fun v₂ x₂ => ?_
    refine wp_str (a := State.addr b + BitVec.ofNat 64 (320 + 64 * c + 4 * (2 * w))) (by omega_using [hw])
      (by rw [x₂.other _ (by decide), x₁.other _ (by decide), vlr, e10 _ (by omega_using [hw, hc])]; congr 2; omega_using [])
      (by rw [x₂.wr, x₁.wr]; exact in_base hv.wr (by omega_using [hw, hc]) (by omega_using [hw, hc])) fun v₃ x₃ => ?_
    refine wp_mov (op2_lsr (by decide)) fun v₄ x₄ => ?_
    refine wp_str (a := State.addr b + BitVec.ofNat 64 (320 + 64 * c + 4 * (2 * w + 1))) (by omega_using [hw])
      (by rw [x₄.other _ (accR_reg w hw _ (by decide)), x₃.gpr, x₂.other _ (by decide),
            x₁.other _ (by decide), vlr, e10 _ (by omega_using [hw, hc])]; congr 2; omega_using [])
      (by rw [x₄.wr, x₃.wr, x₂.wr, x₁.wr]; exact in_base hv.wr (by omega_using [hw, hc]) (by omega_using [hw, hc]))
      fun v₅ x₅ => WP.block_nil ?_
    obtain m5 : v₅.mem = (v.mem.writeW (State.addr b + BitVec.ofNat 64 (320 + 64 * c + 4 * (2 * w)))
        (BitVec.ofNat 32 (selLimb j a c (2 * w)))).writeW (State.addr b + BitVec.ofNat 64 (320 + 64 * c + 4 * (2 * w + 1)))
        (BitVec.ofNat 32 (selLimb j a c (2 * w + 1))) := by
      rw [x₅.mem, x₄.gpr, x₃.gpr, x₂.other _ (accR_reg w hw .r9 (by decide)).symm,
        x₁.other _ (accR_reg w hw .r9 (by decide)).symm, gw, selPacked, unpack_hi lo hi, x₄.mem, x₃.mem,
        x₂.gpr, x₁.gpr, gw, selPacked, unpack_lo lo hi, x₂.mem, x₁.mem]
    obtain r5w : Rest [.r9, Impl.Ed25519.Arm.accR w] v v₅ :=
      (x₁.rest (List.mem_cons_self ..)).trans ((x₂.rest (List.mem_cons_self ..)).trans ((x₃.rest _).trans
        ((x₄.rest (List.mem_cons_of_mem _ (List.mem_singleton_self _))).trans (x₅.rest _))))
    obtain r5 : Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9] v v₅ := r5w.mono (accR_sub w hw)
    refine ⟨hv.of_rest r5 (by decide), (r5.gpr _ (by decide)).trans vlr, rv.trans r5, ?_, fun w' hw' hww => ?_, fun k hk => ?_⟩
    · rw [m5]
      exact (fv.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega_using []) (by omega_using [hw])
        (by omega_using [hc]))).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega_using [])
        (by omega_using [hw]) (by omega_using [hc]))
    · rw [r5w.gpr _ (accR_other w' hw' w hw (by omega_using [hww]))]
      exact gv w' hw' (by omega_using [hww])
    · rw [m5]
      rcases (by omega_using [hk] : k < 2 * w ∨ k = 2 * w ∨ k = 2 * w + 1) with hk' | rfl | rfl
      · rw [wd_write_other _ _ _ (by omega_using [hk']) (by omega_using [hk', hw, hc]) (by omega_using [hw, hc]),
          wd_write_other _ _ _ (by omega_using [hk']) (by omega_using [hk', hw, hc]) (by omega_using [hw, hc])]
        exact lv k hk'
      · rw [wd_write_other _ _ _ (by omega_using []) (by omega_using [hw, hc]) (by omega_using [hw, hc]), wd_write_self,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo (by decide))]
      · rw [wd_write_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (by decide))]
  -- The pointers and the counter.
  obtain v10 : v.gpr .r10 = BitVec.ofNat 32 (p + 65536 * c) :=
    (rv.gpr _ (by decide)).trans ((uu.other _ (by decide)).trans hu.r10)
  obtain v12 : v.gpr .r12 = T + BitVec.ofNat 32 (1536 * j + 32 * c) :=
    (rv.gpr _ (by decide)).trans ((uu.other _ (by decide)).trans hu.r12)
  refine wp_dp (op2_imm (by decide)) fun w₁ y₁ => wp_dp (op2_imm (by decide)) fun w₂ y₂ =>
    wp_mov (op2_lsr (by decide)) fun w₃ y₃ => wp_cmp (op2_imm (by decide)) fun w fw zw => WP.block_nil ?_
  obtain g₂ : w₂.gpr .r10 = BitVec.ofNat 32 (p + 65536 * (c + 1)) := by
    rw [y₂.gpr, dpVal, y₁.other _ (by decide), v10,
      show (0x10000 : BitVec 32) = BitVec.ofNat 32 65536 from rfl, ← BitVec.ofNat_add, Nat.add_assoc,
      ← Nat.mul_succ]
  obtain g9 : w₃.gpr .r9 = BitVec.ofNat 32 (c + 1) := by rw [y₃.gpr, g₂, coord_hi hp hc]
  refine ⟨?_, ?_, ?_, by rw [fw.gpr, y₃.other _ (by decide), g₂], ?_, fun k hk => ?_⟩
  · rw [eval_ne, zw, g9, coord_end c hc]
    by_cases e : c + 1 = 3 <;> simp [e]
  · exact (u₀.rest (by decide)).trans ((u₁.rest (by decide)).trans ((rt.mono (by decide)).trans
      ((ru.mono (by decide)).trans ((ru'.mono (by decide)).trans ((rv.mono (by decide)).trans
      ((y₁.rest (by decide)).trans ((y₂.rest (by decide)).trans ((y₃.rest (by decide)).trans (fw.rest _)))))))))
  · rw [fw.mem, y₃.mem, y₂.mem, y₁.mem, ← u₀.mem, ← u₁.mem, ← mt, ← mu]; exact fv
  · rw [fw.gpr, y₃.other _ (by decide), y₂.other _ (by decide), y₁.gpr, dpVal, v12, BitVec.add_assoc,
      show (32 : BitVec 32) = BitVec.ofNat 32 32 from rfl, ← BitVec.ofNat_add]; congr 2
  · rw [fw.mem, y₃.mem, y₂.mem, y₁.mem]; exact lv k (by omega_using [hk])

/-- The masks survive a write of slot `4 + c`. -/
theorem MasksAt.of_slot {m m' : Mem} {b : BitVec 32} {a c : Nat} (h : MasksAt m b a)
    (hf : Frame [⟨State.addr b + BitVec.ofNat 64 (320 + 64 * c), 64⟩] m m') (hc : c < 3) : MasksAt m' b a := by
  obtain rd : ∀ d, 2880 ≤ d → d + 4 ≤ 8192 →
      m'.readW (State.addr b + BitVec.ofNat 64 d) 32 = m.readW (State.addr b + BitVec.ofNat 64 d) 32 :=
    fun d h1 h2 => BitVec.eq_of_toNat_eq (wd_frame hf fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (.inr (by omega_using [h1, hc])) (by omega_using [h2]) (by omega_using [hc]))
  exact ⟨fun k hk => (rd _ (by simp only [MSK]; omega_using []) (by simp only [MSK]; omega_using [hk])).trans
      (h.msk k hk),
    fun c' hc' => (rd _ (by simp only [IDF]; omega_using []) (by simp only [IDF]; omega_using [hc'])).trans
      (h.idf c' hc')⟩

private theorem tbl_fact (p : Nat) (hp : p ≤ 260) : ((205 : BitVec 16).setWidth 32 * BitVec.ofNat 32 p) >>> 11 *
    (1536 : BitVec 16).setWidth 32 = BitVec.ofNat 32 (1536 * (p / 10) + 32 * 0) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show (205 : BitVec 16).toNat = 205 from rfl,
    show (1536 : BitVec 16).toNat = 1536 from rfl]
  obtain hd : 205 * p / 2048 = p / 10 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega), show 205 % 2 ^ 32 = 205 from rfl,
    Nat.mod_eq_of_lt (show 205 * p < 2 ^ 32 by omega), show 2 ^ 11 = 2048 from rfl, hd,
    show 1536 % 2 ^ 32 = 1536 from rfl]
  omega

/-- The digit's entry of table `j` into slots 4–6. -/
theorem combSelect_ok {b T : BitVec 32} {j a : Nat} {s : State} (hc : Ctx b s) (hj : j < 26) (ha : a ≤ 16)
    (hT : TblAt s T) (hsym : s.syms combSym = T) (apart : (TBL T).Disjoint ⟨State.addr b, 8192⟩)
    (h8 : s.gpr .r8 = BitVec.ofNat 32 a) (hp : ∃ p, s.gpr .r10 = BitVec.ofNat 32 p ∧ p ≤ 260 ∧ p / 10 = j) :
    WP isa combSelect s fun t =>
      Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r12, .lr] s t ∧
      Frame [MSKR b, IDFR b, selR b] s.mem t.mem ∧
      ∀ q < 48, wd t.mem (State.addr b) (320 + 4 * q) = selLimb j a (q / 16) (q % 16) := by
  obtain ⟨p, hp10, hp, hpj⟩ := hp
  have fit := hc.fit
  unfold combSelect
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (combMasks_ok hc ha h8) fun s₁ ⟨r1, f1, m1⟩ sy1 => ?_
  unfold tblAddr
  refine WP.cons (s' := s₁.setReg .r12 (s₁.syms combSym)) rfl ?_
  obtain u₁ := Upd.setReg s₁ .r12 (s₁.syms combSym)
  refine wp_movw fun s₂ u₂ => wp_mul fun s₃ u₃ => wp_mov (op2_lsr (by decide)) fun s₄ u₄ =>
    wp_movw fun s₅ u₅ => wp_mul fun s₆ u₆ => wp_dp (op2_reg _ _) fun s₇ u₇ => WP.block_nil ?_
  obtain r7 : Rest [.r1, .r9, .r12] s s₇ := (r1.mono (by decide)).trans ((u₁.rest (by decide)).trans
    ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
    ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide))))))))
  obtain m7 : s₇.mem = s₁.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain g12 : s₇.gpr .r12 = T + BitVec.ofNat 32 (1536 * j + 32 * 0) := by
    rw [u₇.gpr, dpVal, u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, sy1, hsym, u₆.gpr,
      u₅.gpr, u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.other _ (by decide),
      (r1.gpr _ (by decide)).trans hp10, tbl_fact p hp, hpj]
  obtain C₀ : CoordCtx b T p j a 0 s₇ :=
    ⟨hc.of_rest r7 (by decide), (r7.gpr _ (by decide)).trans hp10, g12, by rw [m7]; exact m1,
      hT.of_frame (by rw [r7.rd, r7.wr]) (by rw [m7]; exact f1) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact apart.sub_right (Offset.sub_base _ (by decide))
        · exact apart.sub_right (Offset.sub_base _ (by decide))), apart⟩
  refine WP.seq (WP.mono (Q := fun (t : State) => t.gpr .r10 = BitVec.ofNat 32 (p + 65536 * 3) ∧
      Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12, .lr] s t ∧
      Frame [MSKR b, IDFR b, selR b] s.mem t.mem ∧
      ∀ q < 48, wd t.mem (State.addr b) (320 + 4 * q) = selLimb j a (q / 16) (q % 16)) ?_
    fun t ⟨t10, rt, ft, lt⟩ => ?_)
  rotate_left
  · refine wp_dp (op2_imm (by decide)) fun v uv => WP.block_nil ?_
    refine ⟨⟨fun r hr => ?_, by rw [uv.rd, rt.rd], by rw [uv.wr, rt.wr], by rw [uv.sp, rt.sp]⟩,
      by rw [uv.mem]; exact ft, by rw [uv.mem]; exact lt⟩
    by_cases e : r = .r10
    · subst e
      rw [uv.gpr, dpVal, t10, hp10, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    · rw [uv.other _ e, rt.gpr _ (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h] at hr e)]
  apply WP.loop (fun (n : Nat) (t : State) => 0 < n ∧ n ≤ 3 ∧ CoordCtx b T p j a (3 - n) t ∧
      Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12, .lr] s t ∧
      Frame [MSKR b, IDFR b, selR b] s.mem t.mem ∧
      ∀ q < 16 * (3 - n), wd t.mem (State.addr b) (320 + 4 * q) = selLimb j a (q / 16) (q % 16)) (n := 3)
  · intro n t ⟨hn0, hn, ht, rt, ft, lt⟩
    obtain hc3 : 3 - n < 3 := by omega_using [hn0]
    refine WP.mono (selectCoord_ok ht hp hj ha hc3) fun u ⟨ue, ru, fu, u10, u12, lu⟩ => ?_
    obtain fu' : Frame [MSKR b, IDFR b, selR b] t.mem u.mem := fu.sub fun r hr =>
      ⟨selR b, by simp only [List.mem_cons, List.not_mem_nil, or_false, or_true],
        by rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by omega_using []) (by omega_using [hc3])⟩
    obtain lu' : ∀ q < 16 * (3 - n + 1), wd u.mem (State.addr b) (320 + 4 * q) = selLimb j a (q / 16) (q % 16) :=
      fun q hq => by
        rcases (by omega_using [hq] : q < 16 * (3 - n) ∨ 16 * (3 - n) ≤ q) with hq' | hq'
        · rw [wd_frame fu fun r hr => by
            rw [List.mem_singleton.mp hr]
            exact Offset.disjoint _ (.inl (by omega_using [hq'])) (by omega_using [hq', hc3]) (by omega_using [hc3])]
          exact lt q hq'
        · obtain e := lu (q - 16 * (3 - n)) (by omega_using [hq, hq'])
          rwa [show 320 + 64 * (3 - n) + 4 * (q - 16 * (3 - n)) = 320 + 4 * q by omega_using [hq'],
            show 3 - n = q / 16 by omega_using [hq, hq'], show q - 16 * (q / 16) = q % 16 by omega_using []] at e
    obtain C : CoordCtx b T p j a (3 - n + 1) u :=
      ⟨ht.ctx.of_rest ru (by decide), u10, u12, ht.masks.of_slot fu hc3,
        ht.tbl.of_frame (by rw [ru.rd, ru.wr]) fu (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact apart.sub_right (Offset.sub_base _ (by omega_using [hc3]))),
        apart⟩
    by_cases hn1 : n = 1
    · subst hn1
      refine Or.inl ⟨by rw [ue]; rfl, u10, rt.trans ru, ft.trans fu', fun q hq => lu' q (by omega_using [hq])⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 3 - n + 1 ≠ 3 by omega_using [hn1, hn0], ne_eq,
        not_false_eq_true, decide_true], n - 1, by omega_using [hn0], by omega_using [hn0, hn1], by omega_using [hn],
        ?_, rt.trans ru, ft.trans fu', ?_⟩
      · rw [show 3 - (n - 1) = 3 - n + 1 by omega_using [hn0, hn]]; exact C
      · rw [show 3 - (n - 1) = 3 - n + 1 by omega_using [hn0, hn]]; exact lu'
  · exact ⟨by decide, le_rfl, C₀, r7.mono (by decide), by
      rw [m7]; exact f1.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp,
      fun q hq => absurd hq (by omega_using [])⟩

end VG.Proof.Ed25519.Arm

namespace VG.Proof.Ed25519.Arm

open VG VG.Arm VG.Impl.Ed25519 VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm VG.Proof.Ed25519 Edwards

variable {umaal : Bool}

/-! ## Limbs and slots -/

theorem val16_digits16 (v : Nat) : ∀ n, val16 (fun k => v / 2 ^ (16 * k) % 2 ^ 16) n = v % 2 ^ (16 * n)
  | 0 => by simp [val16, Nat.mod_one]
  | n + 1 => by
    rw [val16_succ, val16_digits16 v n, show 16 * (n + 1) = 16 * n + 16 by omega_using [], Nat.pow_add,
      Nat.mod_mul]

/-- The selected entry's coordinate `c` in slot `4 + c`, with limbs below `2¹⁶`. -/
theorem sel_env {m : Mem} {b : BitVec 32} {j a : Nat}
    (h : ∀ q < 48, wd m (State.addr b) (320 + 4 * q) = selLimb j a (q / 16) (q % 16))
    (sl : Slot) (c : Nat) (hc : c < 3) (hs : sl.val = 4 + c) :
    env m b sl = combCoord (Comb26.combCached j a) c ∧ Lim m (State.addr b) (offset sl) := by
  obtain hl : ∀ k < 16, limb m (State.addr b) (offset sl) k = selLimb j a c k := fun k hk => by
    obtain e := h (16 * c + k) (by omega_using [hc, hk])
    rw [show (16 * c + k) / 16 = c by omega_using [hk], show (16 * c + k) % 16 = k by omega_using [hk],
      show 320 + 4 * (16 * c + k) = offset sl + 4 * k by simp only [offset, hs]; omega_using []] at e
    exact e
  refine ⟨?_, fun k hk => by rw [hl k hk]; exact selLimb_lt _ _ _ _⟩
  obtain hv : V m (State.addr b) (offset sl) = (combCoord (Comb26.combCached j a) c).val := by
    rw [V, val16_congr hl]
    unfold selLimb
    rw [val16_digits16, Nat.mod_eq_of_lt (Nat.lt_trans (combCoord (Comb26.combCached j a) c).isLt (by decide))]
  simp only [env, FS, hv, VG.Proof.X25519.toFe_self]

/-- The slots apart from `R` are as they were. -/
theorem env_frame {m m' : Mem} {b : BitVec 32} {R : Region} (hf : Frame [R] m m') (sl : Slot)
    (hd : ∀ k < 16, (⟨State.addr b + BitVec.ofNat 64 (offset sl + 4 * k), 4⟩ : Region).Disjoint R) :
    env m' b sl = env m b sl ∧ (Lim m (State.addr b) (offset sl) → Lim m' (State.addr b) (offset sl)) := by
  obtain hl : ∀ k < 16, limb m' (State.addr b) (offset sl) k = limb m (State.addr b) (offset sl) k :=
    fun k hk => wd_frame hf fun r hr => by rw [List.mem_singleton.mp hr]; exact hd k hk
  exact ⟨by simp only [env, FS, V, val16_congr hl], fun h k hk => by rw [hl k hk]; exact h k hk⟩

/-- The region `[d, d + n)` of the workspace is apart from slot `sl` unless they meet. -/
theorem slot_apart {b : BitVec 32} (sl : Slot) {d n : Nat} (h : d + n ≤ offset sl ∨ offset sl + 64 ≤ d)
    (hn : d + n ≤ 8192) :
    ∀ k < 16, (⟨State.addr b + BitVec.ofNat 64 (offset sl + 4 * k), 4⟩ : Region).Disjoint
      ⟨State.addr b + BitVec.ofNat 64 d, n⟩ := fun k hk =>
  Offset.disjoint _ (by omega_using [h, hk]) (by simp only [offset] at h ⊢; have := sl.isLt; omega_using [hk]) (by omega_using [hn])

/-! ## The addition -/

/-- What `addAffineOps` computes, from the point's coordinates and the cached entry's. -/
def mixedResult (x y z t q₀ q₁ q₂ : Spec.X25519.Fe) : Spec.Ed25519.Point :=
  let a := (y - x) * q₀
  let b := (y + x) * q₁
  let c := t * q₂
  let dd := z + z
  ⟨(b - a) * (dd - c), (dd + c) * (b + a), (dd - c) * (dd + c), (b - a) * (b + a)⟩

theorem mixedResult_eq (p q : Spec.Ed25519.Point) (hz : q.Z = 1) :
    mixedResult p.X p.Y p.Z p.T (q.Y - q.X) (q.Y + q.X) (q.T * 2 * Spec.Ed25519.d) =
      Spec.Ed25519.pointAdd p q := by
  simp only [mixedResult, Spec.Ed25519.pointAdd, hz]
  congr 1 <;> grind

theorem addAffineOps_formula (e : Env) :
    point (evalOps addAffineOps e) 0 1 2 3 = mixedResult (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) :=
  rfl

/-! ## The step -/

/-- The regions a step writes: the sign's mask, the masks, the identity's limbs and the field
area. -/
abbrev stepRegions (b : BitVec 32) : List Region :=
  [⟨State.addr b + BitVec.ofNat 64 56, 4⟩, MSKR b, IDFR b, FA b]

theorem stepRegions_keep {b : BitVec 32} {s t : State} (hr : Rest powersClob s t)
    (hf : Frame (stepRegions b) s.mem t.mem) : PointKeep b s t :=
  ⟨hr, hf.sub fun r hr => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Offset.sub _ (by decide) (by decide)⟩⟩

/-- Before the step of chunk `i` (at bit `5 i`), with the accumulator at `[v]B`. -/
structure StepInv (s₀ : State) (b T : BitVec 32) (S i : Nat) (v : ℤ) (s : State) : Prop where
  ctx : Ctx b s
  r10 : s.gpr .r10 = BitVec.ofNat 32 (5 * i)
  lim : AllLim s.mem b
  zero : env s.mem b 21 = 0
  acc : Rep (point (env s.mem b) 0 1 2 3) (v • baseAff)
  keep : PointKeep b s₀ s
  bits : BitAt s.mem b S
  syms : s.syms combSym = T

/-- What the passes never change: the tables, apart from the workspace. -/
structure CombEnv (s₀ : State) (b T : BitVec 32) : Prop where
  tbl : TblAt s₀ T
  apart : (TBL T).Disjoint ⟨State.addr b, 8192⟩

/-- Whether another step of the pass follows that of chunk `i`: none after bit 245 (chunk 49,
the odd chunks' last) and 250 (chunk 50, the even chunks' last). -/
def stepMore (i : Nat) : Bool := decide (5 * (i + 2) / 10 + 5 * (i + 2) % 2 ≠ 26)

/-- The slots apart from the regions `rs` are as they were. -/
theorem env_frameL {m m' : Mem} {b : BitVec 32} {rs : List Region} (hf : Frame rs m m') (sl : Slot)
    (hd : ∀ k < 16, ∀ r ∈ rs, (⟨State.addr b + BitVec.ofNat 64 (offset sl + 4 * k), 4⟩ : Region).Disjoint r) :
    env m' b sl = env m b sl ∧ (Lim m (State.addr b) (offset sl) → Lim m' (State.addr b) (offset sl)) := by
  obtain hl : ∀ k < 16, limb m' (State.addr b) (offset sl) k = limb m (State.addr b) (offset sl) k :=
    fun k hk => wd_frame hf (hd k hk)
  exact ⟨by simp only [env, FS, V, val16_congr hl], fun h k hk => by rw [hl k hk]; exact h k hk⟩

private theorem next_fact : ∀ i < 51, BitVec.ofNat 32 (5 * i) + (10 : BitVec 32) = BitVec.ofNat 32 (5 * (i + 2)) ∧
    (((205 : BitVec 16).setWidth 32 * BitVec.ofNat 32 (5 * (i + 2))) >>> 11 +
      (BitVec.ofNat 32 (5 * (i + 2)) &&& (1 : BitVec 32)) - (26 : BitVec 32) == 0) = !stepMore i := by decide

private theorem slot_cases : ∀ sl : Slot, sl.val = 4 ∨ sl.val = 5 ∨ sl.val = 6 ∨
    sl.val < 4 ∨ 7 ≤ sl.val := by decide

private theorem swap_low : ∀ i : Slot, (i.val < 4 ∨ 8 ≤ i.val) →
    swapSlot 4 5 true (swapSlot 6 7 true i) = i := by decide

/-- The negation's exchanges leave the slots outside 4–7 alone. -/
theorem swapNeg_low (sw : Bool) (e : Env) (i : Slot) (hi : i.val < 4 ∨ 8 ≤ i.val) :
    swapEnvs [(4, 5), (6, 7)] sw e i = e i := by
  cases sw
  · rfl
  · exact congrArg e (swap_low i hi)

theorem swapNeg_vals (sw : Bool) (e : Env) :
    swapEnvs [(4, 5), (6, 7)] sw e 4 = (if sw then e 5 else e 4) ∧
      swapEnvs [(4, 5), (6, 7)] sw e 5 = (if sw then e 4 else e 5) ∧
      swapEnvs [(4, 5), (6, 7)] sw e 6 = (if sw then e 7 else e 6) := by
  cases sw <;> exact ⟨rfl, rfl, rfl⟩

theorem combStep_ok {s₀ s : State} {b T : BitVec 32} {S i : Nat} {v : ℤ} (E : CombEnv s₀ b T)
    (h : StepInv s₀ b T S i v s) (hi : i < 51) :
    WP isa (combStep umaal) s fun t => isa.eval .ne t = some (stepMore i) ∧
      StepInv s₀ b T S (i + 2) (v + ((Comb26.nib S i : ℤ) - 16) * 1024 ^ (i / 2)) t := by
  suffices H : WP isa (combStep umaal) s fun t => t.syms = s.syms →
      isa.eval .ne t = some (stepMore i) ∧
      StepInv s₀ b T S (i + 2) (v + ((Comb26.nib S i : ℤ) - 16) * 1024 ^ (i / 2)) t from
    WP.mono_syms H fun t k hs => k hs
  obtain nf := next_fact i hi
  obtain n_lt : Comb26.nib S i < 32 := Nat.mod_lt _ (by decide)
  obtain hj : i / 2 < 26 := by omega_using [hi]
  -- The tables, as at the start.
  obtain ws₀ : Frame [⟨State.addr b, 8192⟩] s₀.mem s.mem := h.keep.frame.sub fun r hr =>
    ⟨_, List.mem_singleton_self _, by
      simp only [pointRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Offset.sub_base _ (by decide)⟩
  obtain hrr : s.rd ++ s.wr = s₀.rd ++ s₀.wr := by rw [h.keep.rest.rd, h.keep.rest.wr]
  obtain hT : TblAt s T := E.tbl.of_frame hrr ws₀ (by simpa only [List.mem_singleton, forall_eq] using E.apart)
  -- The digit and the selection.
  rw [combStep]
  refine WP.seq (WP.mono_syms (combDigit_ok h.ctx hi h.bits h.r10) fun u ⟨ru, mu, _, gm⟩ syu => ?_)
  obtain fu : Frame [⟨State.addr b + BitVec.ofNat 64 56, 4⟩] s.mem u.mem := by
    rw [mu]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain cu := h.ctx.of_rest ru (by decide)
  obtain hTu : TblAt u T := hT.of_frame (by rw [ru.rd, ru.wr])
    (fu.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (show 56 + 4 ≤ 8192 by decide)⟩)
    (by simpa only [List.mem_singleton, forall_eq] using E.apart)
  obtain hmag : Comb26.mag (Comb26.nib S i) ≤ 16 := by unfold Comb26.mag; split <;> omega_using [n_lt]
  refine WP.seq (WP.mono (combSelect_ok cu hj hmag hTu (by rw [syu]; exact h.syms) E.apart gm
    ⟨5 * i, (ru.gpr _ (by decide)).trans h.r10, by omega_using [hi], by omega_using []⟩)
    fun v' ⟨rv, fv, lv⟩ => ?_)
  -- The slots after the selection.
  obtain envu : ∀ sl : Slot, env u.mem b sl = env s.mem b sl ∧ Lim u.mem (State.addr b) (offset sl) := fun sl =>
    let e := env_frame fu sl (slot_apart sl (by have := sl.isLt; simp only [offset]; omega_using []) (by decide))
    ⟨e.1, e.2 (h.lim sl)⟩
  obtain envv : ∀ sl : Slot, (sl.val < 4 ∨ 7 ≤ sl.val) → env v'.mem b sl = env s.mem b sl ∧
      Lim v'.mem (State.addr b) (offset sl) := fun sl hs => by
    obtain e := env_frameL fv sl fun k hk r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact slot_apart sl (by simp only [offset, MSK]; have := sl.isLt; omega_using []) (by decide) k hk
      · exact slot_apart sl (by simp only [offset, IDF]; have := sl.isLt; omega_using []) (by decide) k hk
      · exact slot_apart sl (by simp only [offset]; have := sl.isLt; omega_using [hs]) (by decide) k hk
    exact ⟨e.1.trans (envu sl).1, e.2 (envu sl).2⟩
  obtain ent : ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
      env v'.mem b sl = combCoord (Comb26.combCached (i / 2) (Comb26.mag (Comb26.nib S i))) c ∧
        Lim v'.mem (State.addr b) (offset sl) := fun c hc sl hs => sel_env lv sl c hc hs
  obtain limv : AllLim v'.mem b := fun sl => by
    rcases slot_cases sl with h4 | h5 | h6 | hl | hh
    · exact (ent 0 (by decide) sl h4).2
    · exact (ent 1 (by decide) sl h5).2
    · exact (ent 2 (by decide) sl h6).2
    · exact (envv sl (.inl hl)).2
    · exact (envv sl (.inr hh)).2
  obtain cv := cu.of_rest rv (by decide)
  obtain sgnApart : ∀ r ∈ [MSKR b, IDFR b, selR b],
      (⟨State.addr b + BitVec.ofNat 64 56, 4⟩ : Region).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Offset.disjoint _ (by decide) (by decide) (by decide)
  obtain sgn : v'.mem.readW (State.addr b + BitVec.ofNat 64 SGN) 32 =
      maskB (decide (Comb26.nib S i < 16)) := by
    rw [fv.readW (r := ⟨State.addr b + BitVec.ofNat 64 56, 4⟩) (Region.contains_self _ _) sgnApart
      (by decide), mu, Mem.readW_writeW_self32]
  -- The negation.
  refine WP.seq ?_
  rw [combNeg, List.singleton_append, WP.seq_iff]
  refine WP.mono (fieldCode_ok [.sub 7 21 6] cv limv) fun w ⟨kw, lw, ew⟩ => ?_
  obtain cw := kw.ctx cv
  refine ldr0_ok cw (by decide) fun x₀ ux => ?_
  obtain sgnw : w.mem.readW (State.addr b + BitVec.ofNat 64 SGN) 32 =
      maskB (decide (Comb26.nib S i < 16)) := by
    rw [kw.frame.readW (r := ⟨State.addr b + BitVec.ofNat 64 56, 4⟩) (Region.contains_self _ _)
      (by simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))
      (by decide), sgn]
  obtain cx₀ := cw.of_rest (ux.rest (ws := [.r9]) (by decide)) (by decide)
  refine WP.mono (swapFields_ok cx₀ (by rw [ux.mem]; exact lw) [(4, 5), (6, 7)] (by decide)
    (sw := decide (Comb26.nib S i < 16)) (by rw [ux.gpr, sgnw, maskB_eq]))
    fun x ⟨kx, lx, _, ex⟩ => ?_
  obtain cx := kx.ctx cx₀
  -- The addition.
  refine WP.seq (WP.mono (fieldCode_ok addAffineOps cx lx) fun y ⟨ky, ly, ey⟩ => ?_)
  obtain cy := ky.ctx cx
  -- The counter.
  rw [stepNext]
  refine wp_dp (op2_imm (by decide)) fun z₁ uz₁ => wp_movw fun z₂ uz₂ => wp_mul fun z₃ uz₃ =>
    wp_mov (op2_lsr (by decide)) fun z₄ uz₄ => wp_dp (op2_imm (by decide)) fun z₅ uz₅ =>
    wp_dp (op2_reg _ _) fun z₆ uz₆ => wp_cmp (op2_imm (by decide)) fun z fz zz => WP.block_nil ?_
  obtain r10y : y.gpr .r10 = BitVec.ofNat 32 (5 * i) := by
    rw [ky.rest.gpr _ (by decide), kx.rest.gpr _ (by decide), ux.other _ (by decide),
      kw.rest.gpr _ (by decide), rv.gpr _ (by decide), ru.gpr _ (by decide), h.r10]
  obtain r10z₁ : z₁.gpr .r10 = BitVec.ofNat 32 (5 * (i + 2)) := by
    rw [uz₁.gpr, dpVal, r10y, nf.1]
  obtain r10z : z.gpr .r10 = BitVec.ofNat 32 (5 * (i + 2)) := by
    rw [fz.gpr, uz₆.other _ (by decide), uz₅.other _ (by decide), uz₄.other _ (by decide),
      uz₃.other _ (by decide), uz₂.other _ (by decide), r10z₁]
  obtain r8z : z₆.gpr .r8 = ((205 : BitVec 16).setWidth 32 * BitVec.ofNat 32 (5 * (i + 2))) >>> 11 +
      (BitVec.ofNat 32 (5 * (i + 2)) &&& (1 : BitVec 32)) := by
    rw [uz₆.gpr, dpVal, uz₅.other _ (by decide), uz₄.gpr, uz₃.gpr, uz₂.gpr, uz₂.other _ (by decide), r10z₁,
      uz₅.gpr, dpVal, uz₄.other _ (by decide), uz₃.other _ (by decide), uz₂.other _ (by decide), r10z₁]
  -- What the step changed.
  obtain restz : Rest powersClob s z :=
    (ru.mono (by decide)).trans ((rv.mono (by decide)).trans (kw.rest.mono (by decide) |>.trans
      ((ux.rest (ws := powersClob) (by decide)).trans ((kx.rest.mono (by decide)).trans
      ((ky.rest.mono (by decide)).trans ((uz₁.rest (ws := powersClob) (by decide)).trans
      ((uz₂.rest (ws := powersClob) (by decide)).trans ((uz₃.rest (ws := powersClob) (by decide)).trans
      ((uz₄.rest (ws := powersClob) (by decide)).trans ((uz₅.rest (ws := powersClob) (by decide)).trans
      ((uz₆.rest (ws := powersClob) (by decide)).trans (fz.rest _))))))))))))
  obtain memz : z.mem = y.mem := by rw [fz.mem, uz₆.mem, uz₅.mem, uz₄.mem, uz₃.mem, uz₂.mem, uz₁.mem]
  obtain fz' : Frame (stepRegions b) s.mem z.mem := by
    rw [memz]
    refine (fu.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr]).trans ?_
    refine ((fv.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨MSKR b, by simp, Offset.sub _ le_rfl le_rfl⟩
      · exact ⟨IDFR b, by simp, Offset.sub _ le_rfl le_rfl⟩
      · exact ⟨FA b, by simp, Offset.sub _ (by decide) (by decide)⟩).trans ?_)
    refine (kw.frame.mono (by simp)).trans ?_
    have kxf := kx.frame
    rw [ux.mem] at kxf
    exact (kxf.mono (by simp)).trans (ky.frame.mono (by simp))
  obtain pk := stepRegions_keep restz fz'
  -- The entry's coordinates.
  obtain ⟨q, hq, hqz, hrq⟩ := Comb26.combEntry_ok (i / 2) (Comb26.nib S i) hj n_lt
  obtain e4 := (ent 0 (by decide) 4 rfl).1
  obtain e5 := (ent 1 (by decide) 5 rfl).1
  obtain e6 := (ent 2 (by decide) 6 rfl).1
  obtain e21 : env v'.mem b 21 = 0 := (envv 21 (.inr (by decide))).1.trans h.zero
  obtain ex' : env x.mem b = swapEnvs [(4, 5), (6, 7)] (decide (Comb26.nib S i < 16)) (env w.mem b) := by
    rw [ex, ux.mem]
  obtain w4 : env w.mem b 4 = env v'.mem b 4 := by rw [ew]; rfl
  obtain w5 : env w.mem b 5 = env v'.mem b 5 := by rw [ew]; rfl
  obtain w6 : env w.mem b 6 = env v'.mem b 6 := by rw [ew]; rfl
  obtain w7 : env w.mem b 7 = env v'.mem b 21 - env v'.mem b 6 := by rw [ew]; rfl
  obtain hx : ∀ i : Slot, i.val < 4 → env x.mem b i = env s.mem b i := fun i hi => by
    rw [ex', swapNeg_low _ _ _ (.inl hi), ew,
      evalOps_unchanged _ _ _ (by
        simp only [List.mem_singleton, forall_eq, fieldDest]; intro e; subst e; exact absurd hi (by decide))]
    exact (envv i (.inl hi)).1
  obtain cq : env x.mem b 4 = q.Y - q.X ∧ env x.mem b 5 = q.Y + q.X ∧
      env x.mem b 6 = q.T * 2 * Spec.Ed25519.d := by
    obtain ⟨s4, s5, s6⟩ := swapNeg_vals (decide (Comb26.nib S i < 16)) (env w.mem b)
    obtain c0 : ∀ p, combCoord p 0 = p.X := fun _ => rfl
    obtain c1 : ∀ p, combCoord p 1 = p.Y := fun _ => rfl
    obtain c2 : ∀ p, combCoord p 2 = p.Z := fun _ => rfl
    rw [c0] at e4
    rw [c1] at e5
    rw [c2] at e6
    rw [ex', s4, s5, s6, w4, w5, w6, w7, e4, e5, e6, e21]
    obtain hc := congrArg (fun p => (p.X, p.Y, p.Z)) hq
    simp only [cache, Prod.mk.injEq] at hc
    by_cases hlt : Comb26.nib S i < 16
    · simp only [hlt, decide_true, ↓reduceIte, negCached] at hc ⊢
      exact hc
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact hc
  refine fun hsz => ⟨?_, ⟨cy.of_rest ((uz₁.rest (ws := [.r8, .r9, .r10]) (by decide)).trans
      ((uz₂.rest (by decide)).trans ((uz₃.rest (by decide)).trans ((uz₄.rest (by decide)).trans
      ((uz₅.rest (by decide)).trans ((uz₆.rest (by decide)).trans (fz.rest _))))))) (by decide), r10z,
    by rw [memz]; exact ly, ?_, ?_, h.keep.trans pk, ?_, ?_⟩⟩
  · rw [eval_ne, zz, r8z, nf.2, Bool.not_not]
  · -- Slot 21 is still zero.
    rw [memz, ey, evalOps_unchanged _ _ _ (by simp only [addAffineOps, List.mem_cons,
      forall_eq_or_imp, fieldDest, List.not_mem_nil, false_implies, implies_true]; decide), ex']
    rw [swapNeg_low _ _ _ (.inr (by decide)), ew, evalOps_unchanged _ _ _ (by simp only [List.mem_singleton, forall_eq, fieldDest]; decide)]
    exact e21
  · -- The accumulator.
    rw [memz, ey, addAffineOps_formula, cq.1, cq.2.1, cq.2.2, hx 0 (by decide), hx 1 (by decide),
      hx 2 (by decide), hx 3 (by decide)]
    obtain e := mixedResult_eq (point (env s.mem b) 0 1 2 3) q hqz
    simp only [point] at e
    rw [e, add_smul]
    exact pointAdd_rep h.acc hrq
  · intro k hk
    obtain e := fz'.bytes (R := BITR b) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> exact Offset.disjoint _ (by decide) (by decide) (by decide))
      (by decide : 256 ≤ 2 ^ 64) (i := k) hk
    rw [Offset.add_add] at e
    rw [e]; exact h.bits k hk
  · rw [hsz]; exact h.syms

/-! ## The passes -/

/-- The odd chunks' pass after `c` steps. -/
abbrev OddInv (s₀ : State) (b T : BitVec 32) (S : Nat) (v₀ : ℤ) (c : Nat) (s : State) : Prop :=
  StepInv s₀ b T S (2 * c + 1) (v₀ + Comb26.oddSumZ S c) s

/-- The even chunks' pass after `c` steps. -/
abbrev EvenInv (s₀ : State) (b T : BitVec 32) (S : Nat) (w : ℤ) (c : Nat) (s : State) : Prop :=
  StepInv s₀ b T S (2 * c) (w + Comb26.evenSumZ S c) s

private theorem stepMore_odd : ∀ c < 25, stepMore (2 * c + 1) = decide (c + 1 ≠ 25) := by decide

private theorem stepMore_even : ∀ c < 26, stepMore (2 * c) = decide (c + 1 ≠ 26) := by decide

theorem oddPass_ok {s₀ s : State} {b T : BitVec 32} {S : Nat} {v₀ : ℤ} (E : CombEnv s₀ b T)
    (h : OddInv s₀ b T S v₀ 0 s) : WP isa (.loop (combStep umaal) .ne) s (OddInv s₀ b T S v₀ 25) := by
  apply WP.loop (fun n t => OddInv s₀ b T S v₀ (25 - n) t ∧ 0 < n ∧ n ≤ 25) (n := 25)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (combStep_ok E ht (by omega_using [])) fun u ⟨ue, hu⟩ => ?_
    have hu' : OddInv s₀ b T S v₀ (25 - (k + 1) + 1) u := by
      obtain e1 : 2 * (25 - (k + 1)) + 1 + 2 = 2 * (25 - (k + 1) + 1) + 1 := by omega_using []
      obtain e2 : (2 * (25 - (k + 1)) + 1) / 2 = 25 - (k + 1) := by omega_using []
      obtain e : v₀ + Comb26.oddSumZ S (25 - (k + 1)) +
          ((Comb26.nib S (2 * (25 - (k + 1)) + 1) : ℤ) - 16) * 1024 ^ (25 - (k + 1)) =
          v₀ + Comb26.oddSumZ S (25 - (k + 1) + 1) := by
        simp only [Comb26.oddSumZ, Comb26.sdig]; ring
      rw [e1, e2, e] at hu
      exact hu
    rw [stepMore_odd _ (by omega_using [])] at ue
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu'⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 25 - (k + 1) + 1 ≠ 25 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 25 - k = 25 - (k + 1) + 1 by omega_using [hn]]; exact hu'
  · exact ⟨h, by decide, by decide⟩

theorem evenPass_ok {s₀ s : State} {b T : BitVec 32} {S : Nat} {w : ℤ} (E : CombEnv s₀ b T)
    (h : EvenInv s₀ b T S w 0 s) : WP isa (.loop (combStep umaal) .ne) s (EvenInv s₀ b T S w 26) := by
  apply WP.loop (fun n t => EvenInv s₀ b T S w (26 - n) t ∧ 0 < n ∧ n ≤ 26) (n := 26)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (combStep_ok E ht (by omega_using [])) fun u ⟨ue, hu⟩ => ?_
    have hu' : EvenInv s₀ b T S w (26 - (k + 1) + 1) u := by
      obtain e1 : 2 * (26 - (k + 1)) + 2 = 2 * (26 - (k + 1) + 1) := by omega_using []
      obtain e2 : 2 * (26 - (k + 1)) / 2 = 26 - (k + 1) := by omega_using []
      obtain e : w + Comb26.evenSumZ S (26 - (k + 1)) +
          ((Comb26.nib S (2 * (26 - (k + 1))) : ℤ) - 16) * 1024 ^ (26 - (k + 1)) =
          w + Comb26.evenSumZ S (26 - (k + 1) + 1) := by
        simp only [Comb26.evenSumZ, Comb26.sdig]; ring
      rw [e1, e2, e] at hu
      exact hu
    rw [stepMore_even _ (by omega_using [])] at ue
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu'⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 26 - (k + 1) + 1 ≠ 26 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 26 - k = 26 - (k + 1) + 1 by omega_using [hn]]; exact hu'
  · exact ⟨h, by decide, by decide⟩

/-! ## The doublings -/

private theorem dbl_fact : ∀ k < 5, (BitVec.ofNat 32 (k + 1) - 1 - (0 : BitVec 32) == 0) = decide (k = 0) ∧
    BitVec.ofNat 32 (k + 1) - 1 = BitVec.ofNat 32 k := by decide

/-- Five doublings: `[32 v]B`, with `T`. -/
theorem doublings_ok {s : State} {b : BitVec 32} (hc : Ctx b s) (hl : AllLim s.mem b) {v : ℤ}
    (ha : Rep (point (env s.mem b) 0 1 2 3) (v • baseAff)) :
    WP isa (doublings umaal) s fun t => Rep (point (env t.mem b) 0 1 2 3) ((32 * v) • baseAff) ∧
      AllLim t.mem b ∧ IKeep b s t ∧ ∀ i : Slot, 16 ≤ i.val → env t.mem b i = env s.mem b i := by
  rw [doublings]
  refine WP.seq (wp_movw fun s₁ u₁ => WP.block_nil ?_)
  obtain k₁ : IKeep b s s₁ := IKeep.of_counter (u₁.rest (by decide)) u₁.mem
  refine WP.seq (WP.mono (Q := fun (t : State) => Ctx b t ∧ AllLim t.mem b ∧ IKeep b s t ∧
      (∀ i : Slot, 16 ≤ i.val → env t.mem b i = env s.mem b i) ∧
      ∃ p, RepP p (((2 : ℤ) ^ 4 * v) • baseAff) ∧ point (env t.mem b) 0 1 2 3 = dblXYZ p ∧
        env t.mem b 11 * env t.mem b 14 = (Proof.Ed25519.dblPoint p).T) ?_ fun t ⟨ct, lt, kt, ht, p, rp, hp, htp⟩ => ?_)
  · apply WP.loop (fun (n : Nat) (t : State) => 0 < n ∧ n ≤ 5 ∧ t.gpr .r10 = BitVec.ofNat 32 n ∧ Ctx b t ∧
      AllLim t.mem b ∧ IKeep b s t ∧ (∀ i : Slot, 16 ≤ i.val → env t.mem b i = env s.mem b i) ∧
      RepP (point (env t.mem b) 0 1 2 3) (((2 : ℤ) ^ (5 - n) * v) • baseAff)) (n := 5)
    · intro n t ⟨hn0, hn, t10, ct, lt, kt, ht, rt⟩
      refine WP.seq (WP.mono (doubleCall_ok ct lt) fun u ⟨ku, lu, eu⟩ => ?_)
      refine wp_dp (op2_imm (by decide)) fun w₁ y₁ => wp_cmp (op2_imm (by decide)) fun w fw zw => WP.block_nil ?_
      obtain cu := ku.ctx ct
      obtain r10w₁ : w₁.gpr .r10 = BitVec.ofNat 32 n - 1 := by
        rw [y₁.gpr, dpVal, ku.rest.gpr _ (by decide), t10]
      obtain r10w : w.gpr .r10 = BitVec.ofNat 32 n - 1 := by rw [fw.gpr, r10w₁]
      obtain kw : IKeep b t w := (IKeep.of_keep ku).trans
        (IKeep.of_counter ((y₁.rest (by decide)).trans (fw.rest _)) (by rw [fw.mem, y₁.mem]))
      obtain mw : w.mem = u.mem := by rw [fw.mem, y₁.mem]
      obtain hw : ∀ i : Slot, 16 ≤ i.val → env w.mem b i = env s.mem b i := fun i hi => by
        rw [mw, eu, pointDouble_high _ _ hi]; exact ht i hi
      obtain pw : point (env w.mem b) 0 1 2 3 = dblXYZ (point (env t.mem b) 0 1 2 3) := by
        rw [mw, eu, pointDouble_eval]
      obtain tw : env w.mem b 11 * env w.mem b 14 = (Proof.Ed25519.dblPoint (point (env t.mem b) 0 1 2 3)).T := by
        rw [mw, eu, pointDouble_t]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
      obtain ⟨zf, df⟩ := dbl_fact k (by omega_using [hn])
      by_cases hk : k = 0
      · subst hk
        exact Or.inl ⟨by rw [eval_ne, zw, r10w₁, zf]; rfl, kw.ctx ct, by rw [mw]; exact lu, kt.trans kw, hw,
          _, rt, pw, tw⟩
      · refine Or.inr ⟨by rw [eval_ne, zw, r10w₁, zf]; simp [hk], k, by omega_using [], by omega_using [hk],
          by omega_using [hn], ?_, kw.ctx ct, by rw [mw]; exact lu, kt.trans kw, hw, ?_⟩
        · rw [r10w, df]
        · rw [pw]
          obtain r := (Proof.Ed25519.dblPoint_rep rt).proj
          rw [show (2 : ℤ) ^ (5 - k) * v = 2 ^ (5 - (k + 1)) * v + 2 ^ (5 - (k + 1)) * v by
            rw [show 5 - k = 5 - (k + 1) + 1 by omega_using [hn]]; ring, add_smul]
          exact ⟨r.z, r.x, r.y⟩
    · exact ⟨by decide, le_rfl, by rw [u₁.gpr]; rfl, k₁.ctx hc, by rw [u₁.mem]; exact hl, k₁,
        fun i _ => by rw [u₁.mem], by rw [u₁.mem, show 5 - 5 = 0 from rfl, pow_zero, one_mul]; exact ha.proj⟩
  · refine WP.mono (fieldCode_ok doubleTOps ct lt) fun w ⟨kw, lw, ew⟩ => ⟨?_, lw, kt.trans (IKeep.of_keep kw),
      fun i hi => ?_⟩
    · obtain e : point (env w.mem b) 0 1 2 3 = Proof.Ed25519.dblPoint p := by
        rw [ew, ← dblXYZ_t p, ← hp, ← htp]; rfl
      rw [e, show (32 : ℤ) * v = 2 ^ 4 * v + 2 ^ 4 * v by ring, add_smul]
      exact Proof.Ed25519.dblPoint_rep rp
    · rw [ew, evalOps_unchanged _ _ _ (by
        simp only [doubleTOps, List.mem_singleton, forall_eq, fieldDest]; intro e; subst e; exact absurd hi (by decide))]
      exact ht i hi

/-- The bits survive a change of the field area. -/
theorem BitAt.of_fa {m m' : Mem} {b : BitVec 32} {S : Nat} (h : BitAt m b S) (hf : Frame [FA b] m m') :
    BitAt m' b S := fun k hk => by
  obtain e := hf.bytes (R := BITR b) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by decide) (by decide) (by decide))
    (by decide : 256 ≤ 2 ^ 64) (i := k) hk
  rw [Offset.add_add] at e
  rw [e]; exact h k hk

/-- A change of `r9` alone keeps a step's invariant. -/
theorem StepInv.of_r9 {s₀ s t : State} {b T : BitVec 32} {S i : Nat} {v : ℤ} (h : StepInv s₀ b T S i v s)
    (hr : Rest [.r9] s t) (hm : t.mem = s.mem) (hs : t.syms = s.syms) : StepInv s₀ b T S i v t :=
  ⟨h.ctx.of_rest hr (by decide), (hr.gpr _ (by decide)).trans h.r10, by rw [hm]; exact h.lim,
    by rw [hm]; exact h.zero, by rw [hm]; exact h.acc,
    h.keep.trans (PointKeep.of_small hr (by decide) (o := 52) (n := 0) (by rw [hm]; exact Frame.refl _ _)
      le_rfl (by decide)),
    by rw [hm]; exact h.bits, by rw [hs]; exact h.syms⟩

private theorem passEnd_facts :
    ((BitVec.ofNat 32 (5 * (2 * 25 + 1)) &&& (1 : BitVec 32)) - (0 : BitVec 32) == 0) = false ∧
    ((0 : BitVec 16).setWidth 32 - (1 : BitVec 32) == 0) = false ∧
    (0 : BitVec 16).setWidth 32 = BitVec.ofNat 32 (5 * (2 * 0)) ∧
    ((BitVec.ofNat 32 (5 * (2 * 26)) &&& (1 : BitVec 32)) - (0 : BitVec 32) == 0) = true ∧
    (BitVec.ofNat 32 (5 * (2 * 26)) - (260 : BitVec 32) == 0) = true := by decide

/-- After a pass: past the odd chunks', five doublings and `r10 = 0` (Z clear); past the even
chunks', Z set. -/
theorem passEndOdd_ok {s₀ s : State} {b T : BitVec 32} {S : Nat} {v₀ : ℤ}
    (h : OddInv s₀ b T S v₀ 25 s) :
    WP isa (passEnd umaal) s fun t => isa.eval .ne t = some true ∧
      EvenInv s₀ b T S (32 * (v₀ + Comb26.oddSumZ S 25)) 0 t := by
  suffices H : WP isa (passEnd umaal) s fun t => t.syms = s.syms → isa.eval .ne t = some true ∧
      EvenInv s₀ b T S (32 * (v₀ + Comb26.oddSumZ S 25)) 0 t from WP.mono_syms H fun t k hs => k hs
  obtain ⟨f1, f2, f3, _, _⟩ := passEnd_facts
  rw [passEnd]
  refine WP.seq (wp_dp (op2_imm (by decide)) fun s₁ u₁ => wp_cmp (op2_imm (by decide)) fun s₂ g₂ z₂ =>
    WP.block_nil ?_)
  obtain r2 : Rest [.r9] s s₂ := (u₁.rest (by decide)).trans (g₂.rest _)
  obtain m2 : s₂.mem = s.mem := by rw [g₂.mem, u₁.mem]
  obtain c2 : Ctx b s₂ := h.ctx.of_rest r2 (by decide)
  refine WP.ite true (by rw [eval_ne, z₂, u₁.gpr, dpVal, h.r10, f1]; rfl) (fun _ => ?_) (fun e => absurd e (by decide))
  refine WP.seq (WP.mono (doublings_ok (v := v₀ + Comb26.oddSumZ S 25) c2 (by rw [m2]; exact h.lim)
    (by rw [m2]; exact h.acc))
    fun t ⟨at', lt, kt, ht⟩ => ?_)
  refine wp_movw fun t₁ v₁ => wp_cmp (op2_imm (by decide)) fun t₂ g z => WP.block_nil ?_
  obtain r12 : Rest [.r10] t t₂ := (v₁.rest (by decide)).trans (g.rest _)
  obtain m12 : t₂.mem = t.mem := by rw [g.mem, v₁.mem]
  refine fun hs => ⟨by rw [eval_ne, z, v₁.gpr, f2]; rfl,
    ⟨(kt.ctx c2).of_rest r12 (by decide), by rw [(g.rest []).gpr _ (by decide), v₁.gpr, f3],
      by rw [m12]; exact lt, by rw [m12, ht 21 (by decide), m2]; exact h.zero,
      by rw [m12, Comb26.evenSumZ, add_zero]; exact at',
      h.keep.trans ((PointKeep.of_small r2 (by decide) (o := 52) (n := 0) (by rw [m2]; exact Frame.refl _ _)
        le_rfl (by decide)).trans ((PointKeep.of_ikeep kt).trans (PointKeep.of_small r12 (by decide) (o := 52)
        (n := 0) (by rw [m12]; exact Frame.refl _ _) le_rfl (by decide)))),
      by rw [m12]; exact (by rw [m2]; exact h.bits : BitAt s₂.mem b S).of_fa kt.frame,
      by rw [hs]; exact h.syms⟩⟩

theorem passEndEven_ok {s₀ s : State} {b T : BitVec 32} {S : Nat} {w : ℤ}
    (h : EvenInv s₀ b T S w 26 s) :
    WP isa (passEnd umaal) s fun t => isa.eval .ne t = some false ∧ EvenInv s₀ b T S w 26 t := by
  obtain ⟨_, _, _, f4, f5⟩ := passEnd_facts
  refine WP.mono_syms (Q := fun t => isa.eval .ne t = some false ∧ Rest [.r9] s t ∧ t.mem = s.mem) ?_
    fun t ⟨e, r, m⟩ hs => ⟨e, h.of_r9 r m hs⟩
  rw [passEnd]
  refine WP.seq (wp_dp (op2_imm (by decide)) fun s₁ u₁ => wp_cmp (op2_imm (by decide)) fun s₂ g₂ z₂ =>
    WP.block_nil ?_)
  refine WP.ite false (by rw [eval_ne, z₂, u₁.gpr, dpVal, h.r10, f4]; rfl) (fun e => absurd e (by decide)) (fun _ => ?_)
  refine wp_cmp (op2_imm (by decide)) fun s₃ g₃ z₃ => WP.block_nil ?_
  refine ⟨by rw [eval_ne, z₃, g₂.gpr, u₁.other _ (by decide), h.r10, f5]; rfl,
    (u₁.rest (by decide)).trans ((g₂.rest _).trans (g₃.rest _)), by rw [g₃.mem, g₂.mem, u₁.mem]⟩

theorem combPasses_ok {s₀ s : State} {b T : BitVec 32} {S : Nat} {v₀ : ℤ} (E : CombEnv s₀ b T)
    (h : OddInv s₀ b T S v₀ 0 s) :
    WP isa (combPasses umaal) s (EvenInv s₀ b T S (32 * (v₀ + Comb26.oddSumZ S 25)) 26) := by
  rw [combPasses]
  apply WP.loop (fun n t => (n = 2 ∧ OddInv s₀ b T S v₀ 0 t) ∨
    (n = 1 ∧ EvenInv s₀ b T S (32 * (v₀ + Comb26.oddSumZ S 25)) 0 t)) (n := 2)
  · intro n t ht
    rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
    · refine WP.seq (WP.mono (oddPass_ok E ht) fun u hu => ?_)
      refine WP.mono (passEndOdd_ok hu) fun w ⟨we, hw⟩ => Or.inr ⟨by rw [we], 1, by decide, .inr ⟨rfl, hw⟩⟩
    · refine WP.seq (WP.mono (evenPass_ok E ht) fun u hu => ?_)
      exact WP.mono (passEndEven_ok hu) fun w ⟨we, hw⟩ => Or.inl ⟨by rw [we], hw⟩
  · exact .inl ⟨rfl, h⟩

/-! ## The start -/

private theorem top_fact (S : Nat) :
    (BitVec.ofNat 8 (S / 2 ^ 255 % 2)).setWidth 32 = BitVec.ofNat 32 (Comb26.topBit S).toNat := by
  unfold Comb26.topBit
  rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ 255) with h | h <;> rw [h] <;> decide

theorem swapSel_21 (sw : Bool) (e : Env) : swapEnvs pointSelectPairs sw e 21 = e 21 := by
  cases sw <;> rfl

theorem combInit_ok {u : State} {b T : BitVec 32} (hcu : Ctx b u) (lu : AllLim u.mem b)
    (tu : TblAt u T) (syu : u.syms combSym = T) (apart : (TBL T).Disjoint ⟨State.addr b, 8192⟩) :
    WP isa combInit u fun w => PointKeep b u w ∧ CombEnv w b T ∧
      OddInv w b T (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt u.mem (State.addr b + BitVec.ofNat 64 SCAL) 32))
        (Comb26.combStartVal (Comb26.topBit
          (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt u.mem (State.addr b + BitVec.ofNat 64 SCAL) 32)))) 0 w := by
  generalize hS : Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt u.mem (State.addr b + BitVec.ofNat 64 SCAL) 32) = S
  suffices H : WP isa combInit u fun w => w.syms = u.syms → PointKeep b u w ∧ CombEnv w b T ∧
      OddInv w b T S (Comb26.combStartVal (Comb26.topBit S)) 0 w from WP.mono_syms H fun t k hs => k hs
  have fit := hcu.fit
  rw [combInit]
  refine WP.seq (WP.mono (combBits_ok hcu) fun v ⟨rv, fv, bv⟩ => ?_)
  rw [hS] at bv
  obtain cv : Ctx b v := hcu.of_rest rv (by decide)
  obtain lv : AllLim v.mem b := fun sl =>
    (env_frame fv sl (slot_apart sl (.inr (by simp only [offset, BIT]; have := sl.isLt; omega_using []))
      (by decide))).2 (lu sl)
  refine WP.seq (WP.mono (fieldCode_ok (umaal := false) startOps cv lv) fun x ⟨kx, lx, ex⟩ => ?_)
  obtain cx := kx.ctx cv
  obtain bx : BitAt x.mem b S := bv.of_fa kx.frame
  simp only [startSel, List.cons_append]
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (BIT + 255)) (by decide)
    (by rw [cx.r0]; exact addr_add (by simp only [BIT]; omega_using [fit]))
    (in_base (List.mem_append_right _ cx.wr) (by decide) (by decide)) fun x₁ u₁ => ?_
  refine wp_mov (op2_imm (by decide)) fun x₂ u₂ => wp_dp (op2_reg _ _) fun x₃ u₃ => ?_
  obtain r3 : Rest [.r8, .r9] x x₃ := (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans (u₃.rest (by decide)))
  obtain m3 : x₃.mem = x.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  obtain c3 : Ctx b x₃ := cx.of_rest r3 (by decide)
  obtain hm : x₃.gpr .r9 = 0 - BitVec.ofNat 32 (Comb26.topBit S).toNat := by
    rw [u₃.gpr, dpVal, u₂.gpr, u₂.other _ (by decide), u₁.gpr, bx 255 (by decide), top_fact]
  rw [WP.block_append_iff]
  refine WP.mono (swapFields_ok c3 (by rw [m3]; exact lx) pointSelectPairs (by decide) hm)
    fun y ⟨ky, ly, _, ey⟩ => ?_
  refine wp_movw fun w uw => WP.block_nil ?_
  obtain cy := ky.ctx c3
  obtain kp : PointKeep b u w :=
    (PointKeep.of_small rv (by decide) fv (by decide) (by decide)).trans ((PointKeep.of_keep kx).trans
      ((PointKeep.of_small r3 (by decide) (o := 52) (n := 0) (by rw [m3]; exact Frame.refl _ _) le_rfl (by decide)).trans
      ((PointKeep.of_keep ky).trans (PointKeep.of_small (uw.rest (ws := [.r10]) (by decide)) (by decide) (o := 52)
        (n := 0) (by rw [uw.mem]; exact Frame.refl _ _) le_rfl (by decide)))))
  obtain ws : Frame [⟨State.addr b, 8192⟩] u.mem w.mem := kp.frame.sub fun r hr =>
    ⟨_, List.mem_singleton_self _, by
      simp only [pointRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Offset.sub_base _ (by decide)⟩
  obtain tw : TblAt w T := tu.of_frame (by rw [kp.rest.rd, kp.rest.wr]) ws
    (by simpa only [List.mem_singleton, forall_eq] using apart)
  obtain e0 : point (evalOps startOps (env v.mem b)) 0 1 2 3 = Comb26.combStart false := rfl
  obtain e1 : point (evalOps startOps (env v.mem b)) 17 18 19 20 = Comb26.combStart true := rfl
  refine fun hs => ⟨kp, ⟨tw, apart⟩, ⟨cy.of_rest (uw.rest (ws := [.r10]) (by decide)) (by decide),
    by rw [uw.gpr]; decide, by rw [uw.mem]; exact ly, by rw [uw.mem, ey, swapSel_21, m3, ex]; rfl, ?_,
    PointKeep.refl _ _, by rw [uw.mem]; exact (by rw [m3]; exact bx : BitAt x₃.mem b S).of_fa ky.frame,
    by rw [hs]; exact syu⟩⟩
  rw [uw.mem, ey, pointSelect_eval, m3, ex, Comb26.oddSumZ, add_zero, natCast_zsmul]
  cases Comb26.topBit S
  · rw [ite_eq_right Bool.false_ne_true, e0]; exact Comb26.combStart_ok false
  · rw [ite_eq_left rfl, e1]; exact Comb26.combStart_ok true

/-! ## The scalar's copy -/

private theorem byte_rt (x : BitVec 8) : (x.setWidth 32).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega_arith

theorem combCopy_ok {s : State} {b P : BitVec 32} (hc : Ctx b s) (hp : s.gpr .r12 = P)
    (hfit : P.toNat + 32 ≤ 2 ^ 32)
    (hr : ∀ k < 32, InRegions (s.rd ++ s.wr) (State.addr P + BitVec.ofNat 64 k) 1)
    (hsep : (⟨State.addr P, 32⟩ : Region).Disjoint (scalR b)) :
    WP isa (.block combCopy) s fun t => Rest [.r1] s t ∧ Frame [scalR b] s.mem t.mem ∧
      ∀ k < 32, t.mem (State.addr b + BitVec.ofNat 64 (SCAL + k)) =
        s.mem (State.addr P + BitVec.ofNat 64 k) := by
  have hfb := hc.fit
  obtain src : ∀ k < 32, ∀ m : Mem, Frame [scalR b] s.mem m →
      m (State.addr P + BitVec.ofNat 64 k) = s.mem (State.addr P + BitVec.ofNat 64 k) := fun k hk m hf =>
    hf.bytes (R := ⟨State.addr P, 32⟩) (by simpa only [List.mem_singleton, forall_eq] using hsep)
      (show (32 : Nat) ≤ 2 ^ 64 by decide) hk
  refine wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) => Rest [.r1] s t ∧ Frame [scalR b] s.mem t.mem ∧
      ∀ i < k, t.mem (State.addr b + BitVec.ofNat 64 (SCAL + i)) = s.mem (State.addr P + BitVec.ofNat 64 i))
    (fun (k : Nat) (t : State) hk ⟨rt, ft, ct⟩ => ?_) 32 le_rfl s
    ⟨Rest.refl _ _, Frame.refl _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  refine wp_ldrb (a := State.addr P + BitVec.ofNat 64 k) (by omega_using [hk])
    (by rw [rt.gpr _ (by decide), hp]; exact addr_add (by omega_using [hfit, hk]))
    (by rw [rt.rd, rt.wr]; exact hr k hk) fun t₁ u₁ => ?_
  refine wp_strb (a := State.addr b + BitVec.ofNat 64 (SCAL + k)) (by simp only [SCAL]; omega_using [hk])
    (by rw [u₁.other _ (by decide), rt.gpr _ (by decide), hc.r0]; exact addr_add (by simp only [SCAL]; omega_using [hfb, hk]))
    (by rw [u₁.wr, rt.wr]; exact in_base hc.wr (by simp only [SCAL]; omega_using [hk]) (by simp only [SCAL]; omega_using [hk]))
    fun t₂ u₂ => WP.block_nil ?_
  obtain m2 : t₂.mem = t.mem.writeW (State.addr b + BitVec.ofNat 64 (SCAL + k))
      (t.mem (State.addr P + BitVec.ofNat 64 k)) := by
    rw [u₂.mem, u₁.gpr, u₁.mem, byte_rt]
  refine ⟨rt.trans ((u₁.rest (by decide)).trans (u₂.rest _)), ?_, fun i hi => ?_⟩
  · rw [m2]
    exact ft.writeW (List.mem_singleton_self _) _
      (Offset.contains _ (by simp only [SCAL]; omega_using []) (by simp only [SCAL]; omega_using [hk]) (by simp only [SCAL]; omega_using []))
  · rw [m2, VG.WriteBytes.writeW8_apply]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      exact src i hk _ ft
    · have hne : State.addr b + BitVec.ofNat 64 (SCAL + i) ≠ State.addr b + BitVec.ofNat 64 (SCAL + k) :=
        fun he => Offset.disjoint (State.addr b) (d := SCAL + i) (n := 1) (e := SCAL + k) (k := 1)
          (by omega_using [hik]) (by simp only [SCAL]; omega_using [hk, hi]) (by simp only [SCAL]; omega_using [hk]) _
          (Region.contains_self _ _) (he ▸ Region.contains_self _ _)
      rw [ite_eq_right hne]
      exact ct i (by omega_using [hi, hik])

/-- Copying the clamped workspace scalar onto itself leaves memory unchanged. -/
theorem combCopy_self_ok {s : State} {b : BitVec 32} (hc : Ctx b s)
    (hp : s.gpr .r12 = b + BitVec.ofNat 32 SCAL) :
    WP isa (.block combCopy) s fun t => Rest [.r1] s t ∧ t.mem = s.mem := by
  have ha : State.addr (b + BitVec.ofNat 32 SCAL) = State.addr b + BitVec.ofNat 64 SCAL :=
    addr_add (by simp only [SCAL]; omega_using [hc.fit])
  refine wp_range_flatMap (M := isa) (fun (_ : Nat) (t : State) => Rest [.r1] s t ∧ t.mem = s.mem)
    (fun k t hk ⟨rt, mt⟩ => ?_) 32 le_rfl s ⟨Rest.refl _ _, rfl⟩
  have hf : (b + BitVec.ofNat 32 SCAL).toNat + k < 2 ^ 32 := by
    rw [BitVec.toNat_add_of_lt (by simp only [SCAL, BitVec.toNat_ofNat]; omega_using [hc.fit])]
    simp only [BitVec.toNat_ofNat, SCAL] at *
    omega_using [hc.fit, hk]
  refine wp_ldrb (a := State.addr b + BitVec.ofNat 64 (SCAL + k)) (by omega_using [hk])
    (by rw [rt.gpr _ (by decide), hp, addr_add hf, ha, Offset.add_add])
    (by rw [rt.rd, rt.wr]; exact in_base (List.mem_append_right _ hc.wr) (by simp only [SCAL]; omega_using [hk]) (by simp only [SCAL]; omega_using [hk])) fun u hu => ?_
  refine wp_strb (a := State.addr b + BitVec.ofNat 64 (SCAL + k))
    (by simp only [SCAL]; omega_using [hk])
    (by rw [hu.other _ (by decide), rt.gpr _ (by decide), hc.r0]; exact hc.ptr_addr (by simp only [SCAL]; omega_using [hk]))
    (by rw [hu.wr, rt.wr]; exact in_base hc.wr (by simp only [SCAL]; omega_using [hk]) (by simp only [SCAL]; omega_using [hk])) fun v hv => WP.block_nil ?_
  refine ⟨rt.trans ((hu.rest (by decide)).trans (hv.rest _)), ?_⟩
  rw [hv.mem, hu.gpr, hu.mem, byte_rt, mt]
  funext a
  rw [VG.WriteBytes.writeW8_apply]
  split <;> rename_i h
  · rw [h]
  · rfl

/-- An external scalar, or the already clamped copy at `SCAL`. -/
def CombInputOk (b P : BitVec 32) : Prop :=
  (⟨State.addr P, 32⟩ : Region).Disjoint ⟨State.addr b, 8192⟩ ∨ P = b + BitVec.ofNat 32 SCAL

/-! ## The multiplication -/

/-- The scalar's copy and bits, the start and the first digit's bit. -/
theorem combPrepare_ok {s : State} {b P T : BitVec 32} (hc : Ctx b s) (hl : AllLim s.mem b)
    (hp : s.gpr .r12 = P) (hfit : P.toNat + 32 ≤ 2 ^ 32)
    (hr : ∀ k < 32, InRegions (s.rd ++ s.wr) (State.addr P + BitVec.ofNat 64 k) 1)
    (hsep : CombInputOk b P)
    (hT : TblAt s T) (hsym : s.syms combSym = T) (apart : (TBL T).Disjoint ⟨State.addr b, 8192⟩) :
    WP isa combPrepare s fun w => PointKeep b s w ∧ CombEnv w b T ∧
      OddInv w b T (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem (State.addr P) 32))
        (Comb26.combStartVal (Comb26.topBit
          (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem (State.addr P) 32)))) 0 w := by
  have hfb := hc.fit
  obtain sub : (scalR b).Sub ⟨State.addr b, 8192⟩ := Offset.sub_base _ (by decide)
  have copy : WP isa (.block combCopy) s fun t => Rest [.r1] s t ∧ Frame [scalR b] s.mem t.mem ∧
      ∀ k < 32, t.mem (State.addr b + BitVec.ofNat 64 (SCAL + k)) =
        s.mem (State.addr P + BitVec.ofNat 64 k) := by
    rcases hsep with hs | rfl
    · exact combCopy_ok hc hp hfit hr (hs.sub_right sub)
    · refine WP.mono (combCopy_self_ok hc hp) fun t ⟨rt, mt⟩ => ⟨rt, ?_, ?_⟩
      · rw [mt]; exact Frame.refl _ _
      · intro k hk
        rw [mt, addr_add (by simp only [SCAL]; omega_using [hc.fit]), Offset.add_add]
  rw [combPrepare]
  refine WP.seq (WP.mono_syms copy fun u ⟨ru, fu, cu⟩ syu => ?_)
  obtain ku : PointKeep b s u := PointKeep.of_small ru (by decide) fu (by decide) (by decide)
  obtain hcu := ku.ctx hc
  obtain lu : AllLim u.mem b := fun sl =>
    (env_frame fu sl (slot_apart sl (.inr (by simp only [offset, SCAL]; have := sl.isLt; omega_using []))
      (by decide))).2 (hl sl)
  obtain tu : TblAt u T := hT.of_frame (by rw [ru.rd, ru.wr]) fu fun r hr => by
    rw [List.mem_singleton.mp hr]; exact apart.sub_right sub
  obtain scal : Spec.Ed25519.bytesAt u.mem (State.addr b + BitVec.ofNat 64 SCAL) 32 =
      Spec.Ed25519.bytesAt s.mem (State.addr P) 32 := by
    unfold Spec.Ed25519.bytesAt
    refine List.map_congr_left fun n hn => ?_
    rw [Offset.add_add]
    exact cu n (List.mem_range.mp hn)
  refine WP.mono (combInit_ok hcu lu tu (by rw [syu]; exact hsym) apart) fun w ⟨kw, E, I⟩ => ?_
  rw [scal] at I
  exact ⟨ku.trans kw, E, I⟩

theorem combMultiplyInline_ok {s : State} {b P T : BitVec 32} (hc : Ctx b s) (hl : AllLim s.mem b)
    (hp : s.gpr .r12 = P) (hfit : P.toNat + 32 ≤ 2 ^ 32)
    (hr : ∀ k < 32, InRegions (s.rd ++ s.wr) (State.addr P + BitVec.ofNat 64 k) 1)
    (hsep : CombInputOk b P)
    (hT : TblAt s T) (hsym : s.syms combSym = T) (apart : (TBL T).Disjoint ⟨State.addr b, 8192⟩) :
    WP isa (combMultiplyInline umaal) s fun t => PointKeep b s t ∧ AllLim t.mem b ∧
      Rep (point (env t.mem b) 0 1 2 3)
        (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem (State.addr P) 32) • baseAff) := by
  rw [combMultiplyInline]
  refine WP.seq (WP.mono (combPrepare_ok hc hl hp hfit hr hsep hT hsym apart) fun w ⟨kw, E, I⟩ => ?_)
  obtain hS := decodeLE_lt32 s.mem (State.addr P)
  refine WP.mono (combPasses_ok E I) fun t ht => ⟨kw.trans ht.keep, ht.lim, ?_⟩
  have e := Comb26.combValS_sum (S := Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem (State.addr P) 32))
    (by simpa using hS)
  simp only [Comb26.combValS, show ¬ 52 ≤ 26 by decide, ↓reduceIte, show 52 - 26 = 26 from rfl] at e
  rw [← natCast_zsmul, ← e]
  exact ht.acc

end VG.Proof.Ed25519.Arm

end

end

/-!
# Ed25519 on ARMv7: addresses past 4096

`scratchAddr_ok`: a pointer to an offset of the working space that a load's
immediate cannot reach.
-/

@[expose] public section

namespace VG.Proof.Ed25519.Arm

open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

theorem scratchAddr_ok {b : BitVec 32} {s : State} (hc : Ctx b s) (o : Nat) (ho : o < 8192) :
    WP isa (.block (scratchAddr o)) s fun t => Rest [.r12] s t ∧ t.mem = s.mem ∧
      t.gpr .r12 = b + BitVec.ofNat 32 o := by
  refine wp_movw fun u hu => wp_dp (op2_reg _ _) fun t ht => WP.block_nil ?_
  refine ⟨(hu.rest (by decide)).trans (ht.rest (by decide)), by rw [ht.mem, hu.mem], ?_⟩
  rw [ht.gpr]
  change u.gpr .r0 + u.gpr .r12 = _
  rw [hu.other _ (by decide), hc.r0, hu.gpr]
  refine congrArg (b + ·) (BitVec.eq_of_toNat_eq ?_)
  rw [movw_nat (by omega_using [ho]), toNat_imm (by omega_using [ho])]

end VG.Proof.Ed25519.Arm

end

end

/-! Merged from `Proof.Ed25519.Arm.ScalarBaseCTInit`. -/

@[expose] public section

section
/-! Merged from `Proof.Ed25519.Arm.ScalarBaseCTLoop`. -/
section
/-! Both runs descend through the same public checkpoint count. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

end VG.Proof.Ed25519.Arm
end

/-! Checked initialization of the public descending loop. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

end VG.Proof.Ed25519.Arm
end

/-! Public initialization and synchronized batches prove scalar multiplication constant time. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

end VG.Proof.Ed25519.Arm
