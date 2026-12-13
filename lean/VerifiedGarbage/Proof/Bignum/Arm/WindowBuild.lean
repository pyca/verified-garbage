module

public import VerifiedGarbage.Impl.Bignum.Arm.WindowExp
public import VerifiedGarbage.Proof.Bignum.Arm.ArithmeticReady
public import VerifiedGarbage.Proof.Bignum.Arm.ExpState
public import VerifiedGarbage.Proof.Rsa.MontContract
public import VerifiedGarbage.TCB.Arm.Isa
import VerifiedGarbage.Proof.Bignum.Arm.HeaderBridge
import VerifiedGarbage.Proof.Bignum.Arm.KeepsLayout
import VerifiedGarbage.Proof.Bignum.Arm.LayoutBridge
import VerifiedGarbage.Proof.Bignum.Arm.MontOp
import VerifiedGarbage.Proof.Bignum.Arm.RestoreBase
import VerifiedGarbage.Proof.Bignum.Arm.SelectAliasRow
import VerifiedGarbage.Proof.Bignum.Arm.SelectArray
import VerifiedGarbage.Proof.Bignum.Arm.SetSmallFn
import VerifiedGarbage.Proof.Bignum.Arm.SmallConst
import VerifiedGarbage.Proof.Bignum.Arm.WideMul
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PlainSimp


/-! ### `Bignum.Arm.WindowTable`, which this module and modules that import it used -/

section

/-! # The table of powers of the windowed ARMv7 exponentiation

`T[j] = x^j R mod M` is array `8 + j` of the workspace, after the RSA
layout's eight. The arithmetic of the layout's arrays leaves them alone: its
`Keeps` covers every byte of the workspace but those of its own arrays and
of its result, all below array 8. -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt Keeps)

/-- The first `k` entries of the table hold `x^j R mod M`, `R = 2^(64 w)`. -/
def TableHolds (m : Mem) (base : BitVec 32) (w M x k : Nat) : Prop :=
  ∀ j < k, numAt m (State.addr base) w (8 + j) < M ∧
    numAt m (State.addr base) w (8 + j) % M = x ^ j * 2 ^ (64 * w) % M

/-- An array after the layout's eight is outside every array an operation of
the layout may write. -/
theorem keeps_table_num {m m' : Mem} {base : Addr} {len w o j : Nat}
    (keep : Keeps base len w o m m') (fits : arrAt w 16 ≤ 8 * len) (ho : o < 8) (hj : j < 8) :
    numAt m' base w (8 + j) = numAt m base w (8 + j) := by
  have bound := Nat.le_trans (array_end_le (w := w) (show 8 + j < 16 by omega_using [hj])) fits
  unfold numAt
  apply congrArg BitVec.toNat
  apply Mem.read_congr
  intro i hi
  rw [Offset.add_add]
  apply keep (arrAt w (8 + j) + i) (by omega_using [bound, hi])
  intro a ha
  have below : a < 8 + j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simp only [Proof.Rsa.Mont.aAcc]; omega_using []
    · simp only [Proof.Rsa.Mont.aTmp]; omega_using []
    · omega_using [ho]
  have := array_end_le (w := w) below
  omega_using [this]

theorem TableHolds.of_keeps {m m' : Mem} {base : BitVec 32} {len w M x k o : Nat}
    (h : TableHolds m base w M x k) (keep : Keeps (State.addr base) len w o m m')
    (fits : arrAt w 16 ≤ 8 * len) (ho : o < 8) (hk : k ≤ 8) : TableHolds m' base w M x k := by
  intro j hj
  rw [keeps_table_num keep fits ho (by omega_using [hk, hj])]
  exact h j hj

/-- A Montgomery product of `x^E R` and `x^d R` is `x^(E + d) R`. -/
theorem mont_mulpow {Y Y' X x E d R m : Nat} (hR : Nat.Coprime R m) (hY : Y % m = x ^ E * R % m)
    (hX : X % m = x ^ d * R % m) (h : Y' * R % m = Y * X % m) : Y' % m = x ^ (E + d) * R % m := by
  apply VG.Proof.Bignum.mont_cancel hR
  rw [h, Nat.mul_mod, hY, hX, ← Nat.mul_mod]
  congr 1
  rw [Nat.pow_add]
  ac_rfl

end VG.Proof.Bignum.Arm

end

end

/-! # The control blocks of the windowed ARMv7 exponentiation

Each reads and writes header words only (and registers): the table's
pointer and index, the digit and the count of pending bits. -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt)
open VG.Proof.X25519.Arm (Rest wp_ldr wp_dp wp_mov wp_str wp_cmp op2_reg op2_imm op2_lsl op2_lsr dpVal
  ofNat_beq_zero)

/-- The mask bit of an entry: one for the digit's. -/
theorem mask_bit : ∀ d < 8, ∀ j < 8,
    ((BitVec.ofNat 32 d ^^^ BitVec.ofNat 32 j) - 1) >>> 31 = if d = j then (1 : BitVec 32) else 0 := by
  decide

theorem stride_value (w : Nat) :
    (BitVec.ofNat 32 w + BitVec.ofNat 32 2) <<< 3 = BitVec.ofNat 32 (8 * (w + 2)) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 32 w + BitVec.ofNat 32 2) * BitVec.ofNat 32 8 = _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega_arith

theorem entry_next (base : BitVec 32) (w j : Nat) :
    base + BitVec.ofNat 32 (arrAt w (8 + j)) + BitVec.ofNat 32 (8 * (w + 2)) =
      base + BitVec.ofNat 32 (arrAt w (8 + (j + 1))) := by
  rw [Offset.add_add]
  congr 2
  simp only [arrAt, Proof.Rsa.Mont.hdrBytes]
  generalize 8 * (w + 2) = a
  rw [show 8 + (j + 1) = (8 + j) + 1 by omega_arith, Nat.add_mul (8 + j), Nat.one_mul]
  omega_arith

/-- The table's first entry, from array 7's address. -/
theorem tableStart_ok (s : State) {base : BitVec 32} {len w : Nat}
    (h : ArithmeticReady base len w s) :
    WP isa (.block tableStart) s fun t =>
      t.gpr .r12 = base + BitVec.ofNat 32 (arrAt w (8 + 0)) ∧ t.mem = s.mem ∧ Rest [.r1, .r12] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_arith
  have header := nativeHeader_of_layout s.mem base h.workspace.nowrap (Nat.le_refl _) h.layout
  rw [h.width] at header
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_arith)
  unfold tableStart
  refine wp_ldr (a := off (State.addr base) 120) (by decide) (addr 120 (by omega_arith))
    (h.workspace.read (by omega_arith)) fun u a => ?_
  refine wp_ldr (a := off (State.addr base) 48) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 48 (by omega_arith))
    (by rw [a.rd, a.wr]; exact h.workspace.read (by omega_arith)) fun v b => ?_
  refine wp_dp (op2_imm (by decide)) fun z c => ?_
  refine wp_mov (op2_lsl (by decide)) fun q d => ?_
  refine wp_dp (op2_reg _ _) fun t e => WP.block_nil ?_
  refine ⟨?_, e.mem.trans (d.mem.trans (c.mem.trans (b.mem.trans a.mem))),
    (a.rest (by decide)).trans ((b.rest (by decide)).trans ((c.rest (by decide)).trans
      ((d.rest (by decide)).trans (e.rest (by decide)))))⟩
  rw [e.gpr, dpVal, d.other .r12 (by decide), c.other .r12 (by decide), b.other .r12 (by decide), a.gpr,
    d.gpr, c.gpr, dpVal, b.gpr, a.mem, header.array 7 (by decide), header.count]
  change base + BitVec.ofNat 32 (arrAt w 7) + (BitVec.ofNat 32 w + BitVec.ofNat 32 2) <<< 3 = _
  rw [stride_value, Offset.add_add]
  congr 2
  simp only [arrAt, Proof.Rsa.Mont.hdrBytes]
  omega_arith

theorem index_next : ∀ j < 8, (BitVec.ofNat 32 (j + 1) - BitVec.ofNat 32 8 == 0) = decide (j + 1 = 8) := by
  decide

theorem pending_next : ∀ q < 3, (BitVec.ofNat 32 (q + 1) - BitVec.ofNat 32 3 == 0) = decide (q + 1 = 3) := by
  decide

/-- The next entry and its index; Z after the last. -/
theorem entryNext_ok (s : State) {base : BitVec 32} {len w j : Nat}
    (h : ArithmeticReady base len w s) (hj : j < 8)
    (entry : s.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j)))
    (index : s.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j) :
    WP isa (.block entryNext) s fun t =>
      t.mem = (s.mem.writeW (off (State.addr base) 220)
        (base + BitVec.ofNat 32 (arrAt w (8 + (j + 1))))).writeW
          (off (State.addr base) 228) (BitVec.ofNat 32 (j + 1)) ∧
      t.z = decide (j + 1 = 8) ∧ Rest [.r1, .r2] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_arith
  have header := nativeHeader_of_layout s.mem base h.workspace.nowrap (Nat.le_refl _) h.layout
  rw [h.width] at header
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_arith)
  unfold entryNext
  refine wp_ldr (a := off (State.addr base) 220) (by decide) (addr 220 (by omega_arith))
    (h.workspace.read (by omega_arith)) fun u a => ?_
  refine wp_ldr (a := off (State.addr base) 48) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 48 (by omega_arith))
    (by rw [a.rd, a.wr]; exact h.workspace.read (by omega_arith)) fun v b => ?_
  refine wp_dp (op2_imm (by decide)) fun z c => ?_
  refine wp_dp (op2_lsl (by decide)) fun q d => ?_
  have r0q : q.gpr .r0 = s.gpr .r0 := by
    rw [d.other .r0 (by decide), c.other .r0 (by decide), b.other .r0 (by decide), a.other .r0 (by decide)]
  have next : q.gpr .r1 = base + BitVec.ofNat 32 (arrAt w (8 + (j + 1))) := by
    rw [d.gpr, dpVal, c.other .r1 (by decide), b.other .r1 (by decide), a.gpr, entry,
      c.gpr, dpVal, b.gpr, a.mem, header.count]
    change base + BitVec.ofNat 32 (arrAt w (8 + j)) + (BitVec.ofNat 32 w + BitVec.ofNat 32 2) <<< 3 = _
    rw [stride_value, entry_next]
  refine wp_str (a := off (State.addr base) 220) (by decide) (by rw [r0q]; exact addr 220 (by omega_arith))
    (by rw [d.wr, c.wr, b.wr, a.wr]; exact h.workspace.write (by omega_arith)) fun y e => ?_
  have memY : y.mem = s.mem.writeW (off (State.addr base) 220)
      (base + BitVec.ofNat 32 (arrAt w (8 + (j + 1)))) := by
    rw [e.mem, d.mem, c.mem, b.mem, a.mem, next]
  have outsideY := writeW32_outside s.mem (State.addr base) (d := 220)
    (base + BitVec.ofNat 32 (arrAt w (8 + (j + 1)))) (by decide)
  rw [← memY] at outsideY
  refine wp_ldr (a := off (State.addr base) 228) (by decide)
    (by rw [congrFun e.gpr .r0, r0q]; exact addr 228 (by omega_arith))
    (by rw [e.rd, e.wr, d.rd, d.wr, c.rd, c.wr, b.rd, b.wr, a.rd, a.wr]; exact h.workspace.read (by omega_arith))
    fun g f => ?_
  refine wp_dp (op2_imm (by decide)) fun g2 f2 => ?_
  have value : g2.gpr .r1 = BitVec.ofNat 32 (j + 1) := by
    rw [f2.gpr, dpVal, f.gpr, outside_read32 outsideY (d := 228) (by decide) (by decide), index]
    exact (BitVec.ofNat_add _ _).symm
  refine wp_str (a := off (State.addr base) 228) (by decide)
    (by rw [f2.other .r0 (by decide), f.other .r0 (by decide), congrFun e.gpr .r0, r0q]; exact addr 228 (by omega_arith))
    (by rw [f2.wr, f.wr, e.wr, d.wr, c.wr, b.wr, a.wr]; exact h.workspace.write (by omega_arith)) fun g3 f3 => ?_
  refine wp_cmp (op2_imm (by decide)) fun t f4 zz => WP.block_nil ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [f4.mem, f3.mem, f2.mem, f.mem, memY, value]
  · rw [zz, congrFun f3.gpr .r1, value]
    exact index_next j hj
  · exact (a.rest (by decide)).trans ((b.rest (by decide)).trans ((c.rest (by decide)).trans
      ((d.rest (by decide)).trans ((e.rest _).trans ((f.rest (by decide)).trans ((f2.rest (by decide)).trans
        ((f3.rest _).trans (f4.rest _))))))))

/-- The table's first entry and index 0. -/
theorem tableInit_ok (s : State) {base : BitVec 32} {len w : Nat} (h : ArithmeticReady base len w s) :
    WP isa (.block tableInit) s fun t =>
      t.mem = (s.mem.writeW (off (State.addr base) 220) (base + BitVec.ofNat 32 (arrAt w (8 + 0)))).writeW
        (off (State.addr base) 228) (BitVec.ofNat 32 0) ∧ Rest [.r1, .r12] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_arith
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_arith)
  unfold tableInit
  apply WP.block_append_iff.mpr
  refine WP.mono (tableStart_ok s h) ?_
  rintro u ⟨r12, memU, restU⟩
  have r0u : u.gpr .r0 = s.gpr .r0 := restU.gpr .r0 (by decide)
  refine wp_str (a := off (State.addr base) 220) (by decide) (by rw [r0u]; exact addr 220 (by omega_arith))
    (by rw [restU.wr]; exact h.workspace.write (by omega_arith)) fun v a => ?_
  refine wp_mov (op2_imm (by decide)) fun z b => ?_
  refine wp_str (a := off (State.addr base) 228) (by decide)
    (by rw [b.other .r0 (by decide), congrFun a.gpr .r0, r0u]; exact addr 228 (by omega_arith))
    (by rw [b.wr, a.wr, restU.wr]; exact h.workspace.write (by omega_arith)) fun t c => WP.block_nil ?_
  refine ⟨?_, restU.trans ((a.rest _).trans ((b.rest (by decide)).trans (c.rest _)))⟩
  rw [c.mem, b.mem, a.mem, memU, b.gpr, r12]
  rfl

/-- The mask bit of the entry at index `j` for the digit `d`. -/
theorem scanBit_ok (s : State) {base : BitVec 32} {len w d j : Nat}
    (h : ArithmeticReady base len w s) (hd : d < 8) (hj : j < 8)
    (digit : s.mem.readW (off (State.addr base) 196) 32 = BitVec.ofNat 32 d)
    (index : s.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j) :
    WP isa (.block scanBit) s fun t =>
      t.gpr .r11 = (if d = j then 1 else 0) ∧ t.mem = s.mem ∧ Rest [.r1, .r2, .r11] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_arith
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_arith)
  unfold scanBit
  refine wp_ldr (a := off (State.addr base) 196) (by decide) (addr 196 (by omega_arith))
    (h.workspace.read (by omega_arith)) fun u a => ?_
  refine wp_ldr (a := off (State.addr base) 228) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 228 (by omega_arith))
    (by rw [a.rd, a.wr]; exact h.workspace.read (by omega_arith)) fun v b => ?_
  refine wp_dp (op2_reg _ _) fun z c => ?_
  refine wp_dp (op2_imm (by decide)) fun q e => ?_
  refine wp_mov (op2_lsr (by decide)) fun t f => WP.block_nil ?_
  refine ⟨?_, f.mem.trans (e.mem.trans (c.mem.trans (b.mem.trans a.mem))),
    (a.rest (by decide)).trans ((b.rest (by decide)).trans ((c.rest (by decide)).trans
      ((e.rest (by decide)).trans (f.rest (by decide)))))⟩
  rw [f.gpr, e.gpr, dpVal, c.gpr, dpVal, b.other .r1 (by decide), a.gpr, digit, b.gpr, a.mem, index]
  exact mask_bit d hd j hj

/-- No pending bits. -/
theorem windowReset_ok (s : State) {base : BitVec 32} {len w : Nat} (h : ArithmeticReady base len w s) :
    WP isa (.block windowReset) s fun t =>
      t.mem = (s.mem.writeW (off (State.addr base) 196) (BitVec.ofNat 32 0)).writeW
        (off (State.addr base) 204) (BitVec.ofNat 32 0) ∧ Rest [.r1] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_arith
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_arith)
  unfold windowReset
  refine wp_mov (op2_imm (by decide)) fun u a => ?_
  refine wp_str (a := off (State.addr base) 196) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 196 (by omega_arith))
    (by rw [a.wr]; exact h.workspace.write (by omega_arith)) fun v b => ?_
  refine wp_str (a := off (State.addr base) 204) (by decide)
    (by rw [congrFun b.gpr .r0, a.other .r0 (by decide)]; exact addr 204 (by omega_arith))
    (by rw [b.wr, a.wr]; exact h.workspace.write (by omega_arith)) fun t c => WP.block_nil ?_
  refine ⟨?_, (a.rest (by decide)).trans ((b.rest _).trans (c.rest _))⟩
  rw [c.mem, b.mem, a.mem, congrFun b.gpr .r1, a.gpr]
  rfl

/-- The next bit joins the digit and the count of pending bits; Z for three. -/
theorem windowBitValue_ok (s : State) {base : BitVec 32} {len w V p q : Nat}
    (h : ArithmeticReady base len w s) (hv : V < 2 ^ 32) (hq : q < 3)
    (byte : s.mem.readW (off (State.addr base) 200) 32 = BitVec.ofNat 32 V)
    (digit : s.mem.readW (off (State.addr base) 196) 32 = BitVec.ofNat 32 p)
    (pending : s.mem.readW (off (State.addr base) 204) 32 = BitVec.ofNat 32 q) :
    WP isa (.block windowBitValue) s fun t =>
      t.mem = (s.mem.writeW (off (State.addr base) 196) (BitVec.ofNat 32 (2 * p + V / 128 % 2))).writeW
        (off (State.addr base) 204) (BitVec.ofNat 32 (q + 1)) ∧
      t.z = decide (q + 1 = 3) ∧ Rest [.r1, .r2] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_arith
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_arith)
  unfold windowBitValue
  refine wp_ldr (a := off (State.addr base) 200) (by decide) (addr 200 (by omega_arith))
    (h.workspace.read (by omega_arith)) fun u a => ?_
  refine wp_mov (op2_lsr (by decide)) fun v b => ?_
  refine wp_dp (op2_imm (by decide)) fun z c => ?_
  have bit : z.gpr .r1 = BitVec.ofNat 32 (V / 128 % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [c.gpr, dpVal, b.gpr, a.gpr, byte, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow,
      show (1 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat]
    simp only [Nat.reducePow]
    omega_arith
  have r0z : z.gpr .r0 = s.gpr .r0 := by
    rw [c.other .r0 (by decide), b.other .r0 (by decide), a.other .r0 (by decide)]
  refine wp_ldr (a := off (State.addr base) 196) (by decide) (by rw [r0z]; exact addr 196 (by omega_arith))
    (by rw [c.rd, c.wr, b.rd, b.wr, a.rd, a.wr]; exact h.workspace.read (by omega_arith)) fun y d => ?_
  refine wp_dp (op2_lsl (by decide)) fun g e => ?_
  have joined : g.gpr .r2 = BitVec.ofNat 32 (2 * p + V / 128 % 2) := by
    rw [e.gpr, dpVal, d.other .r1 (by decide), bit, d.gpr, c.mem, b.mem, a.mem, digit,
      BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 32 (V / 128 % 2) + BitVec.ofNat 32 p * BitVec.ofNat 32 2 = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    omega_arith
  refine wp_str (a := off (State.addr base) 196) (by decide)
    (by rw [e.other .r0 (by decide), d.other .r0 (by decide), r0z]; exact addr 196 (by omega_arith))
    (by rw [e.wr, d.wr, c.wr, b.wr, a.wr]; exact h.workspace.write (by omega_arith)) fun k f => ?_
  have memK : k.mem = s.mem.writeW (off (State.addr base) 196) (BitVec.ofNat 32 (2 * p + V / 128 % 2)) := by
    rw [f.mem, e.mem, d.mem, c.mem, b.mem, a.mem, joined]
  have outsideK := writeW32_outside s.mem (State.addr base) (d := 196)
    (BitVec.ofNat 32 (2 * p + V / 128 % 2)) (by decide)
  rw [← memK] at outsideK
  have r0k : k.gpr .r0 = s.gpr .r0 := by
    rw [congrFun f.gpr .r0, e.other .r0 (by decide), d.other .r0 (by decide), r0z]
  refine wp_ldr (a := off (State.addr base) 204) (by decide) (by rw [r0k]; exact addr 204 (by omega_arith))
    (by rw [f.rd, f.wr, e.rd, e.wr, d.rd, d.wr, c.rd, c.wr, b.rd, b.wr, a.rd, a.wr]
        exact h.workspace.read (by omega_arith)) fun l g1 => ?_
  refine wp_dp (op2_imm (by decide)) fun l2 g2 => ?_
  have count : l2.gpr .r1 = BitVec.ofNat 32 (q + 1) := by
    rw [g2.gpr, dpVal, g1.gpr, outside_read32 outsideK (d := 204) (by decide) (by decide), pending]
    exact (BitVec.ofNat_add _ _).symm
  refine wp_str (a := off (State.addr base) 204) (by decide)
    (by rw [g2.other .r0 (by decide), g1.other .r0 (by decide), r0k]; exact addr 204 (by omega_arith))
    (by rw [g2.wr, g1.wr, f.wr, e.wr, d.wr, c.wr, b.wr, a.wr]; exact h.workspace.write (by omega_arith))
    fun l3 g3 => ?_
  refine wp_cmp (op2_imm (by decide)) fun t g4 zz => WP.block_nil ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [g4.mem, g3.mem, g2.mem, g1.mem, memK, count]
  · rw [zz, congrFun g3.gpr .r1, count]
    exact pending_next q hq
  · exact (a.rest (by decide)).trans ((b.rest (by decide)).trans ((c.rest (by decide)).trans
      ((d.rest (by decide)).trans ((e.rest (by decide)).trans ((f.rest _).trans ((g1.rest (by decide)).trans
        ((g2.rest (by decide)).trans ((g3.rest _).trans (g4.rest _)))))))))

end VG.Proof.Bignum.Arm

end

/-! # Selections among the layout's arrays and the table's entries -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt wOf Layout Keeps)
open VG.Proof.X25519.Arm (Rest wp_ldr wp_dp wp_mov op2_reg op2_imm dpVal)

/-- `selectRow` from arrays `a` or `b` (by the bit) to array `o`, any of the
first sixteen, then the workspace pointer from the stack; the registers set
up from `s0`, ready, with the same memory. -/
theorem selectAt_ok (s : State) {s0 : State} {base : BitVec 32} {len w o a b : Nat}
    (h : ArithmeticReady base len w s0) (mem : s.mem = s0.mem) (rest : Rest roundClobbers s0 s)
    (fits : arrAt w 16 ≤ 8 * len) (ho : o < 16) (ho0 : o ≠ 0) (ha : a < 16) (hb : b < 16)
    (p0 : s.gpr .r0 = base + BitVec.ofNat 32 (arrAt w o))
    (p10 : s.gpr .r10 = base + BitVec.ofNat 32 (arrAt w a))
    (p12 : s.gpr .r12 = base + BitVec.ofNat 32 (arrAt w b))
    (count : s.gpr .lr = BitVec.ofNat 32 (2 * w)) (bit : (s.gpr .r11).toNat ≤ 1) :
    WP isa (.seq selectRow (.block [.ldrSp .r0 0])) s fun t => ArithmeticReady base len w t ∧
      numAt t.mem (State.addr base) w o = (if (s.gpr .r11).toNat = 0 then
        numAt s0.mem (State.addr base) w a else numAt s0.mem (State.addr base) w b) ∧
      Outside (State.addr base) (arrAt w o) (8 * w) s0.mem t.mem ∧
      Keeps (State.addr base) len w o s0.mem t.mem ∧
      Frame [⟨State.addr base, 8 * len⟩] s0.mem t.mem ∧ Rest roundClobbers s0 t := by
  have ws := h.workspace.congr rest.wr
  have hw : 2 ≤ w := h.width ▸ h.layout.1
  have fo := Nat.le_trans (array_end_le (w := w) ho) fits
  have fa := Nat.le_trans (array_end_le (w := w) ha) fits
  have fb := Nat.le_trans (array_end_le (w := w) hb) fits
  have ctx : SelectCtx s base (8 * len) (arrAt w o) (arrAt w a) (arrAt w b) (2 * w) :=
    ⟨ws.nowrap, by omega_using [fo], by omega_using [fa], by omega_using [fb], array_select_separate w o a, array_select_separate w o b,
      ws.writable⟩
  rw [WP.seq_iff]
  refine WP.mono (selectAliasRow_ok s ctx (by omega_using [hw]) p0 p10 p12 count bit) ?_
  intro v inv
  have value := inv.value
  have outside := inv.outside
  rw [mem, ← numAt_native, ← numAt_native, ← numAt_native] at value
  rw [mem, show 4 * (2 * w) = 8 * w by omega_using []] at outside
  have frame := outside_workspace outside (size := 8 * len) (by omega_using [fo])
  have keeps := outside_array_keeps outside (len := len) (by have := ws.nowrap; omega_using [this])
  have restV : Rest roundClobbers s0 v :=
    rest.trans (inv.rest.mono (by decide))
  refine WP.mono (restoreBase_ok v
    (by rw [restV.rd, restV.wr, restV.sp]; exact h.stackRead)
    (saved_base_kept frame h.stackSep h.saved restV.sp)) ?_
  rintro t ⟨ptrT, memT, restT⟩
  rw [← memT] at frame keeps outside value
  have restT' := restV.trans (restT.mono (by decide))
  exact ⟨(h.after_array ho0 keeps frame restT' ptrT).1, value, outside, keeps, frame, restT'⟩

/-- Arrays outside the written one keep their numbers. -/
theorem outside_num {m m' : Mem} {base : BitVec 32} {len w o q : Nat}
    (outside : Outside (State.addr base) (arrAt w o) (8 * w) m m') (fits : arrAt w 16 ≤ 8 * len)
    (nowrap : base.toNat + 8 * len ≤ 2 ^ 32) (hq : q < 16) (neq : q ≠ o) :
    numAt m' (State.addr base) w q = numAt m (State.addr base) w q := by
  have fq := Nat.le_trans (array_end_le (w := w) hq) fits
  rw [numAt_native, numAt_native]
  apply outside.val32
  · have := array_sep (w := w) neq; omega_using [this]
  · omega_using [nowrap, fq]

theorem entryCopyArgs_ok (s : State) {base : BitVec 32} {len w a j : Nat}
    (h : ArithmeticReady base len w s) (ha : a < 8)
    (entry : s.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j))) :
    WP isa (.block (entryCopyArgs a)) s fun t =>
      t.gpr .r11 = 1 ∧ t.gpr .r12 = base + BitVec.ofNat 32 (arrAt w a) ∧
      t.gpr .lr = BitVec.ofNat 32 (2 * w) ∧
      t.gpr .r0 = base + BitVec.ofNat 32 (arrAt w (8 + j)) ∧
      t.gpr .r10 = base + BitVec.ofNat 32 (arrAt w (8 + j)) ∧
      t.mem = s.mem ∧ Rest [.r0, .r10, .r11, .r12, .lr] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have header := nativeHeader_of_layout s.mem base h.workspace.nowrap (Nat.le_refl _) h.layout
  rw [h.width] at header
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_using [hd, this])
  unfold entryCopyArgs
  refine wp_mov (op2_imm (by decide)) fun u a1 => ?_
  refine wp_ldr (a := off (State.addr base) (64 + 8 * a)) (by omega_using [ha])
    (by rw [a1.other .r0 (by decide)]; exact addr _ (by omega_using [ha, size]))
    (by rw [a1.rd, a1.wr]; exact h.workspace.read (by omega_using [ha, size])) fun v b => ?_
  refine wp_ldr (a := off (State.addr base) 48) (by decide)
    (by rw [b.other .r0 (by decide), a1.other .r0 (by decide)]; exact addr 48 (by omega_using [size]))
    (by rw [b.rd, b.wr, a1.rd, a1.wr]; exact h.workspace.read (by omega_using [size])) fun z c => ?_
  refine wp_dp (op2_reg _ _) fun q d => ?_
  refine wp_ldr (a := off (State.addr base) 220) (by decide)
    (by rw [d.other .r0 (by decide), c.other .r0 (by decide), b.other .r0 (by decide),
      a1.other .r0 (by decide)]; exact addr 220 (by omega_using [size]))
    (by rw [d.rd, d.wr, c.rd, c.wr, b.rd, b.wr, a1.rd, a1.wr]; exact h.workspace.read (by omega_using [size])) fun y e => ?_
  refine wp_mov (op2_reg _ _) fun t f => WP.block_nil ?_
  have r0 : y.gpr .r0 = base + BitVec.ofNat 32 (arrAt w (8 + j)) := by
    rw [e.gpr, d.mem, c.mem, b.mem, a1.mem, entry]
  refine ⟨?_, ?_, ?_, by rw [f.other .r0 (by decide)]; exact r0, by rw [f.gpr]; exact r0,
    f.mem.trans (e.mem.trans (d.mem.trans (c.mem.trans (b.mem.trans a1.mem)))),
    (a1.rest (by decide)).trans ((b.rest (by decide)).trans ((c.rest (by decide)).trans
      ((d.rest (by decide)).trans ((e.rest (by decide)).trans (f.rest (by decide))))))⟩
  · rw [f.other .r11 (by decide), e.other .r11 (by decide), d.other .r11 (by decide),
      c.other .r11 (by decide), b.other .r11 (by decide), a1.gpr]
  · rw [f.other .r12 (by decide), e.other .r12 (by decide), d.other .r12 (by decide),
      c.other .r12 (by decide), b.gpr, a1.mem]
    exact header.array a ha
  · rw [f.other .lr (by decide), e.other .lr (by decide), d.gpr, dpVal, c.gpr, b.mem, a1.mem,
      header.count, ← BitVec.ofNat_add, show w + w = 2 * w by omega_using []]

theorem scanArgs_ok (s : State) {base : BitVec 32} {len w j : Nat}
    (h : ArithmeticReady base len w s)
    (entry : s.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j))) :
    WP isa (.block scanArgs) s fun t =>
      t.gpr .r0 = base + BitVec.ofNat 32 (arrAt w 1) ∧ t.gpr .r10 = base + BitVec.ofNat 32 (arrAt w 1) ∧
      t.gpr .r12 = base + BitVec.ofNat 32 (arrAt w (8 + j)) ∧ t.gpr .lr = BitVec.ofNat 32 (2 * w) ∧
      t.mem = s.mem ∧ Rest [.r0, .r10, .r12, .lr] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have header := nativeHeader_of_layout s.mem base h.workspace.nowrap (Nat.le_refl _) h.layout
  rw [h.width] at header
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_using [hd, this])
  unfold scanArgs
  refine wp_ldr (a := off (State.addr base) 72) (by decide) (addr 72 (by omega_using [size]))
    (h.workspace.read (by omega_using [size])) fun u a => ?_
  refine wp_ldr (a := off (State.addr base) 220) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 220 (by omega_using [size]))
    (by rw [a.rd, a.wr]; exact h.workspace.read (by omega_using [size])) fun v b => ?_
  refine wp_ldr (a := off (State.addr base) 48) (by decide)
    (by rw [b.other .r0 (by decide), a.other .r0 (by decide)]; exact addr 48 (by omega_using [size]))
    (by rw [b.rd, b.wr, a.rd, a.wr]; exact h.workspace.read (by omega_using [size])) fun z c => ?_
  refine wp_dp (op2_reg _ _) fun q d => ?_
  refine wp_ldr (a := off (State.addr base) 72) (by decide)
    (by rw [d.other .r0 (by decide), c.other .r0 (by decide), b.other .r0 (by decide),
      a.other .r0 (by decide)]; exact addr 72 (by omega_using [size]))
    (by rw [d.rd, d.wr, c.rd, c.wr, b.rd, b.wr, a.rd, a.wr]; exact h.workspace.read (by omega_using [size]))
    fun t e => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, e.mem.trans (d.mem.trans (c.mem.trans (b.mem.trans a.mem))),
    (a.rest (by decide)).trans ((b.rest (by decide)).trans ((c.rest (by decide)).trans
      ((d.rest (by decide)).trans (e.rest (by decide)))))⟩
  · rw [e.gpr, d.mem, c.mem, b.mem, a.mem]
    exact header.array 1 (by decide)
  · rw [e.other .r10 (by decide), d.other .r10 (by decide), c.other .r10 (by decide),
      b.other .r10 (by decide), a.gpr]
    exact header.array 1 (by decide)
  · rw [e.other .r12 (by decide), d.other .r12 (by decide), c.other .r12 (by decide), b.gpr, a.mem, entry]
  · rw [e.other .lr (by decide), d.gpr, dpVal, c.gpr, b.mem, a.mem, header.count,
      ← BitVec.ofNat_add, show w + w = 2 * w by omega_using []]

/-- Array `a` is copied to entry `j`; nothing else changes. -/
theorem entryCopy_ok (s : State) {base : BitVec 32} {len w a j : Nat}
    (h : ArithmeticReady base len w s) (fits : arrAt w 16 ≤ 8 * len) (ha : a < 8) (hj : j < 8)
    (entry : s.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j))) :
    WP isa (entryCopy a) s fun t => ArithmeticReady base len w t ∧
      numAt t.mem (State.addr base) w (8 + j) = numAt s.mem (State.addr base) w a ∧
      Outside (State.addr base) (arrAt w (8 + j)) (8 * w) s.mem t.mem ∧
      Keeps (State.addr base) len w (8 + j) s.mem t.mem ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  rw [entryCopy, WP.seq_iff]
  refine WP.mono (entryCopyArgs_ok s h ha entry) ?_
  rintro u ⟨bit, p12, count, p0, p10, memU, restU⟩
  refine WP.mono (selectAt_ok u h memU (restU.mono (by decide)) fits (by omega_using [hj]) (by omega_using [])
    (by omega_using [hj]) (by omega_using [ha]) p0 p10 p12 count (by rw [bit]; decide)) ?_
  rintro t ⟨ready, value, outside, keeps, frame, rest⟩
  rw [bit] at value
  exact ⟨ready, value, outside, keeps, frame, rest⟩

end VG.Proof.Bignum.Arm

end

/-! ### `Bignum.Arm.WindowState`, which this module and modules that import it used -/

section

/-! # Writes to the control words of the header

The windowed exponentiation's controls are header words between bytes 128
and 255. Writing them changes nothing the arithmetic reads: the layout's
words (below byte 128) and every array. -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt wordAt wOf Layout)
open VG.Proof.X25519.Arm (Rest)

/-- Only header bytes 128 to 255 differ. -/
abbrev CtlOnly (base : BitVec 32) (m m' : Mem) : Prop := Outside (State.addr base) 128 128 m m'

theorem ctl_write (m : Mem) (base : BitVec 32) {d : Nat} (v : BitVec 32) (hd : 128 ≤ d) (hd' : d + 4 ≤ 256) :
    CtlOnly base m (m.writeW (off (State.addr base) d) v) :=
  (writeW32_outside m _ v (by omega_using [hd'])).mono hd (by omega_using [hd'])

theorem ctl_write2 (m : Mem) (base : BitVec 32) {d e : Nat} (v u : BitVec 32)
    (hd : 128 ≤ d) (hd' : d + 4 ≤ 256) (he : 128 ≤ e) (he' : e + 4 ≤ 256) :
    CtlOnly base m ((m.writeW (off (State.addr base) d) v).writeW (off (State.addr base) e) u) :=
  (ctl_write m base v hd hd').trans (ctl_write _ base u he he')

theorem arrAt_le {w a b : Nat} (h : a ≤ b) : arrAt w a ≤ arrAt w b := by
  simp only [arrAt, Proof.Rsa.Mont.hdrBytes]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- The number of any array of the first sixteen is unchanged. -/
theorem ctl_num {m m' : Mem} {base : BitVec 32} {len w q : Nat} (ctl : CtlOnly base m m')
    (fit : arrAt w (q + 1) ≤ 8 * len) (nowrap : base.toNat + 8 * len ≤ 2 ^ 32) :
    numAt m' (State.addr base) w q = numAt m (State.addr base) w q := by
  have := array_end_le (w := w) (show q < q + 1 by omega_using [])
  rw [numAt_native, numAt_native]
  apply ctl.val32
  · right; simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []
  · omega_using [fit, nowrap, this]

theorem ArithmeticReady.after_ctl {s t : State} {base : BitVec 32} {len w : Nat} {rs : List Reg}
    (h : ArithmeticReady base len w s) (ctl : CtlOnly base s.mem t.mem) (rest : Rest rs s t)
    (ptr : t.gpr .r0 = base) :
    ArithmeticReady base len w t ∧ Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem := by
  have nowrap := h.workspace.nowrap
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have width : wOf t.mem (State.addr base) = wOf s.mem (State.addr base) :=
    congrArg BitVec.toNat (ctl.word (d := 48) (by omega_using []) (by decide))
  have layout : Layout t.mem (State.addr base) len := by
    unfold Layout
    rw [width]
    refine ⟨h.layout.1, h.layout.2.1, h.layout.2.2.1, ?_⟩
    intro j hj
    change word t.mem (State.addr base) (8 * (8 + j)) = _
    rw [ctl.word (by omega_using [hj]) (by omega_using [hj])]
    exact h.layout.2.2.2 j hj
  have frame : Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem := outside_workspace ctl (by omega_using [size])
  have modulus : numAt t.mem (State.addr base) w 0 = numAt s.mem (State.addr base) w 0 :=
    ctl_num ctl (Nat.le_trans (arrAt_le (by decide)) fits) nowrap
  refine ⟨⟨h.workspace.congr rest.wr, layout, width.trans h.width, ptr, ?_, ?_, ?_, ?_, ?_⟩, frame⟩
  · have fit0 := Nat.le_trans (array_end_le (w := w) (j := 0) (k := 8) (by decide)) fits
    rw [ctl.word (d := arrAt w 0) (by right; simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []) (by omega_using [nowrap, fit0])]
    change (_ * (word t.mem (State.addr base) 56).toNat + 1) % 2 ^ 64 = 0
    rw [ctl.word (d := 56) (by omega_using []) (by decide)]
    exact h.inverse
  · rw [modulus]; exact h.modulus
  · rw [rest.rd, rest.wr, rest.sp]; exact h.stackRead
  · rw [rest.sp]; exact h.stackSep
  · exact saved_base_kept frame h.stackSep h.saved rest.sp

theorem ExpState.after_ctl {s t : State} {base : BitVec 32} {len w M x E : Nat} {rs : List Reg}
    (h : ExpState base len w M x E s) (ctl : CtlOnly base s.mem t.mem) (rest : Rest rs s t)
    (ptr : t.gpr .r0 = base) : ExpState base len w M x E t ∧ Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem := by
  obtain ⟨ready, frame⟩ := h.ready.after_ctl ctl rest ptr
  have fits : arrAt w 8 ≤ 8 * len := h.ready.width ▸ h.ready.layout.2.2.1
  have nowrap := h.ready.workspace.nowrap
  have num (q : Nat) (hq : q < 8) := ctl_num (len := len) (w := w) (q := q) ctl
    (Nat.le_trans (arrAt_le (by omega_using [hq])) fits) nowrap
  refine ⟨⟨ready, ?_, h.coprime, ?_, ?_, ?_, ?_, ?_, ?_⟩, frame⟩
  · rw [num 0 (by decide)]; exact h.modulus
  · rw [num 5 (by decide)]; exact h.inputBound
  · rw [num 5 (by decide)]; exact h.inputValue
  · rw [num 6 (by decide)]; exact h.powerBound
  · rw [num 6 (by decide)]; exact h.powerValue
  · rw [num 7 (by decide)]; exact h.one
  · rw [num 4 (by decide)]; exact h.r2

theorem TableHolds.after_ctl {m m' : Mem} {base : BitVec 32} {len w M x k : Nat}
    (h : TableHolds m base w M x k) (ctl : CtlOnly base m m') (fits : arrAt w 16 ≤ 8 * len)
    (nowrap : base.toNat + 8 * len ≤ 2 ^ 32) (hk : k ≤ 8) : TableHolds m' base w M x k := by
  intro j hj
  rw [ctl_num (len := len) ctl (Nat.le_trans (arrAt_le (by omega_using [hk, hj])) fits) nowrap]
  exact h j hj

/-- An operation that writes array `o` (not one the exponentiation keeps)
keeps the exponentiation's state. -/
theorem ExpState.after_other {s t : State} {base : BitVec 32} {len w M x E o : Nat}
    (h : ExpState base len w M x E s) (ready : ArithmeticReady base len w t)
    (keeps : VG.Proof.Rsa.Mont.Keeps (State.addr base) len w o s.mem t.mem)
    (h0 : o ≠ 0) (h4 : o ≠ 4) (h5 : o ≠ 5) (h6 : o ≠ 6) (h7 : o ≠ 7) : ExpState base len w M x E t := by
  have fits : arrAt w 8 ≤ 8 * len := h.ready.width ▸ h.ready.layout.2.2.1
  have op (q : Nat) (hq : q < 8) (h2 : q ≠ 2) (h3 : q ≠ 3) : VG.Proof.Rsa.Mont.Operand q :=
    ⟨hq, h2, h3⟩
  have num (q : Nat) (hq : q < 8) (h2 : q ≠ 2) (h3 : q ≠ 3) (ne : q ≠ o) :=
    keeps_array_num keeps fits (op q hq h2 h3) ne
  refine ⟨ready, ?_, h.coprime, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [num 0 (by decide) (by decide) (by decide) (Ne.symm h0)]; exact h.modulus
  · rw [num 5 (by decide) (by decide) (by decide) (Ne.symm h5)]; exact h.inputBound
  · rw [num 5 (by decide) (by decide) (by decide) (Ne.symm h5)]; exact h.inputValue
  · rw [num 6 (by decide) (by decide) (by decide) (Ne.symm h6)]; exact h.powerBound
  · rw [num 6 (by decide) (by decide) (by decide) (Ne.symm h6)]; exact h.powerValue
  · rw [num 7 (by decide) (by decide) (by decide) (Ne.symm h7)]; exact h.one
  · rw [num 4 (by decide) (by decide) (by decide) (Ne.symm h4)]; exact h.r2

end VG.Proof.Bignum.Arm

end

end

/-! # Building the table of the windowed ARMv7 exponentiation -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt Keeps Operand)
open VG.Proof.X25519.Arm (Rest wp_mov op2_imm)

theorem rest_round {rs : List Reg} {s t : State} (h : Rest rs s t) : Rest roundClobbers s t :=
  h.mono fun r _ => by cases r <;> simp [roundClobbers]

/-- The exponentiation's own controls: the exponent's pointer and count, the
bits left in the byte and the byte. -/
def KeepsExp (base : BitVec 32) (m m' : Mem) : Prop :=
  ∀ e ∈ [128, 132, 192, 200], m'.readW (off (State.addr base) e) 32 = m.readW (off (State.addr base) e) 32

theorem KeepsExp.refl (base : BitVec 32) (m : Mem) : KeepsExp base m m := fun _ _ => rfl

theorem KeepsExp.trans {base : BitVec 32} {m₁ m₂ m₃ : Mem} (h₁ : KeepsExp base m₁ m₂)
    (h₂ : KeepsExp base m₂ m₃) : KeepsExp base m₁ m₃ := fun e he => (h₂ e he).trans (h₁ e he)

theorem KeepsExp.of_keeps {m m' : Mem} {base : BitVec 32} {len w o : Nat}
    (keep : Keeps (State.addr base) len w o m m') (size : 256 ≤ 8 * len) : KeepsExp base m m' := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact keeps_header_readW keep size (by decide)

theorem KeepsExp.of_outside {m m' : Mem} {base : BitVec 32} {o n : Nat}
    (outside : Outside (State.addr base) o n m m') (ho : 204 ≤ o) : KeepsExp base m m' := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact outside_read32 outside (Or.inl (by omega_arith)) (by omega_arith)

/-- A header word that neither of two writes touches. -/
theorem read_after_writes (m : Mem) (base : BitVec 32) {d e a : Nat} (v u : BitVec 32)
    (hd : a + 4 ≤ d ∨ d + 4 ≤ a) (he : a + 4 ≤ e ∨ e + 4 ≤ a) (fit : d + 4 ≤ 256) (fit' : e + 4 ≤ 256)
    (fa : a + 4 ≤ 256) :
    ((m.writeW (off (State.addr base) d) v).writeW (off (State.addr base) e) u).readW
      (off (State.addr base) a) 32 = m.readW (off (State.addr base) a) 32 := by
  have o1 := writeW32_outside m (State.addr base) (d := d) v (by omega_arith)
  have o2 := writeW32_outside (m.writeW (off (State.addr base) d) v) (State.addr base) (d := e) u (by omega_arith)
  rw [outside_read32 o2 he (by omega_arith), outside_read32 o1 hd (by omega_arith)]

/-- Writes to header words 196 and later (the window's controls) alone. -/
theorem KeepsExp.of_writes (m : Mem) (base : BitVec 32) {d e : Nat} (v u : BitVec 32)
    (hd : 204 ≤ d ∨ d = 196) (hd' : d + 4 ≤ 256) (he : 204 ≤ e ∨ e = 196) (he' : e + 4 ≤ 256) :
    KeepsExp base m ((m.writeW (off (State.addr base) d) v).writeW (off (State.addr base) e) u) := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have o1 := writeW32_outside m (State.addr base) (d := d) v (by omega_arith)
  have o2 := writeW32_outside (m.writeW (off (State.addr base) d) v) (State.addr base) (d := e) u (by omega_arith)
  rw [outside_read32 o2 (by omega_arith) (by omega_arith), outside_read32 o1 (by omega_arith) (by omega_arith)]

/-- The table's first `j` entries are built, array 1 holds `x^(j-1) R`, and
the controls point to entry `j`. -/
structure BuildInv (base : BitVec 32) (len w M x j : Nat) (s : State) : Prop where
  power : ExpState base len w M x 0 s
  table : TableHolds s.mem base w M x j
  fits : arrAt w 16 ≤ 8 * len
  prodBound : numAt s.mem (State.addr base) w 1 < M
  prodValue : numAt s.mem (State.addr base) w 1 % M = x ^ (j - 1) * 2 ^ (64 * w) % M
  entry : s.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j))
  index : s.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j

theorem header_after_writes (m : Mem) (base : BitVec 32) (v u : BitVec 32) :
    ((m.writeW (off (State.addr base) 220) v).writeW (off (State.addr base) 228) u).readW
        (off (State.addr base) 220) 32 = v ∧
      ((m.writeW (off (State.addr base) 220) v).writeW (off (State.addr base) 228) u).readW
        (off (State.addr base) 228) 32 = u := by
  have outside := writeW32_outside (m.writeW (off (State.addr base) 220) v) (State.addr base) (d := 228) u
    (by decide)
  exact ⟨by rw [outside_read32 outside (d := 220) (by decide) (by decide), Mem.readW_writeW_self32],
    Mem.readW_writeW_self32 _ _ _⟩

/-- Array `a` copied to entry `j`, then the controls moved to entry `j + 1`:
the exponentiation's state, the entries before `j` and array 1 are kept. -/
theorem entryStep_ok (s : State) {base : BitVec 32} {len w M x E a j : Nat}
    (h : ExpState base len w M x E s) (table : TableHolds s.mem base w M x j) (fits : arrAt w 16 ≤ 8 * len)
    (ha : a < 8) (hj : j < 8)
    (entry : s.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j)))
    (index : s.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j)
    (bound : numAt s.mem (State.addr base) w a < M)
    (value : numAt s.mem (State.addr base) w a % M = x ^ j * 2 ^ (64 * w) % M) :
    WP isa (.seq (entryCopy a) (.block entryNext)) s fun t => ExpState base len w M x E t ∧
      TableHolds t.mem base w M x (j + 1) ∧
      numAt t.mem (State.addr base) w 1 = numAt s.mem (State.addr base) w 1 ∧
      t.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + (j + 1))) ∧
      t.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 (j + 1) ∧
      t.z = decide (j + 1 = 8) ∧ KeepsExp base s.mem t.mem ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  have nowrap := h.ready.workspace.nowrap
  have fe := Nat.le_trans (array_end_le (w := w) (show 8 + j < 16 by omega_arith)) fits
  have sepHdr (d : Nat) (hd : d + 4 ≤ 256) : d + 4 ≤ arrAt w (8 + j) := by
    simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_arith
  rw [WP.seq_iff]
  refine WP.mono (entryCopy_ok s h.ready fits ha hj entry) ?_
  rintro u ⟨ready, copied, outside, keeps, frameU, restU⟩
  have power := h.after_other ready keeps (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
  have entryU : u.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j)) := by
    rw [outside_read32 outside (Or.inl (sepHdr 220 (by decide))) (by omega_arith)]; exact entry
  have indexU : u.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j := by
    rw [outside_read32 outside (Or.inl (sepHdr 228 (by decide))) (by omega_arith)]; exact index
  have tableU : TableHolds u.mem base w M x (j + 1) := by
    intro i hi
    by_cases e : i = j
    · subst e; rw [copied]; exact ⟨bound, value⟩
    · rw [outside_num outside fits nowrap (by omega_arith) (by omega_arith)]; exact table i (by omega_arith)
  have prodU := outside_num outside fits nowrap (q := 1) (by omega_arith) (by omega_arith)
  refine WP.mono (entryNext_ok u ready hj entryU indexU) ?_
  rintro t ⟨memT, zT, restT⟩
  have ctl : CtlOnly base u.mem t.mem := by
    rw [memT]; exact ctl_write2 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have ptr : t.gpr .r0 = base := (restT.gpr .r0 (by simp)).trans ready.ptr
  obtain ⟨powerT, frameT⟩ := power.after_ctl ctl restT ptr
  obtain ⟨e220, e228⟩ := header_after_writes u.mem base (base + BitVec.ofNat 32 (arrAt w (8 + (j + 1))))
    (BitVec.ofNat 32 (j + 1))
  have keeps : KeepsExp base s.mem t.mem :=
    (KeepsExp.of_outside outside (by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_arith)).trans (by
      rw [memT]; exact KeepsExp.of_writes _ _ _ _ (Or.inl (by decide)) (by decide) (Or.inl (by decide)) (by decide))
  refine ⟨powerT, tableU.after_ctl ctl fits nowrap (by omega_arith), ?_, by rw [memT]; exact e220,
    by rw [memT]; exact e228, zT, keeps, frameU.trans frameT, restU.trans (rest_round restT)⟩
  rw [ctl_num (len := len) ctl (Nat.le_trans (arrAt_le (by decide)) fits) nowrap, prodU]

/-- One entry of the loop: `[1] := [1] · x R`, then copied to entry `j`. -/
theorem tableBody_ok (s : State) {base : BitVec 32} {len w M x j : Nat}
    (h : BuildInv base len w M x j s) (hj : 2 ≤ j) (hj' : j < 8) :
    WP isa tableBody s fun t => BuildInv base len w M x (j + 1) t ∧ t.z = decide (j + 1 = 8) ∧
      KeepsExp base s.mem t.mem ∧ Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  have fits := h.fits
  have size : 256 ≤ 8 * len := Nat.le_trans (by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_arith) fits
  rw [tableBody, WP.seq_iff]
  refine WP.mono (montOp_ok s h.power.ready (o := 1) (a := 1) (b := 5)
    (by simp [Operand, Proof.Rsa.Mont.aAcc, Proof.Rsa.Mont.aTmp])
    (by simp [Operand, Proof.Rsa.Mont.aAcc, Proof.Rsa.Mont.aTmp])
    (by simp [Operand, Proof.Rsa.Mont.aAcc, Proof.Rsa.Mont.aTmp]) (by decide)
    (by rw [h.power.modulus]; exact h.power.inputBound)) ?_
  rintro u ⟨ready, modulus, bound, value, keeps, frameU, restU⟩
  rw [h.power.modulus] at bound value
  have power := h.power.after_other ready keeps (by decide) (by decide) (by decide) (by decide) (by decide)
  have prod : numAt u.mem (State.addr base) w 1 % M = x ^ j * 2 ^ (64 * w) % M := by
    have := mont_mulx h.power.coprime h.prodValue h.power.inputValue value
    rwa [show j - 1 + 1 = j by omega_arith] at this
  have entryU := (keeps_header_readW keeps size (d := 220) (bits := 32) (by decide)).trans h.entry
  have indexU := (keeps_header_readW keeps size (d := 228) (bits := 32) (by decide)).trans h.index
  refine WP.mono (entryStep_ok u power (h.table.of_keeps keeps fits (by decide) (by omega_arith)) fits
    (a := 1) (by decide) hj' entryU indexU bound prod) ?_
  rintro t ⟨powerT, tableT, prodT, entryT, indexT, zT, keepsT, frameT, restT⟩
  refine ⟨⟨powerT, tableT, fits, by rw [prodT]; exact bound, ?_, entryT, indexT⟩, zT,
    (KeepsExp.of_keeps keeps size).trans keepsT, frameU.trans frameT, restU.trans restT⟩
  rw [prodT, show j + 1 - 1 = j by omega_arith]
  exact prod

theorem tableLoop_ok (s : State) {base : BitVec 32} {len w M x : Nat} (h : BuildInv base len w M x 2 s) :
    WP isa (.loop tableBody .ne) s fun t => BuildInv base len w M x 8 t ∧ KeepsExp base s.mem t.mem ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  let inv := fun k t => ∃ j, j + k = 8 ∧ 0 < k ∧ 2 ≤ j ∧ BuildInv base len w M x j t ∧
    KeepsExp base s.mem t.mem ∧ Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t
  refine WP.loop (M := isa) inv ?_ 6 s ?_
  · intro k t hk
    obtain ⟨j, hjk, hk, hj, hi, keeps, frame, rest⟩ := hk
    refine WP.mono (tableBody_ok t hi hj (by omega_arith)) ?_
    rintro u ⟨hu, hz, keepsU, frameU, restU⟩
    by_cases he : j + 1 = 8
    · left
      refine ⟨?_, he ▸ hu, keeps.trans keepsU, frame.trans frameU, rest.trans restU⟩
      change some (!u.z) = some false
      simp only [hz, he, decide_true, Bool.not_true]
    · right
      refine ⟨?_, k - 1, by omega_arith, j + 1, by omega_arith, by omega_arith, by omega_arith, hu, keeps.trans keepsU, frame.trans frameU,
        rest.trans restU⟩
      change some (!u.z) = some true
      simp only [hz, he, decide_false, Bool.not_false]
  · exact ⟨2, rfl, by decide, Nat.le_refl _, h, KeepsExp.refl _ _, Frame.refl _ _, Rest.refl _ _⟩

/-- Before entry `j` is built. -/
structure TablePre (base : BitVec 32) (len w M x j : Nat) (s : State) : Prop where
  power : ExpState base len w M x 0 s
  table : TableHolds s.mem base w M x j
  fits : arrAt w 16 ≤ 8 * len
  entry : s.mem.readW (off (State.addr base) 220) 32 = base + BitVec.ofNat 32 (arrAt w (8 + j))
  index : s.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j

theorem tableStage0_ok (s : State) {base : BitVec 32} {len w M x : Nat}
    (h : ExpState base len w M x 0 s) (fits : arrAt w 16 ≤ 8 * len) :
    WP isa (.block tableInit) s fun t => TablePre base len w M x 0 t ∧ KeepsExp base s.mem t.mem ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  refine WP.mono (tableInit_ok s h.ready) ?_
  rintro u ⟨memU, restU⟩
  have ctl : CtlOnly base s.mem u.mem := by
    rw [memU]; exact ctl_write2 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨powerU, frameU⟩ := h.after_ctl ctl restU ((restU.gpr .r0 (by simp)).trans h.ready.ptr)
  obtain ⟨e220, e228⟩ := header_after_writes s.mem base (base + BitVec.ofNat 32 (arrAt w (8 + 0)))
    (BitVec.ofNat 32 0)
  rw [← memU] at e220 e228
  refine ⟨⟨powerU, fun _ hi => absurd hi (Nat.not_lt_zero _), fits, e220, e228⟩, ?_, frameU, rest_round restU⟩
  rw [memU]; exact KeepsExp.of_writes _ _ _ _ (Or.inl (by decide)) (by decide) (Or.inl (by decide)) (by decide)

theorem tableStageStep_ok (s : State) {base : BitVec 32} {len w M x a j : Nat}
    (h : TablePre base len w M x j s) (ha : a < 8) (hj : j < 8)
    (bound : numAt s.mem (State.addr base) w a < M)
    (value : numAt s.mem (State.addr base) w a % M = x ^ j * 2 ^ (64 * w) % M) :
    WP isa (.seq (entryCopy a) (.block entryNext)) s fun t => TablePre base len w M x (j + 1) t ∧
      KeepsExp base s.mem t.mem ∧ Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t :=
  WP.mono (entryStep_ok s h.power h.table h.fits ha hj h.entry h.index bound value)
    fun _ ⟨power, table, _, entry, index, _, keeps, frame, rest⟩ =>
      ⟨⟨power, table, h.fits, entry, index⟩, keeps, frame, rest⟩

/-- Array 1 `:= x R`, for the loop. -/
theorem prodInit_ok (s : State) {base : BitVec 32} {len w M x : Nat} (h : TablePre base len w M x 2 s) :
    WP isa (.seq (.block [.mov .r11 (.imm 1)]) (selectArray 1 1 5)) s fun t => BuildInv base len w M x 2 t ∧
      KeepsExp base s.mem t.mem ∧ Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  have fits := h.fits
  have nowrap := h.power.ready.workspace.nowrap
  rw [WP.seq_iff]
  refine wp_mov (op2_imm (by decide)) fun z c => WP.block_nil ?_
  have readyZ : ArithmeticReady base len w z :=
    h.power.ready.of_mem c.mem (c.rest (ws := [.r11]) (by simp)) ((c.other .r0 (by decide)).trans h.power.ready.ptr)
  refine WP.mono (selectArray_ok z readyZ.workspace readyZ.layout readyZ.width readyZ.ptr
    (o := 1) (a := 1) (b := 5) (by decide) (by decide) (by decide) (by rw [c.gpr]; decide)
    readyZ.stackRead readyZ.stackSep readyZ.saved) ?_
  rintro q ⟨_, _, value, outside, frameQ, restQ, ptrQ⟩
  rw [c.gpr] at value
  have keeps := outside_array_keeps outside (len := len) (by omega_arith)
  have readyQ := (readyZ.after_array (by decide) keeps frameQ restQ ptrQ).1
  rw [c.mem] at keeps outside frameQ
  have powerQ := h.power.after_other readyQ keeps (by decide) (by decide) (by decide) (by decide) (by decide)
  have sepHdr (d : Nat) (hd : d + 4 ≤ 256) : d + 4 ≤ arrAt w 1 := by
    simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_arith
  have tableQ : TableHolds q.mem base w M x 2 := by
    intro i hi
    rw [outside_num outside fits nowrap (by omega_arith) (by omega_arith)]
    exact h.table i hi
  refine ⟨⟨powerQ, tableQ, fits, ?_, ?_, ?_, ?_⟩,
    KeepsExp.of_outside outside (by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_arith), frameQ,
    (rest_round (c.rest (ws := [.r11]) (by simp))).trans restQ⟩
  · rw [value, c.mem]; exact h.power.inputBound
  · rw [value, c.mem, show 2 - 1 = 1 from rfl, Nat.pow_one]; exact h.power.inputValue
  · rw [outside_read32 outside (Or.inl (sepHdr 220 (by decide))) (by omega_arith)]; exact h.entry
  · rw [outside_read32 outside (Or.inl (sepHdr 228 (by decide))) (by omega_arith)]; exact h.index

/-- The table built from the encoded input: `T[j] = x^j R mod M`. -/
theorem tableBuild_ok (s : State) {base : BitVec 32} {len w M x : Nat}
    (h : ExpState base len w M x 0 s) (fits : arrAt w 16 ≤ 8 * len) :
    WP isa tableBuild s fun t => ExpState base len w M x 0 t ∧ TableHolds t.mem base w M x 8 ∧
      KeepsExp base s.mem t.mem ∧ Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  rw [tableBuild, WP.seq_iff]
  refine WP.mono (tableStage0_ok s h fits) ?_
  rintro u ⟨preU, keepsU, frameU, restU⟩
  have step0 := tableStageStep_ok u preU (a := 6) (by decide) (by decide) preU.power.powerBound
    preU.power.powerValue
  rw [WP.seq_iff] at step0
  rw [WP.seq_iff]
  refine WP.mono step0 fun v hv => ?_
  rw [WP.seq_iff]
  refine WP.mono hv ?_
  rintro v ⟨preV, keepsV, frameV, restV⟩
  have step1 := tableStageStep_ok v preV (a := 5) (by decide) (by decide) preV.power.inputBound
    (by rw [Nat.pow_one]; exact preV.power.inputValue)
  rw [WP.seq_iff] at step1
  rw [WP.seq_iff]
  refine WP.mono step1 fun y hy => ?_
  rw [WP.seq_iff]
  refine WP.mono hy ?_
  rintro y ⟨preY, keepsY, frameY, restY⟩
  have init := prodInit_ok y preY
  rw [WP.seq_iff] at init
  rw [WP.seq_iff]
  refine WP.mono init fun z hz => ?_
  rw [WP.seq_iff]
  refine WP.mono hz ?_
  rintro q ⟨inv, keepsQ, frameQ, restQ⟩
  refine WP.mono (tableLoop_ok q inv) ?_
  rintro t ⟨invT, keepsT, frameT, restT⟩
  exact ⟨invT.power, invT.table, keepsU.trans (keepsV.trans (keepsY.trans (keepsQ.trans keepsT))),
    frameU.trans (frameV.trans (frameY.trans (frameQ.trans frameT))),
    restU.trans (restV.trans (restY.trans (restQ.trans restT)))⟩

end VG.Proof.Bignum.Arm
