module

public import VerifiedGarbage.Impl.Rsa.Arm.KeyDivCall
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Rsa.Arm.KdDiv
import VerifiedGarbage.Proof.Bignum.Arm.Row
import VerifiedGarbage.Proof.Framework.Omega


/-! # The key checks' low product on ARMv7 (`KeyDiv.mulLo`): a row per word of `[x]` -/

@[expose] public section

namespace VG.Proof.Rsa.Arm.KeyDiv

open VG VG.Arm VG.Impl.Rsa.Arm.KeyDiv VG.Proof.Rsa.Arm.Keys VG.Proof.Mont VG.Impl.Bignum.Arm
  VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest Upd Mupd Fupd wp_mov wp_dp wp_str wp_cmp wp_ldr op2_reg op2_imm op2_lsr op2_lsl dpVal)
open VG.Impl.Rsa.Arm.Keys (ptr copy)

/-- A row's arithmetic: `[o] = A = Xᵢ Y < P D` (for `P = 2^(32 i)`, `D = 2^(32 (w / 2))`)
before the row of word `xᵢ` at `i`, which adds `xᵢ Y` to `[o]`'s `w / 2 + 1` words from `i`,
whose words above them are zero: the row's carry is zero and `[o]` becomes `A + P xᵢ Y`. -/
theorem row_exact {P D A Y low old hi new c xi : Nat} (hlow : low < P)
    (hA : low + P * old + P * (2 ^ 32 * D) * hi = A) (hAb : A < P * D) (hxi : xi < 2 ^ 32) (hY : Y < D)
    (hrow : new + 2 ^ 32 * D * c = old + xi * Y) : hi = 0 ∧ low + P * new = A + P * xi * Y := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hlow
  have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) hY
  have hi0 : hi = 0 := by
    rcases Nat.eq_zero_or_pos hi with e | e
    · exact e
    · have h1 : P * D ≤ P * (2 ^ 32 * D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
      have h2 : P * (2 ^ 32 * D) ≤ P * (2 ^ 32 * D) * hi := Nat.le_mul_of_pos_right _ e
      omega_using [hA, hAb, h1, h2]
  subst hi0
  have hold : old < D := by
    have : P * old < P * D := by rw [Nat.mul_zero, Nat.add_zero] at hA; omega_using [hAb, hA]
    exact Nat.lt_of_mul_lt_mul_left this
  have hxY : xi * Y ≤ (2 ^ 32 - 1) * D := Nat.mul_le_mul (by omega_using [hxi]) (Nat.le_of_lt hY)
  have hc : c = 0 := by
    rcases Nat.eq_zero_or_pos c with e | e
    · exact e
    · have : 2 ^ 32 * D ≤ 2 ^ 32 * D * c := Nat.le_mul_of_pos_right _ e
      have e2 : (2 ^ 32 - 1) * D + D = 2 ^ 32 * D := by
        rw [← Nat.succ_mul]
      omega_using [hrow, hold, hxY, this]
  subst hc
  refine ⟨rfl, ?_⟩
  rw [Nat.mul_zero, Nat.add_zero] at hrow hA
  rw [← hA, hrow, Nat.mul_add, Nat.mul_assoc]
  omega_using []

/-- Rows of `n` words of `[x]` (`w / 2` for `none`). -/
abbrev rowsN : Option Nat → Nat → Nat
  | none, w => w / 2
  | some n, _ => n

/-- What `n` rows need: `1 ≤ n ≤ w / 2` and `4 n` an immediate. -/
def RowsOk : Option Nat → Nat → Prop
  | none, _ => True
  | some n, w => 1 ≤ n ∧ n ≤ w / 2 ∧ 4 * n < 256

theorem RowsOk.facts {n : Option Nat} {w : Nat} (h : RowsOk n w) (hw2 : 2 ≤ w) :
    1 ≤ rowsN n w ∧ rowsN n w ≤ w / 2 := by
  cases n with
  | none => exact ⟨by simp only [rowsN]; omega_using [hw2], Nat.le_refl _⟩
  | some t => exact ⟨h.1, h.2.1⟩

/-- The product's invariant before row `i`: `[o] = Xᵢ Y` for `Xᵢ` the low `i` words of
`[x]` and `Y = [y]` of `w / 2` words, `4 i` at 72, and only `[o]` and 72 changed since `s0`. -/
structure MulInv (s0 v : State) (B : BitVec 32) (Z w N o x y Y i : Nat) : Prop where
  ws : Ws v B Z w N
  c16 : slot v.mem B 16 = w
  J : slot v.mem B sJ = 4 * i
  hi : i ≤ w / 2
  val : num v.mem B w o = val32 v.mem (State.addr B) (arr w x) i * Y
  hY : num v.mem B w y = Y
  hYl : Y < 2 ^ (32 * (w / 2))
  keep : Keep B w [o] [sJ] s0.mem v.mem
  rest : Rest divRegs s0 v

theorem shr2_val {i : Nat} (hi : 4 * i < 2 ^ 32) : BitVec.ofNat 32 (4 * i) >>> 2 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hi]
  omega_using [hi]

theorem shl1_val {w : Nat} (_hw : w ≤ 1024) : BitVec.ofNat 32 w <<< 1 = BitVec.ofNat 32 (2 * w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega_using []

/-- The rows' end: `Z` set when row `k` is the last (`rowsN`). -/
theorem rowsEnd_ok {v : State} {w k : Nat} (n : Option Nat) (hn : RowsOk n w) (hw : w ≤ 1024) (hwe : w % 2 = 0)
    (r9 : v.gpr .r9 = BitVec.ofNat 32 w) (r0 : v.gpr .r0 = BitVec.ofNat 32 (4 * k)) (hk : 4 * k < 2 ^ 32) :
    WP isa (.block (rowsEnd n)) v fun v' => v'.mem = v.mem ∧ Rest [.r1] v v' ∧ v'.z = decide (k = rowsN n w) := by
  cases n with
  | none =>
    refine wp_mov (op2_lsl (by decide)) fun v6 U6 => ?_
    refine wp_cmp (op2_reg _ _) fun v7 F7 z7 => WP.block_nil ?_
    refine ⟨F7.mem.trans U6.mem, (U6.rest (by decide)).trans (F7.rest _), ?_⟩
    rw [z7, U6.other _ (by decide), r0, U6.gpr, r9, shl1_val hw]
    simp only [rowsN]
    by_cases e : k = w / 2
    · rw [show 4 * k = 2 * w by omega_using [hwe, e]]; simp [e]
    · have : BitVec.ofNat 32 (4 * k) - BitVec.ofNat 32 (2 * w) ≠ 0 := fun h0 => by
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have : (0 : BitVec 32).toNat = 0 := rfl
        omega_arith
      rw [show (BitVec.ofNat 32 (4 * k) - BitVec.ofNat 32 (2 * w) == 0) = false from
        beq_eq_false_iff_ne.mpr this]
      simp [e]
  | some t =>
    have ht := hn.2.2
    obtain henc : VG.Arm.encodable (BitVec.ofNat 32 (4 * t)) = true :=
      VG.Proof.RsaPkcs1Sig.Arm.encodable_of_lt (by rw [BitVec.toNat_ofNat]; omega_using [ht])
    refine wp_cmp (op2_imm henc) fun v7 F7 z7 => WP.block_nil ?_
    refine ⟨F7.mem, F7.rest _, ?_⟩
    rw [z7, r0]
    simp only [rowsN]
    by_cases e : k = t
    · subst e; simp
    · have : BitVec.ofNat 32 (4 * k) - BitVec.ofNat 32 (4 * t) ≠ 0 := fun h0 => by
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have : (0 : BitVec 32).toNat = 0 := rfl
        omega_arith
      rw [show (BitVec.ofNat 32 (4 * k) - BitVec.ofNat 32 (4 * t) == 0) = false from
        beq_eq_false_iff_ne.mpr this]
      simp [e]

/-- `mulRow o x y n`: row `i`, and `4 (i + 1)` at 72 with `Z` set when it is the last
(`rowsN n w`). -/
theorem mulRow_ok {s0 v : State} {B : BitVec 32} {Z w N o x y Y i : Nat} (I : MulInv s0 v B Z w N o x y Y i)
    (ho : o < N) (hx : x < N) (hy : y < N) (hN : N ≤ 256) (hox : o ≠ x) (hoy : o ≠ y) (n : Option Nat)
    (hn : RowsOk n w) (hwe : w % 2 = 0) (hi : i < rowsN n w) :
    WP isa (mulRow o x y n) v fun v' =>
      MulInv s0 v' B Z w N o x y Y (i + 1) ∧ (v'.z = decide (i + 1 = rowsN n w)) := by
  obtain hR := (hn.facts (by have := I.ws.wpos; omega_using [hwe, this])).2
  have h := I.ws
  have := h.wle
  have nw := h.nowrap
  obtain fo := h.arr_fit ho
  obtain fy := h.arr_fit hy
  obtain fx := h.arr_fit hx
  obtain go := h.fit64 ho
  obtain gy := h.fit64 hy
  obtain gx := h.fit64 hx
  obtain doy := arr_disj (w := w) hoy
  obtain dox := arr_disj (w := w) hox
  have hz' := h.hdr_le
  simp only [S] at fo fy fx go gy gx doy dox
  simp only [VG.Impl.Rsa.Arm.Keys.hdr] at hz'
  obtain tv : ∀ {o' v' : Nat}, slot v.mem B o' = v' → v.mem.readW (off (State.addr B) o') 32 = BitVec.ofNat 32 v' :=
    fun e => by rw [← e]; exact (ofNat_toNat32 _).symm
  rw [mulRow, wp_seq_blocks, WP.seq_iff]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ptr_ok h (r := .r0) (by decide) (j := o) (by omega_using [ho, hN]) fun u1 p1 r1 m1 h1 => ?_
  refine wp_ldrSlot h1 (d := sJ) (by decide) fun u2 U2 => ?_
  obtain h2 : Ws u2 B Z w N := h1.of_upd U2 (by decide) (by decide) (by decide)
  obtain v2 : u2.gpr .r2 = BitVec.ofNat 32 (4 * i) := by rw [U2.gpr, m1]; exact tv I.J
  refine wp_dp (op2_reg _ _) fun u3 U3 => ?_
  obtain h3 : Ws u3 B Z w N := h2.of_upd U3 (by decide) (by decide) (by decide)
  refine ptr_ok h3 (r := .r12) (by decide) (j := y) (by omega_using [hy, hN]) fun u4 p4 r4 m4 h4 => ?_
  refine wp_mov (op2_lsr (by decide)) fun u5 U5 => ?_
  obtain h5 : Ws u5 B Z w N := h4.of_upd U5 (by decide) (by decide) (by decide)
  refine wp_dp (op2_imm (by decide)) fun u6 U6 => ?_
  obtain h6 : Ws u6 B Z w N := h5.of_upd U6 (by decide) (by decide) (by decide)
  refine ptr_ok h6 (r := .r1) (by decide) (j := x) (by omega_using [hx, hN]) fun u7 p7 r7 m7 h7 => ?_
  refine wp_dp (op2_reg _ _) fun u8 U8 => ?_
  obtain h8 : Ws u8 B Z w N := h7.of_upd U8 (by decide) (by decide) (by decide)
  obtain a8 : State.addr (u8.gpr .r1 + BitVec.ofNat 32 0) = off (State.addr B) (arr w x + 4 * i) := by
    rw [U8.gpr, dpVal, p7, r7.gpr (.r2) (by decide), U6.other (.r2) (by decide), U5.other (.r2) (by decide),
      r4.gpr (.r2) (by decide), U3.other (.r2) (by decide), v2, BitVec.add_zero, add_ofNat_assoc]
    exact h.addr (by omega_using [hwe, hi, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz'])
  refine wp_ldr (by decide) a8 (by rw [U8.rd, U8.wr, r7.rd, r7.wr, U6.rd, U6.wr, U5.rd, U5.wr, r4.rd, r4.wr, U3.rd,
    U3.wr, U2.rd, U2.wr, r1.rd, r1.wr]; exact h.read (by omega_using [hwe, hi, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz'])) fun u9 U9 => ?_
  obtain h9 : Ws u9 B Z w N := h8.of_upd U9 (by decide) (by decide) (by decide)
  refine wp_mov (op2_imm (by decide)) fun u U10 => WP.block_nil ?_
  obtain hu : Ws u B Z w N := h9.of_upd U10 (by decide) (by decide) (by decide)
  obtain mu : u.mem = v.mem := by
    rw [U10.mem, U9.mem, U8.mem, m7, U6.mem, U5.mem, m4, U3.mem, U2.mem, m1]
  obtain restU : Rest divRegs v u :=
    ((r1.mono (by decide)).trans ((U2.rest (by decide)).trans (U3.rest (by decide)))).trans
      (((r4.mono (by decide)).trans ((U5.rest (by decide)).trans (U6.rest (by decide)))).trans
        ((r7.mono (by decide)).trans ((U8.rest (by decide)).trans ((U9.rest (by decide)).trans (U10.rest (by decide))))))
  obtain q0 : u.gpr .r0 = B + BitVec.ofNat 32 (arr w o + 4 * i) := by
    rw [U10.other _ (by decide), U9.other _ (by decide), U8.other _ (by decide), r7.gpr _ (by decide),
      U6.other _ (by decide), U5.other _ (by decide), r4.gpr _ (by decide), U3.gpr, dpVal, U2.other _ (by decide), p1,
      v2, add_ofNat_assoc]
  obtain q12 : u.gpr .r12 = B + BitVec.ofNat 32 (arr w y) := by
    rw [U10.other _ (by decide), U9.other _ (by decide), U8.other _ (by decide), r7.gpr _ (by decide),
      U6.other _ (by decide), U5.other _ (by decide), p4]
  obtain qlr : u.gpr .lr = BitVec.ofNat 32 (w / 2 + 1) := by
    rw [U10.other _ (by decide), U9.other _ (by decide), U8.other _ (by decide), r7.gpr _ (by decide), U6.gpr, dpVal,
      U5.gpr, h4.r9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega_using [this]
  obtain q1 : (u.gpr .r1).toNat = w32 v.mem (State.addr B) (arr w x + 4 * i) := by
    rw [U10.other _ (by decide), U9.gpr, U8.mem, m7, U6.mem, U5.mem, m4, U3.mem, U2.mem, m1]
  obtain q11 : (u.gpr .r11).toNat = 0 := by rw [U10.gpr]; rfl
  obtain rc : RowCtx u B Z (arr w o + 4 * i) (arr w y) (w / 2 + 1) :=
    ⟨h.nowrap, by omega_using [hwe, hi, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz'], by omega_using [hwe, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz'], by omega_using [hi, hR, doy], by rw [restU.wr]; exact h.writable⟩
  rw [WP.seq_iff]
  refine WP.mono (WP.keep [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .r10, .r11, .r12, .lr]
    (row_ok u rc (by omega_using []) q0 q12 qlr) (by decide)) fun v1 ⟨inv, kv⟩ => ?_
  obtain h81 : v1.gpr .r8 = B := by rw [kv.gpr _ (by decide), hu.r8]
  obtain hA : (State.addr B).toNat + Z ≤ 2 ^ 32 := by simp only [State.addr, BitVec.toNat_setWidth]; omega_using [nw]
  obtain o0 : 160 ≤ arr w o := Nat.le_add_right _ _
  obtain x0 : 160 ≤ arr w x := Nat.le_add_right _ _
  obtain y0 : 160 ≤ arr w y := Nat.le_add_right _ _
  obtain s16 : slot v1.mem B 16 = w := by
    simp only [slot]; rw [inv.outside.w32 (by omega_using [hwe, hi, hR, this, fo, fy, fx, go, gy, gx, doy, dox, o0]) (by omega_using []), mu]; exact I.c16
  refine kctx_ok (h.m.of (by rw [kv.wr, restU.wr])) h81 s16 h.wpos this fun v2 W2 R2 m2 => ?_
  refine wp_ldrSlot W2 (d := sJ) (by decide) fun v3 U3' => ?_
  obtain sJ1 : slot v1.mem B sJ = 4 * i := by
    simp only [slot]; rw [inv.outside.w32 (Or.inl (by simp only [sJ]; omega_using [o0])) (by simp only [sJ]; omega_using []), mu]
    exact I.J
  refine wp_dp (op2_imm (by decide)) fun v4 U4 => ?_
  obtain W4 : Ws v4 B Z w N := (W2.of_upd U3' (by decide) (by decide) (by decide)).of_upd U4 (by decide) (by decide)
    (by decide)
  obtain aJ : State.addr (v4.gpr .r8 + BitVec.ofNat 32 sJ) = off (State.addr B) sJ :=
    (congrArg (fun z => State.addr (z + BitVec.ofNat 32 sJ)) W4.r8).trans (h.addr (d := sJ) (by simp only [sJ]; omega_using [hz']))
  obtain wJ : InRegions v4.wr (off (State.addr B) sJ) 4 :=
    (U4.wr.trans (U3'.wr.trans (R2.wr.trans (kv.wr.trans restU.wr)))) ▸ h.write (d := sJ) (by simp only [sJ]; omega_using [hz'])
  refine wp_str (by decide) aJ wJ fun v5 U5' => ?_
  obtain r04 : v4.gpr .r0 = BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [U4.gpr, dpVal, U3'.gpr, m2]
    rw [show v1.mem.readW (off (State.addr B) sJ) 32 = BitVec.ofNat 32 (4 * i) by
      rw [← sJ1]; exact (ofNat_toNat32 _).symm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (4 : BitVec 32).toNat = 4 from rfl]; omega_using []
  obtain m5 : v5.mem = v1.mem.writeW (off (State.addr B) sJ) (BitVec.ofNat 32 (4 * (i + 1))) := by
    rw [U5'.mem, r04, U4.mem, U3'.mem, m2]
  obtain r05 : v5.gpr .r0 = BitVec.ofNat 32 (4 * (i + 1)) := by rw [U5'.gpr, r04]
  refine WP.mono (rowsEnd_ok n hn this hwe (by rw [U5'.gpr, U4.other _ (by decide), U3'.other _ (by decide), W2.r9])
    r05 (by omega_using [hwe, hi, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz', hA, o0, x0, y0])) fun v7 ⟨m75, R7, z7⟩ => ?_
  have m7 : v7.mem = v5.mem := m75
  obtain W7 : Ws v7 B Z w N := (W4.of_mupd U5').rest R7
  -- The value.
  have vv := inv.value
  rw [q1, q11, mu, Nat.add_zero] at vv
  obtain hlow : val32 v1.mem (State.addr B) (arr w o) i = val32 v.mem (State.addr B) (arr w o) i := by
    rw [inv.outside.val32 (Or.inl (by omega_using [])) (by omega_using [hwe, hi, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz', hA, o0, x0, y0]), mu]
  obtain hxv : ∀ k, k ≤ w + 2 → val32 v1.mem (State.addr B) (arr w x) k = val32 v.mem (State.addr B) (arr w x) k :=
    fun k hk => by rw [inv.outside.val32 (by omega_using [hwe, hi, hR, this, fo, fy, fx, go, gy, gx, doy, dox, o0, x0, hk]) (by omega_using [gx, hk]), mu]
  obtain hyv : ∀ k, k ≤ w + 2 → val32 v1.mem (State.addr B) (arr w y) k = val32 v.mem (State.addr B) (arr w y) k :=
    fun k hk => by rw [inv.outside.val32 (by omega_using [hwe, hi, hR, this, fo, fy, fx, go, gy, gx, doy, dox, o0, y0, hk]) (by omega_using [gy, hk]), mu]
  obtain sJw : ∀ {d k}, d + 4 * k ≤ 2 ^ 64 → (d + 4 * k ≤ sJ ∨ sJ + 4 ≤ d) →
      val32 v7.mem (State.addr B) d k = val32 v1.mem (State.addr B) d k := fun hf hd => by
    rw [m7, m5, Outside.val32 (writeW32_outside _ _ _ (by simp only [sJ]; omega_using [])) hd hf]
  obtain ew : w = i + ((w / 2 + 1) + (w - i - (w / 2 + 1))) := by omega_using [hi, hR]
  obtain hK : (2 : Nat) ^ (32 * (w / 2 + 1)) = 2 ^ 32 * 2 ^ (32 * (w / 2)) := by
    rw [← Nat.pow_add]; congr 1; omega_using []
  obtain hYt : val32 v.mem (State.addr B) (arr w y) (w / 2 + 1) = Y := by
    have := I.hY; simp only [num] at this
    rw [val32_low _ _ _ (show w / 2 + 1 ≤ w by omega_using [ew]), this,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le I.hYl (Nat.pow_le_pow_right (by decide) (by omega_using [])))]
  have hval := I.val
  simp only [num] at hval
  rw [ew, val32_append _ _ _ i, val32_append _ _ _ (w / 2 + 1) (w - i - (w / 2 + 1)), ← ew, hK, Nat.mul_add,
    ← Nat.add_assoc, ← Nat.mul_assoc] at hval
  rw [hYt, hK] at vv
  obtain hxi : w32 v.mem (State.addr B) (arr w x + 4 * i) < 2 ^ 32 := q1 ▸ BitVec.isLt _
  obtain ⟨hi0, R⟩ := row_exact (val32_lt _ _ _ _) hval
    (Nat.mul_lt_mul_of_lt_of_le (val32_lt _ _ _ _) (Nat.le_of_lt I.hYl) (Nat.two_pow_pos _)) hxi I.hYl vv
  obtain o7 : val32 v7.mem (State.addr B) (arr w o) w = val32 v1.mem (State.addr B) (arr w o) w :=
    sJw (by omega_using [hwe, hR, this, fo, fy, fx, go, gy, gx, doy, dox, o0, ew]) (Or.inr (by simp only [sJ]; omega_using [o0]))
  obtain hhi : val32 v1.mem (State.addr B) (arr w o + 4 * i + 4 * (w / 2 + 1)) (w - i - (w / 2 + 1)) =
      val32 v.mem (State.addr B) (arr w o + 4 * i + 4 * (w / 2 + 1)) (w - i - (w / 2 + 1)) := by
    rw [inv.outside.val32 (Or.inr (by omega_using [])) (by omega_using [hwe, hi, hR, this, fo, fy, fx, go, gy, gx, doy, dox, o0, ew]), mu]
  refine ⟨⟨W7, ?_, ?_, by omega_using [hwe, hi, hR, this, fo, fy, fx, go, gy, gx, doy, dox, ew], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [slot]; rw [m7, m5, w32_write_ne hA (by simp only [sJ]; omega_using [hz']) (by omega_using [hz']) (by simp only [sJ]; omega_using [])]
    exact s16
  · simp only [slot]; rw [m7, m5, w32_write_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hwe, hi, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz', hA, o0, x0, y0, ew])]
  · simp only [num]
    rw [o7, ew, val32_append _ _ _ i, val32_append _ _ _ (w / 2 + 1) (w - i - (w / 2 + 1)), ← ew, hlow, hhi, hi0, Nat.mul_zero, Nat.add_zero,
      sJw (d := arr w x) (k := i + 1) (by omega_using [hwe, hi, hR, this, nw, fo, fy, fx, go, gy, gx, doy, dox, hz', hA, o0, x0, ew]) (Or.inr (by simp only [sJ]; omega_using [x0])), hxv _ (by omega_using [hwe, hi, hR, this, fo, fy, fx, go, gy, gx, doy, dox, ew]), val32_succ _ _ (arr w x) i,
      Nat.add_mul, R, Nat.mul_assoc]
  · simp only [num]; rw [sJw (d := arr w y) (k := w) (by omega_using [hwe, hR, this, fo, fy, fx, go, gy, gx, doy, dox, y0, ew]) (Or.inr (by simp only [sJ]; omega_using [y0])), hyv _ (by omega_using [])]
    have := I.hY; simp only [num] at this; exact this
  · exact I.hYl
  · rw [m7, m5]
    refine (I.keep.trans ?_).trans (keep_write _ _ (by simp) (by simp only [sJ]; omega_using []))
    rw [← mu]
    exact Keep.of_arr (d := 4 * i) inv.outside (by simp only [S]; omega_using [hwe, hi, hR, this, fo, fy, fx, go, gy, gx, doy, dox, ew]) (by simp)
  · refine I.rest.trans (rest_back h W7 (ws := divRegs ++ [.r7, .r8, .r9]) ?_)
    exact ((restU.mono (by decide)).trans (kv.mono (by decide))).trans ((R2.mono (by decide)).trans
      (((U3'.rest (by decide)).trans (U4.rest (by decide))).trans ((U5'.rest _).trans (R7.mono (by decide)))))
  · exact z7

/-- `mulLo`'s start: `[o] := 0`, then `0` at 72. -/
theorem mulInit_ok {s : State} {B : BitVec 32} {Z w N o y : Nat} (x : Nat) (h : Ws s B Z w N) (ho : o < N)
    (hy : y < N) (hN : N ≤ 256) (hoy : o ≠ y) (ho0 : o ≠ 0) (h16 : slot s.mem B 16 = w) (hw2 : 2 ≤ w)
    (hz : num s.mem B w 0 = 0) (hYl : num s.mem B w y < 2 ^ (32 * (w / 2))) :
    WP isa (copy o 0) s fun v1 => Ws v1 B Z w N ∧ WP isa (.block [.mov .r0 (.imm 0), .str .r0 .r8 sJ]) v1
      fun v => MulInv s v B Z w N o x y (num s.mem B w y) 0 := by
  have := h.wle
  have nw := h.nowrap
  have hz' := h.hdr_le
  simp only [VG.Impl.Rsa.Arm.Keys.hdr] at hz'
  refine WP.mono (copy_ok h ho (by omega) hN ho0) fun v1 ⟨W1, K1, C1, R1, _⟩ => ⟨W1, ?_⟩
  refine wp_mov (op2_imm (by decide)) fun v2 U2 => ?_
  obtain W2 : Ws v2 B Z w N := W1.of_upd U2 (by decide) (by decide) (by decide)
  obtain aJ : State.addr (v2.gpr .r8 + BitVec.ofNat 32 sJ) = off (State.addr B) sJ :=
    (congrArg (fun z => State.addr (z + BitVec.ofNat 32 sJ)) W2.r8).trans (h.addr (d := sJ) (by simp only [sJ]; omega))
  obtain wJ : InRegions v2.wr (off (State.addr B) sJ) 4 :=
    (U2.wr.trans (R1.wr)) ▸ h.write (d := sJ) (by simp only [sJ]; omega)
  refine wp_str (by decide) aJ wJ fun v3 U3 => WP.block_nil ?_
  obtain W3 : Ws v3 B Z w N := W2.of_mupd U3
  obtain m3 : v3.mem = v1.mem.writeW (off (State.addr B) sJ) (0 : BitVec 32) := by rw [U3.mem, U2.gpr, U2.mem]
  obtain K3 : Keep B w [o] [sJ] s.mem v3.mem := by
    rw [m3]; exact K1.mono.trans (keep_write _ _ (by simp) (by simp only [sJ]; omega))
  refine ⟨W3, ?_, ?_, by omega, ?_, K3.num (by simpa using hoy) (by decide) (h.fit64 hy), hYl, K3,
    (R1.mono (by decide)).trans ((U2.rest (by decide)).trans (U3.rest _))⟩
  · rw [K3.slot (by decide) (by decide)]; exact h16
  · simp only [slot]; rw [m3, w32_write_self]; rfl
  · rw [show num v3.mem B w o = num v1.mem B w o by
      simp only [num]; rw [m3, Outside.val32 (writeW32_outside _ _ _ (by simp only [sJ]; omega))
        (Or.inr (by have : 160 ≤ arr w o := Nat.le_add_right _ _; simp only [sJ]; omega)) (h.fit64 ho |> fun g => by
          simp only [S] at g; omega)], C1, hz]
    simp only [val32, Nat.zero_mul]

/-- `mulLo`'s rows, from the invariant before row 0. -/
theorem mulLoop_ok {s0 v : State} {B : BitVec 32} {Z w N o x y Y : Nat} (I0 : MulInv s0 v B Z w N o x y Y 0)
    (ho : o < N) (hx : x < N) (hy : y < N) (hN : N ≤ 256) (hox : o ≠ x) (hoy : o ≠ y) (hw : w % 2 = 0)
    (hw2 : 2 ≤ w) (n : Option Nat) (hn : RowsOk n w) {X : Nat} (hX : num s0.mem B w x = X) :
    WP isa (.loop (mulRow o x y n) .ne) v fun v' => Ws v' B Z w N ∧
      num v'.mem B w o = X % 2 ^ (32 * rowsN n w) * Y % 2 ^ (32 * w) ∧
      Keep B w [o] [sJ] s0.mem v'.mem ∧ Rest divRegs s0 v' := by
  obtain gx := I0.ws.fit64 hx
  obtain ⟨hR1, hR⟩ := hn.facts hw2
  refine WP.loop (M := isa) (fun k v => ∃ i, k = rowsN n w - i ∧ i < rowsN n w ∧ MulInv s0 v B Z w N o x y Y i) ?_
    (rowsN n w) v ⟨0, by omega_using [], by omega_using [hR1], I0⟩
  rintro k v ⟨i, rfl, hi, I⟩
  refine WP.mono (mulRow_ok I ho hx hy hN hox hoy n hn hw hi) fun v' ⟨I', z'⟩ => ?_
  by_cases e : i + 1 = rowsN n w
  · left
    refine ⟨?_, ?_⟩
    · change some (!v'.z) = some false
      rw [z']; simp only [e, decide_true, Bool.not_true]
    · refine ⟨I'.ws, ?_, I'.keep, I'.rest⟩
      obtain hXY : X % 2 ^ (32 * rowsN n w) * Y < 2 ^ (32 * w) := by
        have := Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt X (Nat.two_pow_pos (32 * rowsN n w))) (Nat.le_of_lt I'.hYl)
          (Nat.two_pow_pos _)
        rw [← Nat.pow_add] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega_using [hR]))
      rw [I'.val, e, Nat.mod_eq_of_lt hXY, val32_low _ _ _ (show rowsN n w ≤ w by omega_using [hR])]
      have := I'.keep.num (j := x) (by simpa using hox) (by decide) gx
      simp only [num] at this hX ⊢
      rw [this, hX]
  · right
    refine ⟨?_, rowsN n w - (i + 1), by omega_using [hi], i + 1, rfl, by omega_using [hi, e], I'⟩
    change some (!v'.z) = some true
    rw [z']; simp only [e, decide_false, Bool.not_false]

/-- `mulLo o x y n`: `[o] := X' Y` for `X'` the low `n` words of `X = [x]` (`w / 2` for `none`) and
`Y = [y]` of `w / 2`, `w` even. -/
theorem mulLo_ok {s : State} {B : BitVec 32} {Z w N o x y : Nat} (h : Ws s B Z w N) (ho : o < N) (hx : x < N)
    (hy : y < N) (hN : N ≤ 256) (hox : o ≠ x) (hoy : o ≠ y) (ho0 : o ≠ 0)
    (h16 : slot s.mem B 16 = w) (hw : w % 2 = 0) (hw2 : 2 ≤ w) {n : Option Nat} {X Y : Nat}
    (hX : num s.mem B w x = X) (hY : num s.mem B w y = Y)
    (hYl : Y < 2 ^ (32 * (w / 2))) (hz : num s.mem B w 0 = 0) (hn : RowsOk n w := by trivial) :
    WP isa (mulLo o x y n) s fun v => Ws v B Z w N ∧ num v.mem B w o = X % 2 ^ (32 * rowsN n w) * Y % 2 ^ (32 * w) ∧
      Keep B w [o] [sJ] s.mem v.mem ∧ Rest divRegs s v := by
  rw [mulLo]
  simp only [VG.Impl.Rsa.Arm.Keys.seqs]
  rw [WP.seq_iff]
  refine WP.mono (mulInit_ok x h ho hy hN hoy ho0 h16 hw2 hz (hY ▸ hYl)) fun v1 ⟨_, h1⟩ => ?_
  rw [WP.seq_iff]
  refine WP.mono h1 fun v I0 => ?_
  rw [hY] at I0
  exact mulLoop_ok I0 ho hx hy hN hox hoy hw hw2 n hn hX

end VG.Proof.Rsa.Arm.KeyDiv

end

/-! # The key checks' division on ARMv7 (`KeyDiv.divW`) is constant time

The pieces between the loads of the window's offset (72) are checked by the
taint analysis (the instances' `DivTaint`). Between them, each run carries
`Ws`, `w` (16), the offset, and the rest of the step's correctness; the
registers a piece needs public are the same in both runs by the facts of the
piece before it. The steps' count is the same in both (`loop_ok`).
-/

@[expose] public section

/-! ## The key checks' low product on ARMv7 (`KeyDiv.mulLo`) is constant time

Its pieces between the loads of the row's offset (72) are checked by the taint
analysis (the instances' `MulTaint`), from registers that correctness gives
both runs alike; the rows' count is the same in both (`mulRow_ok`).
-/

namespace VG.Proof.Rsa.Arm.KeyDiv

open VG VG.Arm VG.Impl.Rsa.Arm.KeyDiv VG.Proof.Rsa.Arm.Keys VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest Upd)
open VG.Impl.Rsa.Arm.Keys (ptr copy)

theorem wp_and {c : Prog isa} {s : State} {P Q : State → Prop} (h₁ : WP isa c s P) (h₂ : WP isa c s Q) :
    WP isa c s fun t => P t ∧ Q t := by
  obtain ⟨t, s', e, p⟩ := h₁
  obtain ⟨t', s'', e', q⟩ := h₂
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact ⟨t, s', e, p, q⟩

/-- A piece the taint analysis checks with `rs` public: each run by its own correctness. -/
theorem piece {P₁ P₂ Q₁ Q₂ : State → Prop} {c : Prog isa} (rs : List Reg)
    (hc : ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true)
    (regs : ∀ s t, P₁ s → P₂ t → ∀ r ∈ rs, s.gpr r = t.gpr r)
    (h₁ : ∀ s, P₁ s → WP isa c s Q₁) (h₂ : ∀ s, P₂ s → WP isa c s Q₂) :
    RelCT isa (fun s t => P₁ s ∧ P₂ t) c fun s t => Q₁ s ∧ Q₂ t := by
  obtain ⟨_, hc⟩ := hc
  exact ((RelCT.taint (A := taint) (Taint.ofRegs rs) (fun s t h => Taint.agree_ofRegs (regs s t h.1 h.2)) hc).wp
    (F₁ := Q₁) (F₂ := Q₂) fun s t h => ⟨h₁ s h.1, h₂ t h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2

/-- `r7`–`r9` of two states of the same working space. -/
theorem ws_regs' {s t : State} {B : BitVec 32} {Z w N : Nat} (h₁ : Ws s B Z w N) (h₂ : Ws t B Z w N) :
    ∀ r ∈ [Reg.r7, .r8, .r9], s.gpr r = t.gpr r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl)
  · rw [h₁.r7, h₂.r7]
  · rw [h₁.r8, h₂.r8]
  · rw [h₁.r9, h₂.r9]

/-- A row's first block: `[o]`'s address and the row's offset. -/
theorem mrA_ok {s0 v : State} {B : BitVec 32} {Z w N o x y Y i : Nat} (I : MulInv s0 v B Z w N o x y Y i)
    (ho : o < N) (hN : N ≤ 256) :
    WP isa (.block (ptr .r0 o ++ ([.ldr .r2 .r8 sJ] : List Instr))) v fun u => Ws u B Z w N ∧
      u.gpr .r0 = B + BitVec.ofNat 32 (arr w o) ∧ u.gpr .r2 = BitVec.ofNat 32 (4 * i) := by
  refine ptr_ok I.ws (r := .r0) (by decide) (j := o) (by omega_using [ho, hN]) fun u1 p1 r1 m1 h1 => ?_
  refine wp_ldrSlot h1 (d := sJ) (by decide) fun u2 U2 => WP.block_nil ⟨h1.of_upd U2 (by decide) (by decide)
    (by decide), by rw [U2.other _ (by decide), p1], ?_⟩
  rw [U2.gpr, m1, ← I.J]; exact (ofNat_toNat32 _).symm

/-- What `mulLo o x y n` needs of each run: `[y]` of `w / 2` words. -/
def MulPre (B : BitVec 32) (Z w N y : Nat) (s : State) : Prop :=
  Ws s B Z w N ∧ slot s.mem B 16 = w ∧ num s.mem B w y < 2 ^ (32 * (w / 2)) ∧ num s.mem B w 0 = 0

/-- The taint analysis' facts for `mulLo o x y`. -/
structure MulTaint (o x y : Nat) (n : Option Nat := none) : Prop where
  copy : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9]) (copy o 0) hc).isSome = true
  init : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9])
    (.block [.mov .r0 (.imm 0), .str .r0 .r8 sJ]) hc).isSome = true
  rowA : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9])
    (.block (ptr .r0 o ++ [.ldr .r2 .r8 sJ])) hc).isSome = true
  rowB : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r0, .r2, .r7, .r8, .r9])
    (.seq (.block ([.dp .add .r0 .r0 (.reg .r2)] ++ ptr .r12 y ++
      [.mov .lr (.shifted .r9 .lsr 1), .dp .add .lr .lr (.imm 1)] ++ ptr .r1 x ++
      [.dp .add .r1 .r1 (.reg .r2), .ldr .r1 .r1 0, .mov .r11 (.imm 0)]))
    (.seq VG.Impl.Bignum.Arm.row (.block (ctx ++ [.ldr .r0 .r8 sJ, .dp .add .r0 .r0 (.imm 4), .str .r0 .r8 sJ] ++
      rowsEnd n)))) hc).isSome = true

/-- `mulLo o x y n` is constant time. -/
theorem mulLo_ct {B : BitVec 32} {Z w N o x y : Nat} {n : Option Nat} (T : MulTaint o x y n) (ho : o < N)
    (hx : x < N) (hy : y < N) (hN : N ≤ 256) (hox : o ≠ x) (hoy : o ≠ y) (ho0 : o ≠ 0) (hw : w % 2 = 0)
    (hw2 : 2 ≤ w) (hn : RowsOk n w := by trivial) :
    RelCT isa (fun s t => MulPre B Z w N y s ∧ MulPre B Z w N y t) (mulLo o x y n) fun _ _ => True := by
  obtain ⟨hR1, hR⟩ := hn.facts hw2
  refine (RelCT.exists_ (P := fun (p : State × State) s t => (s = p.1 ∧ MulPre B Z w N y p.1) ∧
    (t = p.2 ∧ MulPre B Z w N y p.2)) fun p => ?_).mono (fun s t h => ⟨(s, t), ⟨rfl, h.1⟩, rfl, h.2⟩)
    fun _ _ h => h
  obtain ⟨σ₁, σ₂⟩ := p
  rw [mulLo]
  simp only [VG.Impl.Rsa.Arm.Keys.seqs]
  let Q (σ : State) (v : State) := MulInv σ v B Z w N o x y (num σ.mem B w y) 0
  refine RelCT.seq (piece (Q₁ := fun v1 => Ws v1 B Z w N ∧ WP isa (.block [.mov .r0 (.imm 0), .str .r0 .r8 sJ]) v1
      (Q σ₁)) (Q₂ := fun v1 => Ws v1 B Z w N ∧ WP isa (.block [.mov .r0 (.imm 0), .str .r0 .r8 sJ]) v1 (Q σ₂))
    [.r7, .r8, .r9] T.copy (fun s t h₁ h₂ => by rw [h₁.1, h₂.1]; exact ws_regs' h₁.2.1 h₂.2.1)
    (fun s h => by
      obtain ⟨rfl, W, c16, yl, z0⟩ := h; exact mulInit_ok x W ho hy hN hoy ho0 c16 hw2 z0 yl)
    (fun s h => by
      obtain ⟨rfl, W, c16, yl, z0⟩ := h; exact mulInit_ok x W ho hy hN hoy ho0 c16 hw2 z0 yl)) ?_
  refine RelCT.seq (piece (Q₁ := Q σ₁) (Q₂ := Q σ₂) [.r7, .r8, .r9] T.init
    (fun s t h₁ h₂ => ws_regs' h₁.1 h₂.1) (fun s h => h.2) (fun s h => h.2)) ?_
  -- The rows.
  let I (k : Nat) (s t : State) : Prop := ∃ i, k = rowsN n w - i ∧ i < rowsN n w ∧
    MulInv σ₁ s B Z w N o x y (num σ₁.mem B w y) i ∧ MulInv σ₂ t B Z w N o x y (num σ₂.mem B w y) i
  refine (RelCT.loop (Q := fun _ _ => True) I (fun k => ?_) (rowsN n w)).mono
    (fun s t h => ⟨0, by omega_using [], by omega_using [hR1], h.1, h.2⟩) fun _ _ h => h
  refine (RelCT.exists_ (P := fun i s t => k = rowsN n w - i ∧ i < rowsN n w ∧
    MulInv σ₁ s B Z w N o x y (num σ₁.mem B w y) i ∧ MulInv σ₂ t B Z w N o x y (num σ₂.mem B w y) i)
    fun i => ?_).mono (fun s t h => h) fun _ _ h => h
  by_cases hni : k = rowsN n w - i ∧ i < rowsN n w
  swap
  · exact RelCT.of_false fun s t h => hni ⟨h.1, h.2.1⟩
  obtain ⟨hk, hi⟩ := hni
  let Post (σ : State) (v : State) := MulInv σ v B Z w N o x y (num σ.mem B w y) (i + 1) ∧
    v.z = decide (i + 1 = rowsN n w)
  let RowB := (.seq (.block ([.dp .add .r0 .r0 (.reg .r2)] ++ ptr .r12 y ++
      [.mov .lr (.shifted .r9 .lsr 1), .dp .add .lr .lr (.imm 1)] ++ ptr .r1 x ++
      [.dp .add .r1 .r1 (.reg .r2), .ldr .r1 .r1 0, .mov .r11 (.imm 0)]))
    (.seq VG.Impl.Bignum.Arm.row (.block (ctx ++ [.ldr .r0 .r8 sJ, .dp .add .r0 .r0 (.imm 4), .str .r0 .r8 sJ] ++
      rowsEnd n))) : Prog isa)
  let QA (σ : State) (u : State) := (Ws u B Z w N ∧ u.gpr .r0 = B + BitVec.ofNat 32 (arr w o) ∧
    u.gpr .r2 = BitVec.ofNat 32 (4 * i)) ∧ WP isa RowB u (Post σ)
  have fA : ∀ σ s, (k = rowsN n w - i ∧ i < rowsN n w ∧ MulInv σ s B Z w N o x y (num σ.mem B w y) i) →
      WP isa (.block (ptr .r0 o ++ [.ldr .r2 .r8 sJ])) s (QA σ) := fun σ s h => by
    have m := mulRow_ok h.2.2 ho hx hy hN hox hoy n hn hw h.2.1
    rw [mulRow, WP.seq_iff] at m
    exact wp_and (mrA_ok h.2.2 ho hN) m
  have c := RelCT.seq (piece (P₁ := fun s => k = rowsN n w - i ∧ i < rowsN n w ∧
      MulInv σ₁ s B Z w N o x y (num σ₁.mem B w y) i)
    (P₂ := fun s => k = rowsN n w - i ∧ i < rowsN n w ∧ MulInv σ₂ s B Z w N o x y (num σ₂.mem B w y) i)
    [.r7, .r8, .r9] T.rowA (fun s t h₁ h₂ => ws_regs' h₁.2.2.ws h₂.2.2.ws) (fA σ₁) (fA σ₂))
    (piece (Q₁ := Post σ₁) (Q₂ := Post σ₂) [.r0, .r2, .r7, .r8, .r9] T.rowB (fun s t h₁ h₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl | rfl | rfl)
      · rw [h₁.1.2.1, h₂.1.2.1]
      · rw [h₁.1.2.2, h₂.1.2.2]
      · rw [h₁.1.1.r7, h₂.1.1.r7]
      · rw [h₁.1.1.r8, h₂.1.1.r8]
      · rw [h₁.1.1.r9, h₂.1.1.r9]) (fun s h => h.2) (fun s h => h.2))
  rw [mulRow]
  refine c.mono (fun s t h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.1, h.2.1, h.2.2.2⟩) fun s t ⟨⟨I₁, z₁⟩, ⟨I₂, z₂⟩⟩ => ?_
  refine ⟨?_, fun _ => trivial, fun e => ?_⟩
  · change some (!s.z) = some (!t.z); rw [z₁, z₂]
  · change some (!s.z) = some true at e
    rw [z₁] at e
    have hne : ¬i + 1 = rowsN n w := fun h' => by simp [h'] at e
    exact ⟨rowsN n w - (i + 1), by omega_using [hk, hi], i + 1, rfl, by omega_using [hi, hne], I₁, I₂⟩

end VG.Proof.Rsa.Arm.KeyDiv

namespace VG.Proof.Rsa.Arm.KeyDiv

open VG VG.Arm VG.Impl.Rsa.Arm.KeyDiv VG.Proof.Rsa.Arm.Keys VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest Upd wp_dp op2_reg dpVal)
open VG.Impl.Rsa.Arm.Keys (ptr sC)

/-- `estA r`: the address of the window's top words up to its offset, and the offset. -/
theorem estA_facts {v : State} {B : BitVec 32} {Z w N r j : Nat} (h : Ws v B Z w N) (hr : r < N) (hN : N ≤ 256)
    (hJ : slot v.mem B sJ = 4 * j) (hdw : 3 ≤ w / 2) :
    WP isa (.block (estA r)) v fun u => Ws u B Z w N ∧ u.gpr .r0 = BitVec.ofNat 32 (4 * j) ∧
      u.gpr .r10 = B + BitVec.ofNat 32 (arr w r + 4 * (w / 2 - 3)) := by
  have := h.wle
  have fr := h.arr_fit hr
  simp only [S] at fr
  rw [estA]
  refine topPtr_ok h (r := .r10) (t := .r0) (by decide) (by decide) (by decide) (j := r) (i := 3) (by omega_using [hr, hN])
    (by omega_using [hdw]) (by decide) (by omega_using [fr]) fun u1 p1 r1 m1 h1 => ?_
  refine wp_ldrSlot h1 (d := sJ) (by decide) fun u2 U2 => WP.block_nil ⟨h1.of_upd U2 (by decide) (by decide)
    (by decide), ?_, by rw [U2.other _ (by decide), p1]⟩
  rw [U2.gpr, m1, ← hJ]; exact (ofNat_toNat32 _).symm

/-- `ptr .r0 a ++ ptr .r10 b ++ [ldr .r1 sJ]`: two addresses and the offset. -/
theorem ptr2J_facts {v : State} {B : BitVec 32} {Z w N a b j : Nat} (h : Ws v B Z w N) (ha : a < N) (hb : b < N)
    (hN : N ≤ 256) (hJ : slot v.mem B sJ = 4 * j) :
    WP isa (.block (ptr .r0 a ++ ptr .r10 b ++ ([.ldr .r1 .r8 sJ] : List Instr))) v fun u => Ws u B Z w N ∧
      u.gpr .r0 = B + BitVec.ofNat 32 (arr w a) ∧ u.gpr .r10 = B + BitVec.ofNat 32 (arr w b) ∧
      u.gpr .r1 = BitVec.ofNat 32 (4 * j) := by
  rw [List.append_assoc]
  refine ptr_ok h (r := .r0) (by decide) (j := a) (by omega_using [ha, hN]) fun u1 p1 r1 m1 h1 => ?_
  refine ptr_ok h1 (r := .r10) (by decide) (j := b) (by omega_using [hb, hN]) fun u2 p2 r2 m2 h2 => ?_
  refine wp_ldrSlot h2 (d := sJ) (by decide) fun u3 U3 => WP.block_nil ⟨h2.of_upd U3 (by decide) (by decide)
    (by decide), by rw [U3.other _ (by decide), r2.gpr _ (by decide), p1], by rw [U3.other _ (by decide), p2], ?_⟩
  rw [U3.gpr, m2, m1, ← hJ]; exact (ofNat_toNat32 _).symm

/-- `ptr .r0 a ++ [ldr .r1 sJ]`: an address and the offset. -/
theorem ptrJ_facts {v : State} {B : BitVec 32} {Z w N a j : Nat} (h : Ws v B Z w N) (ha : a < N)
    (hN : N ≤ 256) (hJ : slot v.mem B sJ = 4 * j) :
    WP isa (.block (ptr .r0 a ++ ([.ldr .r1 .r8 sJ] : List Instr))) v fun u => Ws u B Z w N ∧
      u.gpr .r0 = B + BitVec.ofNat 32 (arr w a) ∧ u.gpr .r1 = BitVec.ofNat 32 (4 * j) := by
  refine ptr_ok h (r := .r0) (by decide) (j := a) (by omega_using [ha, hN]) fun u1 p1 r1 m1 h1 => ?_
  refine wp_ldrSlot h1 (d := sJ) (by decide) fun u2 U2 => WP.block_nil ⟨h1.of_upd U2 (by decide) (by decide)
    (by decide), by rw [U2.other _ (by decide), p1], ?_⟩
  rw [U2.gpr, m1, ← hJ]; exact (ofNat_toNat32 _).symm

/-- A code's own facts and those of what follows it, from the same run. -/
theorem wp_seq_and {c rest : Prog isa} {s : State} {P F : State → Prop} (h₁ : WP isa c s P)
    (h₂ : WP isa (.seq c rest) s F) : WP isa c s fun v => P v ∧ WP isa rest v F :=
  wp_and h₁ (WP.seq_iff.mp h₂)

/-- The step's last block. -/
abbrev tailB : List Instr := [.ldr .r0 .r8 sJ, .subs .r0 .r0 (.imm 4), .str .r0 .r8 sJ]

/-- The window's address and offset, the first block of `mulSubW` and of `addBackW`. -/
abbrev winA (r : Nat) : List Instr := ptr .r0 r ++ [.ldr .r1 .r8 sJ]

/-- `mulSubW` after its first block. -/
abbrev msRest (nm : Nat) : Prog isa :=
  .seq (.block ([.dp .add .r0 .r0 (.reg .r1)] ++ ptr .r12 nm ++
    [.mov .lr (.shifted .r9 .lsr 1), .ldr .r1 .r8 sQ, .mov .r11 (.imm 0)]))
  (.seq VG.Impl.Bignum.Arm.row (.block ([.ldr .r2 .r0 0, .dp .add .r2 .r2 (.reg .r11), .dp .sub .r2 .r2 (.reg .r1),
    .str .r2 .r0 0, .mov .r2 (.shifted .r2 .lsr 31), .str .r2 .r8 sC] ++ ctx)))

/-- `addBackW` after its first block. -/
abbrev abRest (m : Nat) (qo : Option Nat) : Prog isa :=
  .seq (.block (digitOf qo ++ [.dp .add .r0 .r0 (.reg .r1)] ++ ptr .r12 m ++
    [.mov .lr (.shifted .r9 .lsr 1), .ldr .r1 .r8 sC, .mov .r2 (.imm 0), .dp .sub .r1 .r2 (.reg .r1),
      .mov .r11 (.imm 0)]))
  (.seq VG.Impl.Bignum.Arm.maskRow (.block [.ldr .r2 .r0 0, .dp .add .r2 .r2 (.reg .r11), .str .r2 .r0 0]))

theorem mulSubW_eq (r nm : Nat) : mulSubW r nm = .seq (.block (winA r)) (msRest nm) := rfl
theorem addBackW_eq (r m : Nat) (qo : Option Nat) : addBackW r m qo = .seq (.block (winA r)) (abRest m qo) := rfl

/-- The taint analysis' facts for `divW a r m t nm u`. -/
structure DivTaint (a r m t nm u : Nat) (top : Option Nat := none) (qo : Option Nat := none) : Prop where
  prep : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9]) (prep a r m nm top) hc).isSome = true
  estA : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9]) (.block (estA r)) hc).isSome = true
  estB : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r0, .r7, .r8, .r9, .r10]) (.block estB) hc).isSome = true
  winA : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9]) (.block (winA r)) hc).isSome = true
  msB : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r0, .r1, .r7, .r8, .r9]) (msRest nm) hc).isSome = true
  abB : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r0, .r1, .r7, .r8, .r9]) (abRest m qo) hc).isSome = true
  tail : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9]) (.block tailB) hc).isSome = true
  cond : ∃ hc, (VG.Taint.check taint (Taint.ofRegs [.r7, .r8, .r9]) (.block stepChk) hc).isSome = true

/-- What a run carries between the step's pieces: `Ws`, `w`, the offset, and what follows. -/
def Bnd (B : BitVec 32) (Z w N j : Nat) (rest : Prog isa) (F : State → Prop) (u : State) : Prop :=
  Ws u B Z w N ∧ slot u.mem B 16 = w ∧ slot u.mem B sJ = 4 * j ∧ WP isa rest u F

theorem bnd_regs {B : BitVec 32} {Z w N j : Nat} {r₁ r₂ : Prog isa} {F₁ F₂ : State → Prop} :
    ∀ s t, Bnd B Z w N j r₁ F₁ s → Bnd B Z w N j r₂ F₂ t → ∀ r ∈ [Reg.r7, .r8, .r9], s.gpr r = t.gpr r :=
  fun _ _ h₁ h₂ => ws_regs' h₁.1 h₂.1

/-- The registers a piece after `winA` needs public. -/
theorem win_regs {B : BitVec 32} {Z w N r j : Nat} {P₁ P₂ : State → Prop} :
    ∀ s t, ((Ws s B Z w N ∧ s.gpr .r0 = B + BitVec.ofNat 32 (arr w r) ∧ s.gpr .r1 = BitVec.ofNat 32 (4 * j)) ∧ P₁ s) →
      ((Ws t B Z w N ∧ t.gpr .r0 = B + BitVec.ofNat 32 (arr w r) ∧ t.gpr .r1 = BitVec.ofNat 32 (4 * j)) ∧ P₂ t) →
      ∀ x ∈ [Reg.r0, .r1, .r7, .r8, .r9], s.gpr x = t.gpr x := fun s t h₁ h₂ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · rw [h₁.1.2.1, h₂.1.2.1]
  · rw [h₁.1.2.2, h₂.1.2.2]
  · rw [h₁.1.1.r7, h₂.1.1.r7]
  · rw [h₁.1.1.r8, h₂.1.1.r8]
  · rw [h₁.1.1.r9, h₂.1.1.r9]

/-- A step is constant time, from runs that each carry its correctness `F` and the frame of
its estimate. -/
theorem step_ct {B : BitVec 32} {Z w N a r m t nm u j : Nat} {top qo : Option Nat} (T : DivTaint a r m t nm u top qo)
    (hq : QArr N r m t nm u qo) (hr : r < N) (hm : m < N) (hnm : nm < N) (hN : N ≤ 256) (hrm : r ≠ m)
    (hrn : r ≠ nm) (hdw : 3 ≤ w / 2) (hj : j + w / 2 ≤ w) {F₁ F₂ : State → Prop} :
    RelCT isa (fun s t' => (Bnd B Z w N j (step r m t nm u qo) F₁ s ∧ WP isa (.block (estimate r)) s
        (fun v => Ws v B Z w N ∧ slot v.mem B 16 = w ∧ slot v.mem B sJ = 4 * j)) ∧
      (Bnd B Z w N j (step r m t nm u qo) F₂ t' ∧ WP isa (.block (estimate r)) t'
        (fun v => Ws v B Z w N ∧ slot v.mem B 16 = w ∧ slot v.mem B sJ = 4 * j)))
      (step r m t nm u qo) fun s t' => F₁ s ∧ F₂ t' := by
  let EP (v : State) : Prop := Ws v B Z w N ∧ slot v.mem B 16 = w ∧ slot v.mem B sJ = 4 * j
  let R3 : Prog isa := .seq (mulSubW r nm) (.seq (addBackW r m qo) (.block tailB))
  rw [step]
  simp only [VG.Impl.Rsa.Arm.Keys.seqs]
  -- `estA`.
  have fA : ∀ (F : State → Prop) (s : State), (Bnd B Z w N j (.seq (.block (estA r)) (.seq (.block estB) R3)) F s ∧
      WP isa (.block (estimate r)) s EP) →
      WP isa (.block (estA r)) s fun x => (Ws x B Z w N ∧ x.gpr .r0 = BitVec.ofNat 32 (4 * j) ∧
        x.gpr .r10 = B + BitVec.ofNat 32 (arr w r + 4 * (w / 2 - 3))) ∧
        WP isa (.block estB) x EP ∧ WP isa (.seq (.block estB) R3) x F := by
    intro F s ⟨⟨W, c16, J, wpS⟩, wpE⟩
    rw [show estimate r = estA r ++ estB by simp [estA, estB, estimate], WP.block_append_iff] at wpE
    exact wp_and (estA_facts W hr hN J hdw) (wp_and wpE (WP.seq_iff.mp wpS))
  have nxt : ∀ {c rest : Prog isa} {F : State → Prop} {x : State} (P : State → Prop),
      WP isa c x P → (∀ v, P v → EP v) → WP isa (.seq c rest) x F →
      WP isa c x (Bnd B Z w N j rest F) := fun P h hp hw =>
    WP.mono (wp_seq_and h hw) fun v ⟨p, q⟩ => ⟨(hp v p).1, (hp v p).2.1, (hp v p).2.2, q⟩
  refine RelCT.seq (piece [.r7, .r8, .r9] T.estA (fun s t h₁ h₂ => ws_regs' h₁.1.1 h₂.1.1) (fA F₁) (fA F₂)) ?_
  -- `estB`.
  have fB : ∀ (F : State → Prop) (x : State), ((Ws x B Z w N ∧ x.gpr .r0 = BitVec.ofNat 32 (4 * j) ∧
        x.gpr .r10 = B + BitVec.ofNat 32 (arr w r + 4 * (w / 2 - 3))) ∧
        WP isa (.block estB) x EP ∧ WP isa (.seq (.block estB) R3) x F) →
      WP isa (.block estB) x (Bnd B Z w N j R3 F) :=
    fun F x h => nxt EP h.2.1 (fun _ h => h) h.2.2
  refine RelCT.seq (piece [.r0, .r7, .r8, .r9, .r10] T.estB (fun s t h₁ h₂ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · rw [h₁.1.2.1, h₂.1.2.1]
    · rw [h₁.1.1.r7, h₂.1.1.r7]
    · rw [h₁.1.1.r8, h₂.1.1.r8]
    · rw [h₁.1.1.r9, h₂.1.1.r9]
    · rw [h₁.1.2.2, h₂.1.2.2]) (fB F₁) (fB F₂)) ?_
  -- `mulSubW`.
  have r160 : 160 ≤ arr w r := Nat.le_add_right _ _
  let R4 : Prog isa := .seq (addBackW r m qo) (.block tailB)
  let SP (v : State) : Prop := EP v ∧ slot v.mem B sC ≤ 1
  have fM : ∀ (F : State → Prop) (x : State), Bnd B Z w N j R3 F x →
      WP isa (.block (winA r)) x fun y =>
        (Ws y B Z w N ∧ y.gpr .r0 = B + BitVec.ofNat 32 (arr w r) ∧ y.gpr .r1 = BitVec.ofNat 32 (4 * j)) ∧
          WP isa (msRest nm) y fun v => SP v ∧ WP isa R4 v F := by
    intro F x ⟨W, c16, cJ, h⟩
    have := W.wle
    have fr := W.fit64 hr
    simp only [S] at fr
    have a := wp_seq_and (rest := R4) (mulSubW_ok W hr hnm hrn hN c16 (by omega_using [hdw]) cJ hj) h
    rw [mulSubW_eq, WP.seq_iff] at a
    have sl : ∀ {v : State} {e : Nat}, e + 4 ≤ 160 → (e + 4 ≤ sC ∨ sC + 4 ≤ e) →
        Outs (State.addr B) [(arr w r + 4 * j, 4 * (w / 2 + 1)), (sC, 4)] x.mem v.mem →
        slot v.mem B e = slot x.mem B e := fun {v e} he hC O => Outs.slot O (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact Or.inl (by dsimp only; omega_using [r160, he])
          · exact hC) (by omega_using [he])
    refine wp_and (ptrJ_facts W hr hN cJ) (WP.mono a fun y hy => WP.mono hy
      fun v ⟨⟨W', O, _, C, _⟩, q⟩ => ⟨⟨⟨W', ?_, ?_⟩, ?_⟩, q⟩)
    · rw [sl (by decide) (by decide) O]; exact c16
    · rw [sl (by decide) (by decide) O]; exact cJ
    · rw [C]; have := msTop_lt (w / 2) (val32 x.mem (State.addr B) (arr w r + 4 * j) (w / 2 + 1))
        (val32 x.mem (State.addr B) (arr w nm) (w / 2)) (slot x.mem B sQ)
      omega_using [this]
  refine RelCT.seq (RelCT.seq (piece [.r7, .r8, .r9] T.winA bnd_regs (fM F₁) (fM F₂))
    (piece (Q₁ := fun v => SP v ∧ WP isa R4 v F₁) (Q₂ := fun v => SP v ∧ WP isa R4 v F₂)
      [.r0, .r1, .r7, .r8, .r9] T.msB win_regs (fun s h => h.2) (fun s h => h.2))) ?_
  -- `addBackW`.
  have fS : ∀ (F : State → Prop) (x : State), (SP x ∧ WP isa R4 x F) →
      WP isa (.block (winA r)) x fun y =>
        (Ws y B Z w N ∧ y.gpr .r0 = B + BitVec.ofNat 32 (arr w r) ∧ y.gpr .r1 = BitVec.ofNat 32 (4 * j)) ∧
          WP isa (abRest m qo) y (Bnd B Z w N j (.block tailB) F) := by
    intro F x ⟨⟨⟨W, c16, cJ⟩, hc⟩, h⟩
    have := W.wle
    have fr := W.fit64 hr
    simp only [S] at fr
    have a := wp_seq_and (rest := .block tailB) (addBackW_ok W hr hm hrm hN (by omega_using [hdw]) cJ hj hc hq) h
    rw [addBackW_eq, WP.seq_iff] at a
    have sl : ∀ {v : State} {e : Nat}, e + 4 ≤ 160 →
        Outs (State.addr B) ((arr w r + 4 * j, 4 * (w / 2 + 1)) :: qRanges w j qo) x.mem v.mem →
        slot v.mem B e = slot x.mem B e := fun {v e} he O => Outs.slot O (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inl (by dsimp only; omega_using [r160, he])
          · have := qRanges_hdr y hy; simp only [VG.Impl.Rsa.Arm.Keys.hdr] at this; exact Or.inl (by omega_using [he, this]))
        (by omega_using [he])
    refine wp_and (ptrJ_facts W hr hN cJ) (WP.mono a fun y hy => WP.mono hy
      fun v ⟨⟨W', O, _, _, _⟩, q⟩ => ⟨W', ?_, ?_, q⟩)
    · rw [sl (by decide) O]; exact c16
    · rw [sl (by decide) O]; exact cJ
  refine RelCT.seq (RelCT.seq (piece [.r7, .r8, .r9] T.winA (fun s t h₁ h₂ => ws_regs' h₁.1.1.1 h₂.1.1.1)
      (fS F₁) (fS F₂))
    (piece (Q₁ := Bnd B Z w N j (.block tailB) F₁) (Q₂ := Bnd B Z w N j (.block tailB) F₂)
      [.r0, .r1, .r7, .r8, .r9] T.abB win_regs (fun s h => h.2) (fun s h => h.2))) ?_
  -- The last block.
  exact piece [.r7, .r8, .r9] T.tail bnd_regs (fun s h => h.2.2.2) (fun s h => h.2.2.2)

/-- The steps (`tail`), from the invariant in each run, are constant time. -/
theorem tail_ct {B : BitVec 32} {Z w N a r m t nm u : Nat} {top qo : Option Nat}
    (T : DivTaint a r m t nm u top qo) (hq : QArr N r m t nm u qo) (hr : r < N) (hm : m < N) (ht : t < N)
    (hnm : nm < N) (hu : u < N) (hN : N ≤ 256) (hrt : r ≠ t) (hru : r ≠ u) (htu : t ≠ u) (hmr : m ≠ r)
    (hmt : m ≠ t) (hmu : m ≠ u) (hnr : nm ≠ r) (htn : t ≠ nm) (hnu : nm ≠ u) (hr0 : r ≠ 0) (ht0 : t ≠ 0)
    (hu0 : u ≠ 0) (hdw : 3 ≤ w / 2) (σ₁ σ₂ : State) {j : Nat} :
    RelCT isa (fun s t' =>
      (∃ x0 z, DivSt x0 s B Z w N r m t nm u z (num σ₁.mem B w m) (num σ₁.mem B w a) j qo) ∧
      (∃ x0 z, DivSt x0 t' B Z w N r m t nm u z (num σ₂.mem B w m) (num σ₂.mem B w a) j qo))
      (VG.Impl.Rsa.Arm.KeyDiv.tail r m t nm u qo) fun _ _ => True := by
  let Inv (σ : State) (n : Nat) (y : State) : Prop :=
    ∃ x0 z, DivSt x0 y B Z w N r m t nm u z (num σ.mem B w m) (num σ.mem B w a) n qo
  rw [VG.Impl.Rsa.Arm.KeyDiv.tail]
  -- The step from the invariant, with any of its correctness `G`.
  have stepI : ∀ {n : Nat} {x0₁ x0₂ : State} {z₁ z₂ : Nat} {G₁ G₂ : State → Prop},
      n + w / 2 ≤ w →
      RelCT isa (fun s t' => (DivSt x0₁ s B Z w N r m t nm u z₁ (num σ₁.mem B w m) (num σ₁.mem B w a) n qo ∧
          WP isa (step r m t nm u qo) s G₁) ∧
        (DivSt x0₂ t' B Z w N r m t nm u z₂ (num σ₂.mem B w m) (num σ₂.mem B w a) n qo ∧
          WP isa (step r m t nm u qo) t' G₂)) (step r m t nm u qo) fun s t' => G₁ s ∧ G₂ t' := by
    intro n x0₁ x0₂ z₁ z₂ G₁ G₂ hj
    exact (step_ct (a := a) (j := n) T hq hr hm hnm hN hmr.symm hnr.symm hdw hj).mono
      (fun s t' h => ⟨⟨⟨h.1.1.ws, h.1.1.pre.c16, h.1.1.J, h.1.2⟩, h.1.1.est hr hN hdw⟩,
        ⟨h.2.1.ws, h.2.1.pre.c16, h.2.1.J, h.2.2⟩, h.2.1.est hr hN hdw⟩) fun _ _ h => h
  -- The loop, at offset `n - 1` with `n` steps left.
  let I (n : Nat) (s t' : State) : Prop := 1 ≤ n ∧ Inv σ₁ (n - 1) s ∧ Inv σ₂ (n - 1) t'
  have body : ∀ n, RelCT isa (I n) (.seq (step r m t nm u qo) (.block stepChk))
      fun s t' => isa.eval .ne s = isa.eval .ne t' ∧ (isa.eval .ne s = some false → True) ∧
        (isa.eval .ne s = some true → ∃ k < n, I k s t') := by
    intro n
    refine (RelCT.exists_ (P := fun (q : (State × Nat) × (State × Nat)) s t' => 1 ≤ n ∧
      DivSt q.1.1 s B Z w N r m t nm u q.1.2 (num σ₁.mem B w m) (num σ₁.mem B w a) (n - 1) qo ∧
      DivSt q.2.1 t' B Z w N r m t nm u q.2.2 (num σ₂.mem B w m) (num σ₂.mem B w a) (n - 1) qo) fun q => ?_).mono
      (fun s t' ⟨hn, ⟨x0, z, h₁⟩, ⟨x0', z', h₂⟩⟩ => ⟨((x0, z), (x0', z')), hn, h₁, h₂⟩) fun _ _ h => h
    obtain ⟨⟨x0₁, z₁⟩, ⟨x0₂, z₂⟩⟩ := q
    by_cases hn : 1 ≤ n ∧ n - 1 + w / 2 ≤ w
    swap
    · exact RelCT.of_false fun s t' h => hn ⟨h.1, h.2.1.hj⟩
    obtain ⟨hn, hj⟩ := hn
    let Pb (x0 : State) (z : Nat) (σ : State) (y : State) : Prop := isa.eval .ne y = some (!decide (n - 1 = 0)) ∧
      (1 ≤ n - 1 → DivSt x0 y B Z w N r m t nm u z (num σ.mem B w m) (num σ.mem B w a) (n - 1 - 1) qo)
    let G (x0 : State) (z : Nat) (σ : State) (y : State) : Prop := Ws y B Z w N ∧
      WP isa (.block stepChk) y (Pb x0 z σ)
    have fG : ∀ {x0 z σ s}, DivSt x0 s B Z w N r m t nm u z (num σ.mem B w m) (num σ.mem B w a) (n - 1) qo →
        WP isa (step r m t nm u qo) s (G x0 z σ) := fun {x0 z σ s} h => by
      have b := body_ok h hr hm ht hnm hu hN hrt hru htu hmr hmt hmu hnr htn hnu hr0 ht0 hu0 hdw hq
      rw [WP.seq_iff] at b
      exact WP.mono (wp_and (stepD_ok h hr hm ht hnm hu hN hrt hru htu hmr hmt hmu hnr htn hnu hr0 ht0 hu0 hdw hq) b)
        fun y ⟨⟨W, _⟩, c⟩ => ⟨W, WP.mono c fun _ ⟨c', _, D⟩ => ⟨c', D⟩⟩
    have c := RelCT.seq ((stepI (G₁ := G x0₁ z₁ σ₁) (G₂ := G x0₂ z₂ σ₂) hj).mono
        (P' := fun s t' => 1 ≤ n ∧
          DivSt x0₁ s B Z w N r m t nm u z₁ (num σ₁.mem B w m) (num σ₁.mem B w a) (n - 1) qo ∧
          DivSt x0₂ t' B Z w N r m t nm u z₂ (num σ₂.mem B w m) (num σ₂.mem B w a) (n - 1) qo)
        (fun s t' h => ⟨⟨h.2.1, fG h.2.1⟩, h.2.2, fG h.2.2⟩) fun _ _ h => h)
      (piece (Q₁ := Pb x0₁ z₁ σ₁) (Q₂ := Pb x0₂ z₂ σ₂) [.r7, .r8, .r9] T.cond
        (fun s t' h₁ h₂ => ws_regs' h₁.1 h₂.1) (fun s h => h.2) (fun s h => h.2))
    refine c.mono (fun s t' h => h) fun s t' ⟨⟨c₁, I₁⟩, ⟨c₂, I₂⟩⟩ =>
      ⟨by rw [c₁, c₂], fun _ => trivial, fun e => ?_⟩
    rw [c₁] at e
    have : n - 1 ≠ 0 := fun hne => by simp [hne] at e
    exact ⟨n - 1, by omega_using [hn], by omega_using [hn, this], ⟨x0₁, z₁, I₁ (by omega_using [this])⟩,
      ⟨x0₂, z₂, I₂ (by omega_using [this])⟩⟩
  exact RelCT.loop (Q := fun _ _ => True) I body (j + 1) |>.mono
    (fun s t' h => ⟨by omega_arith, by rw [Nat.add_sub_cancel]; exact h.1, by rw [Nat.add_sub_cancel]; exact h.2⟩)
    fun _ _ _ => trivial

/-- What `divW a r m t nm u top` needs of each run. -/
def DivPre (B : BitVec 32) (Z w N m : Nat) (s : State) (a : Nat := 0) (top : Option Nat := none) : Prop :=
  Ws s B Z w N ∧ slot s.mem B 16 = w ∧ num s.mem B w m < 2 ^ (32 * (w / 2)) ∧
    0 < w32 s.mem (State.addr B) (arr w m + 4 * (w / 2 - 1)) ∧ num s.mem B w 0 = 0 ∧ TopOk top w (num s.mem B w a)

/-- `divW a r m t nm u top qo` is constant time. -/
theorem divWG_ct {B : BitVec 32} {Z w N a r m t nm u : Nat} {top qo : Option Nat}
    (T : DivTaint a r m t nm u top qo) (hq : QArr N r m t nm u qo) (ha : a < N)
    (hr : r < N) (hm : m < N) (ht : t < N) (hnm : nm < N) (hu : u < N) (hN : N ≤ 256) (hra : r ≠ a)
    (hrt : r ≠ t) (hru : r ≠ u) (htu : t ≠ u) (hmr : m ≠ r) (hmt : m ≠ t) (hmu : m ≠ u) (hnr : nm ≠ r)
    (htn : t ≠ nm) (hnu : nm ≠ u) (hnm' : nm ≠ m) (hr0 : r ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0) (hn0 : nm ≠ 0)
    (hw6 : 6 ≤ w) :
    RelCT isa (fun s t' => (DivPre B Z w N m s a top ∧ QZ s.mem B w qo) ∧ (DivPre B Z w N m t' a top ∧
      QZ t'.mem B w qo)) (divW a r m t nm u top qo) fun _ _ => True := by
  have hdw : 3 ≤ w / 2 := by omega_using [hw6]
  refine (RelCT.exists_ (P := fun (p : State × State) s t' => (s = p.1 ∧ DivPre B Z w N m p.1 a top ∧
    QZ p.1.mem B w qo) ∧ (t' = p.2 ∧ DivPre B Z w N m p.2 a top ∧ QZ p.2.mem B w qo)) fun p => ?_).mono
    (fun s t' h => ⟨(s, t'), ⟨rfl, h.1⟩, rfl, h.2⟩) fun _ _ h => h
  obtain ⟨σ₁, σ₂⟩ := p
  let Inv (σ : State) (n : Nat) (y : State) : Prop :=
    ∃ x0 z, DivSt x0 y B Z w N r m t nm u z (num σ.mem B w m) (num σ.mem B w a) n qo
  rw [divW]
  simp only [VG.Impl.Rsa.Arm.Keys.seqs]
  -- The preparation.
  have fP : ∀ σ s, (s = σ ∧ DivPre B Z w N m σ a top ∧ QZ σ.mem B w qo) →
      WP isa (prep a r m nm top) s (Inv σ (jStart top w)) := by
    rintro σ s ⟨rfl, ⟨W, c16, hMl, hT0, z0, htop⟩, hq0⟩
    exact WP.mono (prepQ_ok t u W ha hr hm hnm hN hra hmr hnm' hnr hr0 hn0 hw6 c16 rfl hMl hT0 z0 htop hq hq0)
      fun x0 ⟨⟨z, I0⟩, _, _⟩ => ⟨x0, z, I0⟩
  refine RelCT.seq (piece [.r7, .r8, .r9] T.prep (fun s t' h₁ h₂ => by rw [h₁.1, h₂.1]; exact ws_regs' h₁.2.1.1 h₂.2.1.1)
    (fP σ₁) (fP σ₂)) ?_
  exact tail_ct T hq hr hm ht hnm hu hN hrt hru htu hmr hmt hmu hnr htn hnu hr0 ht0 hu0 hdw σ₁ σ₂

/-- `divW a r m t nm u` is constant time. -/
theorem divW_ct {B : BitVec 32} {Z w N a r m t nm u : Nat} {top : Option Nat} (T : DivTaint a r m t nm u top)
    (ha : a < N)
    (hr : r < N) (hm : m < N) (ht : t < N) (hnm : nm < N) (hu : u < N) (hN : N ≤ 256) (hra : r ≠ a)
    (hrt : r ≠ t) (hru : r ≠ u) (htu : t ≠ u) (hmr : m ≠ r) (hmt : m ≠ t) (hmu : m ≠ u) (hnr : nm ≠ r)
    (htn : t ≠ nm) (hnu : nm ≠ u) (hnm' : nm ≠ m) (hr0 : r ≠ 0) (ht0 : t ≠ 0) (hu0 : u ≠ 0) (hn0 : nm ≠ 0)
    (hw6 : 6 ≤ w) :
    RelCT isa (fun s t' => DivPre B Z w N m s a top ∧ DivPre B Z w N m t' a top) (divW a r m t nm u top)
      fun _ _ => True :=
  (divWG_ct (qo := none) T trivial ha hr hm ht hnm hu hN hra hrt hru htu hmr hmt hmu hnr htn hnu hnm' hr0 ht0 hu0
    hn0 hw6).mono (fun _ _ h => ⟨⟨h.1, trivial⟩, h.2, trivial⟩) fun _ _ h => h

end VG.Proof.Rsa.Arm.KeyDiv
