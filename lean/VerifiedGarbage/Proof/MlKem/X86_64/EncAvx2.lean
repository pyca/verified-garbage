module

public import VerifiedGarbage.Impl.MlKem.X86_64.EncAvx2
public import VerifiedGarbage.Proof.MlKem.X86_64.Avx2Bits
public import VerifiedGarbage.Proof.MlKem.X86_64.DecAvx2
public import VerifiedGarbage.Proof.MlKem.X86_64.Enc512
import VerifiedGarbage.Proof.MlKem.PolyW
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM on x86-64: K-PKE encryption with AVX2

In the steps of `Enc512.lean`. Where the bits of the ciphertext go is checked
by evaluation (`Avx2Bits.lean`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Y

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Y
open VG.Impl.MlKem.X86_64.Z (ax r10Loop)
open VG.Spec.MlKem (Zq Poly)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR)
open VG.Proof.MlKem.X86_64.NttR (wd)
open VG.Spec.Sha3 (bytesAt)
open DecMul (cov_one)
open VG.Impl.MlKem.X86_64.Z (R)
open Z (One Near add_ok add2_ok mov_ok sub_ok r10Loop_ok rcxLoop_ok wordAt_off PS DS compW compW_int muls_ofNat)

/-! ## `Compress_d` -/

/-- The constants of `cStep`. -/
def cCs (d : Nat) : List (XReg × Nat) :=
  [(.xmm12, cRow d), (.xmm10, cRow d + 1), (.xmm11, cRow d + 2), (.xmm7, cRow d + 3), (.xmm6, cRow d + 4), (.xmm5, cRow d + 5),
    (.xmm4, cRow d + 6), (.xmm9, 201), (.xmm8, 197)]

theorem comp_rows : ∀ d ∈ [10, 11, 4, 5], ∀ e < 16, rowW (cRow d) e = BitVec.ofNat 16 (1664 * 1665 ^ d % 3329) ∧
    rowW (cRow d + 1) e = BitVec.ofNat 16 (2 ^ d * R % 3329) ∧ rowW (cRow d + 2) e = BitVec.ofNat 16 (2 ^ d * R % 3329) * 62209#16 ∧
    rowW (cRow d + 3) e = BitVec.ofNat 16 (2 ^ d - 1) ∧ rowW (cRow d + 4) e = BitVec.ofNat 16 (if e % 2 = 0 then 1 else 2 ^ d) ∧
    rowW 201 e = 1664#16 ∧ rowW 197 e = 62209#16 := by decide +kernel

theorem DS.mem {d : Nat} (hd : DS d) : d ∈ [10, 11, 4, 5] := by rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- The words `a` and `b` add up to `z`. -/
def SumW (a b : BitVec 16) (z : Zq) : Prop := (a.toInt + b.toInt) % 3329 = z.val ∧ -3329 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ 9000

/-- The registers of `cStep`. -/
abbrev cTmp : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3]

theorem cTmp_ne {r : XReg} (h : r ∈ cTmp) : ∀ r' ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm15], r' ≠ r := by
  revert r; decide

/-- The compressed coefficients. -/
abbrev cX (d : Nat) (v : Nat → Zq) (n : Nat) : BitVec 16 := BitVec.ofNat 16 (Spec.MlKem.compress d (v n))

theorem comp_lt (d : Nat) (z : Zq) : Spec.MlKem.compress d z < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)

theorem DS.le {d : Nat} (hd : DS d) : 2 ^ d ≤ 2048 := by rcases hd with rfl | rfl | rfl | rfl <;> decide

theorem cX_toNat {d : Nat} (hd : DS d) (v : Nat → Zq) (n : Nat) : (cX d v n).toNat = Spec.MlKem.compress d (v n) := by
  have := comp_lt d (v n)
  have := DS.le hd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [‹Spec.MlKem.compress d (v n) < 2 ^ d›, this])]

theorem cLd_dd {d n : Nat} (hd : DS d) {x t : XReg} (hx : x ∈ cTmp) (ht : t ∈ cTmp) (hxt : x ≠ t) {s : State} (hc : Consts (cCs d) s)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) {v : Nat → Zq}
    (h1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (2 * n)) 32) (h2 : InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (2 * n)) 32)
    (hv : ∀ e < 16, SumW (wordAt s.mem (s.gpr .rdi) (n + e)) (wordAt s.mem (s.gpr .rdx) (n + e)) (v (n + e))) :
    WP isa (.block (cLd x t (2 * n))) s fun s' => Same [x, t] s s' ∧
      ∀ j < 8, dd s' x j = BitVec.ofNat 32 (2 ^ d * (cX d v (n + (2 * j + 1))).toNat + (cX d v (n + 2 * j)).toNat) := by
  have xn := cTmp_ne hx
  have tn := cTmp_ne ht
  rw [show cLd x t (2 * n) = ([yld x (at_ .rdi (2 * n))] : List Instr) ++ (([.vbinLoad .vpaddw .l256 x x (at_ .rdx (2 * n)), Y.yb .vpaddw x x .xmm12] : List Instr) ++
    (Y.mt x t .xmm10 .xmm11 ++ (cadd x t ++
      ([Y.yb .vpsubw x .xmm9 x, Y.yb .vpmullw x x .xmm8, Y.yb .vpand x x .xmm7, Y.yb .vpmaddwd x x .xmm6] : List Instr)))) by
    simp only [cLd, List.append_assoc]; rfl]
  refine WP.block_append_iff.mpr (WP.mono (yld_ok (by rw [ea_at]; exact h1)) fun s1 u1 => ?_)
  refine wp_addm (by rw [ea_at, u1.gpr, u1.rd, u1.wr]; exact h2) fun s2 u2 => wp_vop (upd_addw s2 x x .xmm12) fun s3 u3 => ?_
  have k3 : ∀ r, r ≠ x → ∀ e < 16, wd s3 r e = wd s r e := fun r hr e he => by rw [u3.other r hr e he, u2.other r hr e he, u1.other r hr e he]
  refine (WP.block_append_iff (M := isa) (l₁ := Y.mt x t .xmm10 .xmm11)).mpr (WP.mono (mt_ok hxt (xn _ (by decide)).symm (tn _ (by decide)) (tn _ (by decide)).symm
    fun e he => by rw [k3 _ (xn _ (by decide)) e he, hq e he]) fun s4 ⟨u4, v4⟩ => ?_)
  have k4 : ∀ r, r ≠ x → r ≠ t → ∀ e < 16, wd s4 r e = wd s r e := fun r hr hr' e he => by rw [u4.other r (by simp [hr, hr']) e he, k3 r hr e he]
  refine (WP.block_append_iff (M := isa) (l₁ := cadd x t)).mpr (WP.mono (cadd_ok hxt (tn _ (by decide)).symm
    fun e he => by rw [k4 _ (xn _ (by decide)) (tn _ (by decide)) e he, hq e he]) fun s5 ⟨u5, v5⟩ => ?_)
  have k5 : ∀ r, r ≠ x → r ≠ t → ∀ e < 16, wd s5 r e = wd s r e := fun r hr hr' e he => by rw [u5.other r (by simp [hr, hr']) e he, k4 r hr hr' e he]
  refine wp_vop (upd_subw s5 x .xmm9 x) fun s6 u6 => wp_vop (upd_mullw s6 x x .xmm8) fun s7 u7 => wp_vop (upd_and s7 x x .xmm7) fun s8 u8 =>
    wp_dop (dupd_madd s8 x x .xmm6) fun s9 u9 => WP.block_nil
      ⟨((((((((u1.same.trans u2.same).trans u3.same).trans u4).trans u5).trans u6.same).trans u7.same).trans u8.same).trans u9.same).mono (by simp), fun j hj => ?_⟩
  have cs : ∀ (r : XReg) (k : Nat), (r, k) ∈ cCs d → r ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm15] →
      ∀ e < 16, wd s5 r e = rowW k e := fun r k hk hr e he => by rw [k5 r (xn r hr) (tn r hr) e he]; exact hc _ hk e he
  have rw' := comp_rows d (DS.mem hd)
  have w8 : ∀ e < 16, (wd s8 x e).toNat = (cX d v (n + e)).toNat := fun e he => by
    obtain ⟨r0, r1, r2, r3, _, r5, r6⟩ := rw' e he
    have c12 : wd s2 .xmm12 e = BitVec.ofNat 16 (1664 * 1665 ^ d % 3329) := by
      rw [u2.other _ (xn _ (by decide)) e he, u1.other _ (xn _ (by decide)) e he]; exact (hc (.xmm12, cRow d) (by simp [cCs]) e he).trans r0
    have c10 : wd s3 .xmm10 e = BitVec.ofNat 16 (2 ^ d * R % 3329) := by rw [k3 _ (xn _ (by decide)) e he]; exact (hc (.xmm10, cRow d + 1) (by simp [cCs]) e he).trans r1
    have c11 : wd s3 .xmm11 e = BitVec.ofNat 16 (2 ^ d * R % 3329) * 62209#16 := by rw [k3 _ (xn _ (by decide)) e he]; exact (hc (.xmm11, cRow d + 2) (by simp [cCs]) e he).trans r2
    have e8 : wd s8 x e = compW d (wordAt s.mem (s.gpr .rdi) (n + e) + wordAt s.mem (s.gpr .rdx) (n + e)) := by
      rw [u8.val e he, u7.val e he, u7.other _ (xn _ (by decide)) e he, u6.val e he, u6.other _ (xn _ (by decide)) e he, u6.other _ (xn _ (by decide)) e he,
        cs .xmm9 201 (by simp [cCs]) (by decide) e he, cs .xmm8 197 (by simp [cCs]) (by decide) e he, cs .xmm7 (cRow d + 3) (by simp [cCs]) (by decide) e he,
        r3, r5, r6, v5 e he, v4 e he (by rw [c10, c11]), c10, u3.val e he, c12, u2.val e he, u1.val e he, u1.mem, ea_at, ea_at, u1.gpr, wordAt_off, wordAt_off,
        NttR.lo_mul, compW]
    obtain ⟨a1, a2, a3⟩ := hv e he
    have hi := W.toInt_add16 (a := wordAt s.mem (s.gpr .rdi) (n + e)) (b := wordAt s.mem (s.gpr .rdx) (n + e)) (by omega_using [a2]) (by omega_using [a3])
    rw [e8, compW_int hd (v := v (n + e)) (by rw [hi]; exact a1) (by rw [hi]; exact ⟨by omega_using [a2], by omega_using [a3]⟩), cX_toNat hd]
  have c6 : ∀ e < 16, wd s8 .xmm6 e = BitVec.ofNat 16 (if e % 2 = 0 then 1 else 2 ^ d) := fun e he => by
    rw [u8.other _ (xn _ (by decide)) e he, u7.other _ (xn _ (by decide)) e he, u6.other _ (xn _ (by decide)) e he,
      cs .xmm6 (cRow d + 4) (by simp [cCs]) (by decide) e he]; exact (rw' e he).2.2.2.2.1
  have h2d := DS.le hd
  have hb : ∀ e < 16, (wd s8 x e).toNat < 2 ^ 15 := fun e he => by
    rw [w8 e he, cX_toNat hd]; have := comp_lt d (v (n + e)); omega_using [this, h2d]
  have hp : (BitVec.ofNat 16 (2 ^ d)).toNat = 2 ^ d := by rw [BitVec.toNat_ofNat]; omega_using [h2d]
  rw [u9.val j hj, c6 _ (by omega_using [hj]), c6 _ (by omega_using [hj]), ifp (by omega_using []), ifn (by omega_using []), muls_ofNat (hb _ (by omega_using [hj])) (by decide),
    muls_ofNat (hb _ (by omega_using [hj])) (by rw [hp]; omega_using [h2d]), w8 _ (by omega_using [hj]), w8 _ (by omega_using [hj]), hp, ← BitVec.ofNat_add,
    show (BitVec.ofNat 16 1).toNat = 1 from rfl, Nat.mul_one, Nat.add_comm, Nat.mul_comm]

theorem bt_dd (s : State) (r : XReg) (l : Nat) {m : Nat} (hm : m < 128) : bt s r l m = (dd s r (4 * l + m / 32)).getLsbD (m % 32) := by
  rw [bt, dd, show (4 * l + m / 32) / 4 = l by omega_using [hm], show (4 * l + m / 32) % 4 = m / 32 by omega_using [hm], getLsbD_dword,
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
  exact congrArg _ (by omega_using [])

/-- The bits after `cLd` of coefficients `n` to `n + 15`. -/
def pairs (d : Nat) (x t : XReg) (n : Nat) (I : Bits) : Bits := fun r l m =>
  bif r == x then bif Nat.blt (m % 32) d then .at (n + 2 * (4 * l + m / 32)) (m % 32) else
    bif Nat.blt (m % 32) (2 * d) then .at (n + (2 * (4 * l + m / 32) + 1)) (m % 32 - d) else .zero
  else bif r == t then .bad else I r l m

theorem Has.keep {w : Nat} {X : Nat → BitVec w} {I : Bits} {s s' : State} (h : Has X I s) {ds : List XReg} (u : Same ds s s') {r : XReg} (hr : r ∉ ds) :
    ∀ l < 2, ∀ m < 128, (I r l m).Ok X (bt s' r l m) := fun l hl m hm => by
  have e : bt s' r l m = bt s r l m := by
    rw [bt_dd _ _ _ hm, bt_dd _ _ _ hm, u.dd hr (by omega_using [hl, hm])]
  rw [e]; exact h r l hl m hm

/-- Two values of `d` bits next to each other in each doubleword of `x`. -/
theorem pairs_ok {X : Nat → BitVec 16} {d n : Nat} (hX : ∀ m, (X m).toNat < 2 ^ d) {x t : XReg} {s s' : State} (u : Same [x, t] s s')
    (a : ∀ j < 8, dd s' x j = BitVec.ofNat 32 (2 ^ d * (X (n + (2 * j + 1))).toNat + (X (n + 2 * j)).toNat)) {I : Bits} (hI : Has X I s) :
    Has X (pairs d x t n I) s' := fun r l hl m hm => by
  rw [pairs, cond_eq_ite]
  split
  · rename_i hr
    rw [eq_of_beq hr, bt_dd _ _ _ hm, a _ (by omega_using [hl, hm])]
    generalize 4 * l + m / 32 = j
    rw [BitVec.getLsbD_ofNat, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.testBit_two_pow_mul_add _ (hX _)]
    simp only [cond_eq_ite, Nat.blt_eq]
    split
    · rfl
    · split
      · rfl
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hX _) (Nat.pow_le_pow_right (by decide) (by omega_using [‹¬ m % 32 < 2 * d›])))
  · rename_i hr
    rw [cond_eq_ite]
    split
    · trivial
    · rename_i hr'
      exact hI.keep u (by simpa using ⟨by simpa using hr, by simpa using hr'⟩) l hl m hm

theorem cLd_ok {d n : Nat} (hd : DS d) {x t : XReg} (hx : x ∈ cTmp) (ht : t ∈ cTmp) (hxt : x ≠ t) {s : State} (hc : Consts (cCs d) s)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) {v : Nat → Zq}
    (h1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (2 * n)) 32) (h2 : InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (2 * n)) 32)
    (hv : ∀ e < 16, SumW (wordAt s.mem (s.gpr .rdi) (n + e)) (wordAt s.mem (s.gpr .rdx) (n + e)) (v (n + e))) {I : Bits} (hI : Has (cX d v) I s) :
    WP isa (.block (cLd x t (2 * n))) s fun s' => Same [x, t] s s' ∧ Has (cX d v) (pairs d x t n I) s' := by
  exact WP.mono (cLd_dd hd hx ht hxt hc hq h1 h2 hv) fun s' ⟨u, a⟩ => ⟨u, pairs_ok (fun m => by rw [cX_toNat hd]; exact comp_lt d _) u a hI⟩

/-! ## The packing, bit by bit -/

/-- `n` bits of half `l` of `r` are those from bit `p` on of the values of `d` bits, one after the other. -/
def seq (B : Bits) (r : XReg) (l d p n : Nat) : Bool := (List.range n).all fun m => B r l m == .at ((p + m) / d) ((p + m) % d)

theorem seq_ok {w : Nat} {X : Nat → BitVec w} {B : Bits} {s : State} {r : XReg} {l d p n : Nat} (hB : Has X B s) (h : seq B r l d p n = true)
    (hl : l < 2) (hn : n ≤ 128) {m : Nat} (hm : m < n) : bt s r l m = (X ((p + m) / d)).getLsbD ((p + m) % d) := by
  have a := hB r l hl m (by omega_using [hm, hn])
  have b := eq_of_beq (List.all_eq_true.mp h m (List.mem_range.mpr hm))
  rw [b] at a
  exact a

/-- A bit of a byte of a write. -/
theorem write_bit (m : Mem) (a : Addr) {n : Nat} (v : BitVec (8 * n)) (hn : n ≤ 64) {P : Nat} (h : P < 8 * n) :
    ((m.writeW a v) (a + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = v.getLsbD P := by
  have e : (a + BitVec.ofNat 64 (P / 8) - a).toNat = P / 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega_using [h, hn]
  simp only [Mem.writeW, Mem.write, e]
  rw [ifp (by omega_using [h]), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, BitVec.getLsbD_setWidth,
    Nat.div_add_mod, decide_eq_true (by omega_using [h]), Bool.true_and]

/-- The bytes at `a` are the values `X` of `d` bits, one after the other. -/
def MBits {w : Nat} (m : Mem) (a : Addr) (X : Nat → BitVec w) (d N : Nat) : Prop :=
  ∀ P < N, (m (a + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (X (P / d)).getLsbD (P % d)

theorem st16_ok {s : State} {r : XReg} {m : MemOp} (h : InRegions s.wr (s.ea m) 16) :
    WP isa (.block [.vmovdquStore .l128 m r]) s fun s' => s' = { s with mem := s.mem.writeW (s.ea m) (s.xmm r) } :=
  WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.store128]
    rw [ifp h], WP.block_nil rfl⟩

/-- What `cPack` leaves: `n` bytes from `a` on are written, of which the first `N` bits are the values. -/
structure Packed {w : Nat} (a : Addr) (X : Nat → BitVec w) (d n N : Nat) (s s' : State) : Prop where
  same : Same cTmp s { s' with mem := s.mem }
  frame : Frame [⟨a, n⟩] s.mem s'.mem
  bits : MBits s'.mem a X d N

/-- 16 bytes at `p`, and 16 at `o` more, of `x` after the operations `ops` if any. -/
theorem st2_ok {w : Nat} {X : Nat → BitVec w} {C : List (XReg × Nat)} {I : Bits} {s : State} {p : Reg} {r x : XReg} {ops : List VOp} {ds : List XReg} {o d N : Nat}
    (hd : ops.mapM dest = some ds) (hds : ∀ r ∈ ds, r ∈ cTmp) (hn : ∀ c ∈ C, c.1 ∉ ds) (hC : Consts C s) (hI : Has X I s) (ho : o ≤ 16) (hN : N ≤ 8 * o + 128)
    (h1 : seq I r 0 d 0 (8 * o) = true) (h2 : seq (trace C I ops.reverse) x 0 d (8 * o) (N - 8 * o) = true)
    (hw : InRegions s.wr (s.gpr p) (o + 16)) :
    WP isa (.block (([.vmovdquStore .l128 (at_ p 0) r] : List Instr) ++ (ops.map .vop ++ ([.vmovdquStore .l128 (at_ p o) x] : List Instr)))) s
      (Packed (s.gpr p) X d (o + 16) N s) := by
  have ea : ∀ {s' : State} k, s'.gpr = s.gpr → s'.ea (at_ p k) = s.gpr p + BitVec.ofNat 64 k := fun k h => by rw [ea_at, h]
  have w1 : InRegions s.wr (s.gpr p + BitVec.ofNat 64 0) 16 := CallLay.inRegions_sub hw (by omega_using []) (by omega_using [ho])
  have w2 : InRegions s.wr (s.gpr p + BitVec.ofNat 64 o) 16 := CallLay.inRegions_sub hw (by omega_using []) (by omega_using [ho])
  refine WP.block_append_iff.mpr (WP.mono (st16_ok (by rw [ea 0 rfl]; exact w1)) fun s1 e1 => ?_)
  rw [ea 0 rfl, add_ofNat_zero] at e1
  have a1 : s1.gpr = s.gpr ∧ s1.wr = s.wr ∧ s1.mem = s.mem.writeW (s.gpr p) (s.xmm r) := by rw [e1]; exact ⟨rfl, rfl, rfl⟩
  have S1 : Same [] s { s1 with mem := s.mem } := by rw [e1]; exact Same.refl _ _
  have C1 : Consts C s1 := by rw [e1]; exact hC
  have I1 : Has X I s1 := by rw [e1]; exact hI
  clear e1
  refine WP.block_append_iff.mpr (WP.mono (trace_ok (os := []) hd hn C1 I1) fun s2 ⟨u2, b2⟩ => ?_)
  rw [List.append_nil] at b2
  refine WP.mono (st16_ok (by rw [ea o (u2.gpr.trans a1.1), u2.wr, a1.2.1]; exact w2)) fun s3 e3 => ?_
  rw [ea o (u2.gpr.trans a1.1), u2.mem, a1.2.2] at e3
  subst e3
  have f1 : Frame [⟨s.gpr p, o + 16⟩] s.mem (s.mem.writeW (s.gpr p) (s.xmm r)) := by
    have := (Frame.refl [⟨s.gpr p, o + 16⟩] s.mem).writeW (List.mem_singleton_self _) (s.xmm r) (b := s.gpr p + BitVec.ofNat 64 0)
      (Offset.contains_base _ (show 0 + 16 ≤ o + 16 by omega_using []) (by decide))
    rwa [add_ofNat_zero] at this
  refine ⟨?_, f1.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [ho])), fun P hP => ?_⟩
  · have : Same ds { s1 with mem := s.mem } { s2 with mem := s.mem } := ⟨u2.other, u2.gpr, rfl, u2.rd, u2.wr, u2.syms⟩
    exact (S1.trans this).mono (by simpa using hds)
  · dsimp only
    by_cases h : P < 8 * o
    · have a := seq_ok hI h1 (by decide) (by omega_using [ho]) h
      rw [Nat.zero_add] at a
      rw [((Frame.refl [⟨s.gpr p + BitVec.ofNat 64 o, 16⟩] _).writeW (List.mem_singleton_self _) (s2.xmm x) (Region.contains_self _ _)).bytes
        (R := ⟨s.gpr p, o⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint _ (Nat.le_refl _) (by omega_using [ho]))
        (show o ≤ _ by omega_using [ho]) (show P / 8 < o by omega_using [h]), write_bit _ _ (n := 16) _ (by decide) (by omega_using [h, ho]), ← a]
      rfl
    · obtain ⟨Q, rfl⟩ : ∃ Q, P = 8 * o + Q := ⟨P - 8 * o, by omega_using [h]⟩
      have a := seq_ok b2 h2 (by decide) (by omega_using [hN]) (m := Q) (by omega_using [hP])
      rw [show (8 * o + Q) / 8 = o + Q / 8 by omega_using [], show (8 * o + Q) % 8 = Q % 8 by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc,
        write_bit _ _ (n := 16) _ (by decide) (by omega_using [hP, hN]), ← a]
      rfl

/-- 32 bytes at `r11`. -/
theorem st1_ok {w : Nat} {X : Nat → BitVec w} {I : Bits} {s : State} {r : XReg} {d : Nat} (hI : Has X I s)
    (h1 : seq I r 0 d 0 128 = true) (h2 : seq I r 1 d 128 128 = true) (hw : InRegions s.wr (s.gpr .r11) 32) :
    WP isa (.block [yst (at_ .r11 0) r]) s (Packed (s.gpr .r11) X d 32 256 s) := by
  have ea : s.ea (at_ .r11 0) = s.gpr .r11 := by rw [ea_at, add_ofNat_zero]
  refine WP.mono (yst_ok (by rw [ea]; exact hw)) fun s1 e1 => ?_
  rw [ea] at e1
  subst e1
  refine ⟨Same.refl _ _, (Frame.refl [⟨s.gpr .r11, 32⟩] s.mem).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _), fun P hP => ?_⟩
  dsimp only
  rw [write_bit _ _ (n := 32) _ (by decide) hP]
  have b := bit_ymm s r (l := P / 128) (m := P % 128) (by omega_using [hP]) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at b
  rw [b]
  rcases (by omega_using [hP] : P / 128 = 0 ∨ P / 128 = 1) with h | h <;> rw [h]
  · have := seq_ok hI h1 (by decide) (by decide) (Nat.mod_lt P (by decide))
    rw [this, show 0 + P % 128 = P by omega_using [h]]
  · have := seq_ok hI h2 (by decide) (by decide) (Nat.mod_lt P (by decide))
    rw [this, show 128 + P % 128 = P by omega_using [h]]

theorem cCs_ne {d : Nat} : ∀ p ∈ cCs d, p.1 ∉ cTmp := fun p hp => by
  have h : p.1 ∈ [XReg.xmm12, .xmm10, .xmm11, .xmm7, .xmm6, .xmm5, .xmm4, .xmm9, .xmm8] := List.mem_map_of_mem (f := (·.1)) hp
  revert h; generalize p.1 = r; revert r; decide

/-- What `cPack` needs of its state: the constants, and the coefficients `v`, sums of words at `rdi` and `rdx`. -/
structure CPre (d : Nat) (v : Nat → Zq) (s : State) : Prop where
  c : Consts (cCs d) s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  rdi : InRegions (s.rd ++ s.wr) (s.gpr .rdi) (2 * cN d)
  rdx : InRegions (s.rd ++ s.wr) (s.gpr .rdx) (2 * cN d)
  v : ∀ n < cN d, SumW (wordAt s.mem (s.gpr .rdi) n) (wordAt s.mem (s.gpr .rdx) n) (v n)

theorem cN_le {d : Nat} (hd : DS d) : cN d ≤ 64 := by rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- 16 coefficients, and operations on them. -/
theorem cOps_ok {d : Nat} (hd : DS d) {v : Nat → Zq} {σ : State} (h : CPre d v σ) (n : Nat) (hn : n + 16 ≤ cN d) {x t : XReg} (hx : x ∈ cTmp)
    (ht : t ∈ cTmp) (hxt : x ≠ t) {ops : List VOp} {ds : List XReg} (hds : ops.mapM dest = some ds) (hs : ∀ r ∈ ds, r ∈ cTmp) {I : Bits} {s : State}
    (u : Same cTmp σ s) (b : Has (cX d v) I s) :
    WP isa (.block (cLd x t (2 * n) ++ ops.map .vop)) s fun s' => Same cTmp σ s' ∧ Has (cX d v) (trace (cCs d) (pairs d x t n I) ops.reverse) s' := by
  have hN := cN_le hd
  refine WP.block_append_iff.mpr (WP.mono (cLd_ok hd hx ht hxt (h.c.same u cCs_ne) (fun e he => by rw [u.other _ (by decide) e he]; exact h.q e he)
    (v := v) (by rw [u.rd, u.wr, u.gpr]; exact CallLay.inRegions_sub h.rdi (by omega_using [hn]) (by omega_using [hN]))
    (by rw [u.rd, u.wr, u.gpr]; exact CallLay.inRegions_sub h.rdx (by omega_using [hn]) (by omega_using [hN]))
    (fun e he => by rw [u.mem, u.gpr]; exact h.v _ (by omega_using [hn, he])) b) fun s1 ⟨u1, b1⟩ => ?_)
  have u1 : Same cTmp σ s1 := (u.trans u1).mono fun r hr => (List.mem_append.mp hr).elim id fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> with_reducible assumption
  refine WP.mono (trace_ok (os := []) hds (fun p hp h => cCs_ne p hp (hs _ h)) (h.c.same u1 cCs_ne) b1) fun s2 ⟨u2, b2⟩ => ⟨(u1.trans u2).mono
    fun r hr => (List.mem_append.mp hr).elim id (hs r), ?_⟩
  rwa [List.append_nil] at b2

/-- How many bytes `cPack` writes. -/
def cL (d : Nat) : Nat := if d = 10 then 26 else if d = 11 then 27 else if d = 4 then 32 else 20

/-- The operations of `cPack`, after each `cLd`. -/
def ops10 : List VOp := [.vvar .vpsllvd .l256 .xmm0 .xmm0 .xmm5, .vshift .psrlq .l256 .xmm0 .xmm0 12, .vbin .vpshufb .l256 .xmm0 .xmm0 .xmm4]
def ops11 : List VOp := [.vvar .vpsllvd .l256 .xmm0 .xmm0 .xmm5, .vshift .psrlq .l256 .xmm0 .xmm0 10, .vshift .psrldq .l256 .xmm1 .xmm0 8,
  .vshift .psllq .l256 .xmm1 .xmm1 44, .vvar .vpsrlvq .l256 .xmm0 .xmm0 .xmm4, .vbin .vpor .l256 .xmm0 .xmm0 .xmm1]
def ops4 (n : BitVec 8) : List VOp := [.vshift .pslld .l256 .xmm1 .xmm1 n, .vbin .vpor .l256 .xmm0 .xmm0 .xmm1]
def ops4' : List VOp := ops4 24 ++ [.vbin .vpshufb .l256 .xmm0 .xmm0 .xmm5, .vpermd .xmm0 .xmm4 .xmm0]
def ops5 (x : XReg) : List VOp := [.vvar .vpsllvd .l256 x x .xmm5, .vshift .psrlq .l256 x x 22, .vshift .psrldq .l256 .xmm2 x 8,
  .vshift .psllq .l256 .xmm2 .xmm2 20, .vbin .vpor .l256 x x .xmm2]
def ops5' : List VOp := ops5 .xmm1 ++ [.vperm2i128 .xmm2 .xmm0 .xmm1 0x20, .vperm2i128 .xmm3 .xmm0 .xmm1 0x31, .vbin .vpunpcklqdq .l256 .xmm0 .xmm2 .xmm3,
  .vbin .vpshufb .l256 .xmm0 .xmm0 .xmm4, .vextracti128 .xmm1 .xmm0 1, .vpalignr .l128 .xmm2 .xmm1 .xmm0 6, .vpalignr .l128 .xmm3 .xmm1 .xmm0 10]

def bits0 : Bits := fun _ _ _ => .bad
def bits10 : Bits := trace (cCs 10) (pairs 10 .xmm0 .xmm1 0 bits0) ops10.reverse
def bits11 : Bits := trace (cCs 11) (pairs 11 .xmm0 .xmm1 0 bits0) ops11.reverse
def bits4 : Bits :=
  trace (cCs 4) (pairs 4 .xmm1 .xmm2 48 (trace (cCs 4) (pairs 4 .xmm1 .xmm2 32 (trace (cCs 4) (pairs 4 .xmm1 .xmm2 16
    (trace (cCs 4) (pairs 4 .xmm0 .xmm2 0 bits0) [])) (ops4 8).reverse)) (ops4 16).reverse)) ops4'.reverse
def bits5 : Bits := trace (cCs 5) (pairs 5 .xmm1 .xmm2 16 (trace (cCs 5) (pairs 5 .xmm0 .xmm2 0 bits0) (ops5 .xmm0).reverse)) ops5'.reverse

theorem bits10_ok : seq bits10 .xmm0 0 10 0 (8 * 10) = true ∧
    seq (trace (cCs 10) bits10 [VOp.vextracti128 .xmm0 .xmm0 1].reverse) .xmm0 0 10 (8 * 10) (160 - 8 * 10) = true := by decide +kernel
theorem bits11_ok : seq bits11 .xmm0 0 11 0 (8 * 11) = true ∧
    seq (trace (cCs 11) bits11 [VOp.vextracti128 .xmm0 .xmm0 1].reverse) .xmm0 0 11 (8 * 11) (176 - 8 * 11) = true := by decide +kernel
theorem bits4_ok : seq bits4 .xmm0 0 4 0 128 = true ∧ seq bits4 .xmm0 1 4 128 128 = true := by decide +kernel
theorem bits5_ok : seq bits5 .xmm2 0 5 0 (8 * 4) = true ∧ seq (trace (cCs 5) bits5 [].reverse) .xmm3 0 5 (8 * 4) (160 - 8 * 4) = true := by decide +kernel

theorem Packed.of {w : Nat} {X : Nat → BitVec w} {d n N : Nat} {σ s s' : State} (u : Same cTmp σ s) (h : Packed (s.gpr .r11) X d n N s s') :
    Packed (σ.gpr .r11) X d n N σ s' where
  same := by
    have := (u.trans (u.mem ▸ h.same)).mono (ds' := cTmp) (by decide)
    exact this
  frame := by have := h.frame; rwa [u.mem, u.gpr] at this
  bits := by have := h.bits; rwa [u.gpr] at this

theorem cPack_ok {d : Nat} (hd : DS d) {v : Nat → Zq} {s : State} (h : CPre d v s) (hw : InRegions s.wr (s.gpr .r11) (cL d)) :
    WP isa (.block (cPack d)) s (Packed (s.gpr .r11) (cX d v) d (cL d) (cN d * d) s) := by
  have h0 : Has (cX d v) bits0 s := fun _ _ _ _ _ => trivial
  rcases hd with rfl | rfl | rfl | rfl
  · rw [show cPack 10 = (cLd .xmm0 .xmm1 (2 * 0) ++ ops10.map .vop) ++ (([.vmovdquStore .l128 (at_ .r11 0) .xmm0] : List Instr) ++
      ([VOp.vextracti128 .xmm0 .xmm0 1].map .vop ++ ([.vmovdquStore .l128 (at_ .r11 10) .xmm0] : List Instr))) from rfl, WP.block_append_iff]
    refine WP.mono (cOps_ok (by decide) h 0 (by decide) (by decide) (by decide) (by decide) rfl (by decide) (Same.refl _ _) h0) fun s1 ⟨u1, b1⟩ => ?_
    exact WP.mono (st2_ok (I := bits10) rfl (by decide) (by decide) (h.c.same u1 cCs_ne) b1 (by decide) (by decide) bits10_ok.1 bits10_ok.2
      (by rw [u1.gpr, u1.wr]; exact hw)) fun s2 p => p.of u1
  · rw [show cPack 11 = (cLd .xmm0 .xmm1 (2 * 0) ++ ops11.map .vop) ++ (([.vmovdquStore .l128 (at_ .r11 0) .xmm0] : List Instr) ++
      ([VOp.vextracti128 .xmm0 .xmm0 1].map .vop ++ ([.vmovdquStore .l128 (at_ .r11 11) .xmm0] : List Instr))) from rfl, WP.block_append_iff]
    refine WP.mono (cOps_ok (by decide) h 0 (by decide) (by decide) (by decide) (by decide) rfl (by decide) (Same.refl _ _) h0) fun s1 ⟨u1, b1⟩ => ?_
    exact WP.mono (st2_ok (I := bits11) rfl (by decide) (by decide) (h.c.same u1 cCs_ne) b1 (by decide) (by decide) bits11_ok.1 bits11_ok.2
      (by rw [u1.gpr, u1.wr]; exact hw)) fun s2 p => p.of u1
  · rw [show cPack 4 = (cLd .xmm0 .xmm2 (2 * 0) ++ ([] : List VOp).map .vop) ++ ((cLd .xmm1 .xmm2 (2 * 16) ++ (ops4 8).map .vop) ++
      ((cLd .xmm1 .xmm2 (2 * 32) ++ (ops4 16).map .vop) ++ ((cLd .xmm1 .xmm2 (2 * 48) ++ ops4'.map .vop) ++
        ([yst (at_ .r11 0) .xmm0] : List Instr)))) from rfl, WP.block_append_iff]
    refine WP.mono (cOps_ok (by decide) h 0 (by decide) (by decide) (by decide) (by decide) rfl (by decide) (Same.refl _ _) h0) fun s1 ⟨u1, b1⟩ => ?_
    refine WP.block_append_iff.mpr (WP.mono (cOps_ok (by decide) h 16 (by decide) (by decide) (by decide) (by decide) rfl (by decide) u1 b1) fun s2 ⟨u2, b2⟩ => ?_)
    refine WP.block_append_iff.mpr (WP.mono (cOps_ok (by decide) h 32 (by decide) (by decide) (by decide) (by decide) rfl (by decide) u2 b2) fun s3 ⟨u3, b3⟩ => ?_)
    refine WP.block_append_iff.mpr (WP.mono (cOps_ok (by decide) h 48 (by decide) (by decide) (by decide) (by decide) rfl (by decide) u3 b3) fun s4 ⟨u4, b4⟩ => ?_)
    exact WP.mono (st1_ok (I := bits4) b4 bits4_ok.1 bits4_ok.2 (by rw [u4.gpr, u4.wr]; exact hw)) fun s5 p => p.of u4
  · rw [show cPack 5 = (cLd .xmm0 .xmm2 (2 * 0) ++ (ops5 .xmm0).map .vop) ++ ((cLd .xmm1 .xmm2 (2 * 16) ++ ops5'.map .vop) ++
      (([.vmovdquStore .l128 (at_ .r11 0) .xmm2] : List Instr) ++
        (([] : List VOp).map .vop ++ ([.vmovdquStore .l128 (at_ .r11 4) .xmm3] : List Instr)))) from rfl, WP.block_append_iff]
    refine WP.mono (cOps_ok (by decide) h 0 (by decide) (by decide) (by decide) (by decide) rfl (by decide) (Same.refl _ _) h0) fun s1 ⟨u1, b1⟩ => ?_
    refine WP.block_append_iff.mpr (WP.mono (cOps_ok (by decide) h 16 (by decide) (by decide) (by decide) (by decide) rfl (by decide) u1 b1) fun s2 ⟨u2, b2⟩ => ?_)
    exact WP.mono (st2_ok (I := bits5) rfl (by decide) (by decide) (h.c.same u2 cCs_ne) b2 (by decide) (by decide) bits5_ok.1 bits5_ok.2
      (by rw [u2.gpr, u2.wr]; exact hw)) fun s3 p => p.of u2

/-! ## A polynomial of the ciphertext -/

/-- The bytes that `cPoly` may write: at most 6 after the polynomial. -/
def cT (d : Nat) : Nat := 32 * d + (cL d - cN d / 8 * d)

theorem cN_facts {d : Nat} (hd : DS d) : cN d * (256 / cN d) = 256 ∧ 8 * (cN d / 8 * d) = cN d * d ∧ cN d / 8 * d * (256 / cN d) = 32 * d ∧
    cN d / 8 * d ≤ cL d ∧ cL d ≤ 32 ∧ 16 ≤ cN d ∧ cN d ≤ 64 ∧ 4 ≤ d ∧ d ≤ 11 ∧ 1 ≤ 256 / cN d ∧ 256 / cN d < 256 ∧ cT d ≤ 32 * d + 6 := by
  rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- After `i` groups of the polynomial `V`, the sum of those at `p` and `e`, from `σ`. -/
structure CI (d : Nat) (σ : State) (out p e : Addr) (V : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rcx, .rdi, .rdx, .r11] σ s
  syms : s.syms = σ.syms
  c : Consts (cCs d) s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  rdi : s.gpr .rdi = p + BitVec.ofNat 64 (2 * cN d * i)
  rdx : s.gpr .rdx = e + BitVec.ofNat 64 (2 * cN d * i)
  r11 : s.gpr .r11 = out + BitVec.ofNat 64 (cN d / 8 * d * i)
  frame : Frame [⟨out, cT d⟩] σ.mem s.mem
  done : MBits s.mem out (cX d fun n => V[n]!) d (cN d * d * i)

theorem CI.rcx {d : Nat} {σ : State} {out p e : Addr} {V : Poly} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .rcx v s s')
    (h : CI d σ out p e V i s) : CI d σ out p e V i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  syms := o.syms.trans h.syms
  c := h.c.one o
  q := fun e he => (One.wd o _ e he).trans (h.q e he)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  frame := by rw [o.mem]; exact h.frame
  done := by rw [o.mem]; exact h.done

/-- The sum of the polynomials of words at `p` and `e`. -/
def SumP (m : Mem) (p e : Addr) (V : Poly) : Prop := ∀ n < 256, SumW (wordAt m p n) (wordAt m e n) V[n]!

section
variable {d : Nat} (hd : DS d) {σ : State} {out p e : Addr} {V : Poly} (hV : SumP σ.mem p e V)
  (hp : Covers [⟨p, 512⟩] (σ.rd ++ σ.wr)) (he : Covers [⟨e, 512⟩] (σ.rd ++ σ.wr)) (ho : Covers [⟨out, cT d⟩] σ.wr)
  (dp : Region.Disjoint ⟨p, 512⟩ ⟨out, cT d⟩) (de : Region.Disjoint ⟨e, 512⟩ ⟨out, cT d⟩)
include hd hV hp he ho dp de

theorem c_step {i : Nat} (hi : i < 256 / cN d) {s : State} (h : CI d σ out p e V i s) :
    WP isa (.block (cStep d)) s fun s' => CI d σ out p e V (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, _, _, f12⟩ := cN_facts hd
  have i1 : cN d * i + cN d ≤ 256 := by rw [← Nat.mul_succ, ← f1]; exact Nat.mul_le_mul_left _ hi
  have i2 : cN d / 8 * d * i + cN d / 8 * d ≤ 32 * d := by rw [← Nat.mul_succ, ← f3]; exact Nat.mul_le_mul_left _ hi
  have i3 : cN d / 8 * d * i + cL d ≤ cT d := by rw [cT]; omega_using [i2, f4]
  have i4 : 2 * cN d * i = 2 * (cN d * i) := Nat.mul_assoc ..
  have wf : ∀ {q : Addr}, Region.Disjoint ⟨q, 512⟩ ⟨out, cT d⟩ → ∀ n < 256, wordAt s.mem q n = wordAt σ.mem q n := fun dq n hn =>
    h.frame.readW (r := ⟨_, 512⟩) (Offset.contains_base _ (by omega_using [hn]) (by omega_using [hn])) (fun r hr => by rw [List.mem_singleton.mp hr]; exact dq) (by decide)
  have rr : ∀ {q : Addr}, Covers [⟨q, 512⟩] (σ.rd ++ σ.wr) → InRegions (s.rd ++ s.wr) (q + BitVec.ofNat 64 (2 * cN d * i)) (2 * cN d) := fun cq => by
    rw [h.keep.2.1, h.keep.2.2]
    exact cq _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [i1, i4]) (by omega_using [i1, i4])⟩
  have hin : (⟨out, cT d⟩ : Region).Contains (out + BitVec.ofNat 64 (cN d / 8 * d * i)) (cL d) := Offset.contains_base _ i3 (by omega_using [i2, f9])
  rw [cStep, WP.block_append_iff]
  refine WP.mono (cPack_ok hd (v := fun n => V[cN d * i + n]!) ⟨h.c, h.q, by rw [h.rdi]; exact rr hp, by rw [h.rdx]; exact rr he, fun n hn => ?_⟩ (by
    rw [h.r11, h.keep.2.2]; exact ho _ _ ⟨_, List.mem_singleton_self _, hin⟩)) fun s1 P => ?_
  · rw [h.rdi, h.rdx, i4, wordAt_off, wordAt_off, wf dp _ (by omega_using [i1, hn]), wf de _ (by omega_using [i1, hn])]
    exact hV _ (by omega_using [i1, hn])
  have F1 := P.frame
  have B1 := P.bits
  rw [h.r11] at F1 B1
  obtain ⟨g1, r1, w1, y1⟩ : s1.gpr = s.gpr ∧ s1.rd = s.rd ∧ s1.wr = s.wr ∧ s1.syms = s.syms := ⟨P.same.gpr, P.same.rd, P.same.wr, P.same.syms⟩
  have z1 : ∀ r, r ∉ cTmp → ∀ e < 16, wd s1 r e = wd s r e := P.same.other
  have c1 : Consts (cCs d) s1 := fun p hp e he => (z1 _ (cCs_ne p hp) e he).trans (h.c p hp e he)
  have q1 : ∀ e < 16, wd s1 .xmm15 e = 3329#16 := fun e he => (z1 _ (by decide) e he).trans (h.q e he)
  have K1 : Keep [] s s1 := ⟨fun r _ => by rw [g1], r1, w1⟩
  have F2 : Frame [⟨out, cT d⟩] s.mem s1.mem := F1.sub fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ i3⟩
  have D1 : MBits s1.mem out (cX d fun n => V[n]!) d (cN d * d * (i + 1)) := fun P hP => by
    have e1 : cN d * d * i = 8 * (cN d / 8 * d * i) := by rw [← f2, Nat.mul_assoc]
    have e2 : cN d * d * i = d * (cN d * i) := by rw [Nat.mul_comm (cN d), Nat.mul_assoc]
    rw [Nat.mul_succ] at hP
    by_cases hPi : P < cN d * d * i
    · rw [F1.bytes (R := ⟨out, cN d / 8 * d * i⟩) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint out (Nat.le_refl _) (by omega_using [i2, f5, f9]))
        (show cN d / 8 * d * i ≤ _ by omega_using [i2, f9]) (show P / 8 < cN d / 8 * d * i by omega_using [hPi, e1])]
      exact h.done P hPi
    · obtain ⟨Q, rfl⟩ : ∃ Q, P = cN d * d * i + Q := ⟨P - cN d * d * i, by omega_using [hPi]⟩
      have a := B1 Q (by omega_using [hP])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at a
      rw [show (cN d * d * i + Q) / 8 = cN d / 8 * d * i + Q / 8 by omega_using [e1], show (cN d * d * i + Q) % 8 = Q % 8 by omega_using [e1], a, e2,
        Nat.mul_add_div (by omega_using [f8]), Nat.mul_add_mod]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdi (.imm (BitVec.ofNat 32 (2 * cN d))), .alu .add .rdx (.imm (BitVec.ofNat 32 (2 * cN d)))] : List Instr))).mpr
    (WP.mono (add2_ok s1 .rdi .rdx (c := 2 * cN d) (c' := 2 * cN d) (by omega_using [f7]) (by omega_using [f7])) fun s7 ⟨s6, o6, o7⟩ =>
    WP.mono (add_ok s7 .r11 (c := cN d / 8 * d) (by omega_using [f4, f5])) fun s8 o8 => ⟨?_, by
      rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), g1]⟩)
  have m8 : s8.mem = s1.mem := by rw [o8.mem, o7.mem, o6.mem]
  exact {
    keep := ((((h.keep.trans K1).trans o6.keep).trans o7.keep).trans o8.keep).mono (by decide)
    syms := by rw [o8.syms, o7.syms, o6.syms, y1]; exact h.syms
    c := ((c1.one o6).one o7).one o8
    q := fun e he => by rw [One.wd o8 _ e he, One.wd o7 _ e he, One.wd o6 _ e he]; exact q1 e he
    rdi := by rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.val, g1, h.rdi]; exact ptr_step ..
    rdx := by rw [o8.keep.gpr (by decide), o7.val, o6.keep.gpr (by decide), g1, h.rdx]; exact ptr_step ..
    r11 := by rw [o8.val, o7.keep.gpr (by decide), o6.keep.gpr (by decide), g1, h.r11]; exact ptr_step ..
    frame := by rw [m8]; exact h.frame.trans F2
    done := by rw [m8]; exact D1 }

theorem cPoly_ok (hk : Consts (cCs d) σ) (hq : ∀ e < 16, wd σ .xmm15 e = 3329#16) (h1 : σ.gpr .rdi = p) (h2 : σ.gpr .rdx = e) (h3 : σ.gpr .r11 = out) :
    WP isa (cPoly d) σ (CI d σ out p e V (256 / cN d)) :=
  rcxLoop_ok (cN_facts hd).2.2.2.2.2.2.2.2.2.1 (cN_facts hd).2.2.2.2.2.2.2.2.2.2.1 (CI d σ out p e V) (fun _ _ _ _ o h => h.rcx o)
    (fun i hi s h => c_step hd hV hp he ho dp de hi h) {
    keep := Keep.refl _ _
    syms := rfl
    c := hk
    q := hq
    rdi := by rw [h1, Nat.mul_zero, add_ofNat_zero]
    rdx := by rw [h2, Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [h3, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    done := fun _ h => absurd h (Nat.not_lt_zero _) }

end

/-- The bytes of a polynomial of the ciphertext. -/
theorem CI.bytes {d : Nat} (hd : DS d) {σ s : State} {out p e : Addr} {V : Poly} (h : CI d σ out p e V (256 / cN d) s) :
    bytesAt s.mem out (32 * d) = Spec.MlKem.compressEncode d V := by
  obtain ⟨f1, _, _, _, _, _, _, f8, _⟩ := cN_facts hd
  refine Z.c_bytes (by omega_using [f8]) fun P hP => ?_
  rw [h.done P (by rw [Nat.mul_right_comm, f1]; omega_using [hP]), ← cX_toNat hd (fun n => V[n]!)]
  rfl

theorem cRows_ok {d : Nat} (hd : DS d) {s : State} (h9 : s.gpr .r9 = s.syms yTbl) :
    WP isa (.block (cRows d)) s fun s' => Same ((cCs d).map (·.1)) s s' ∧ Consts (cCs d) s' := by
  refine rows_set (cCs d) ?_ ?_ h9
  · rcases hd with rfl | rfl | rfl | rfl <;> decide
  · rcases hd with rfl | rfl | rfl | rfl <;> decide

/-! ## `μ` -/

open Z (muF muW muF_val ecRegs e2P eW)

theorem ybc_ok {s : State} {d : XReg} {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 16) :
    WP isa (.block [.vbroadcasti128 d m]) s fun s' => WUpd s s' d fun e => wordAt s.mem (s.ea m) (e % 8) := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.load128]
    rw [ifp h]; rfl, WP.block_nil ?_⟩
  refine (WUpd.setV s d fun _ => s.mem.readW (s.ea m) 128).congr fun e _ => ?_
  have := readW_extract (k := 2 * (e % 8)) (n := 2) s.mem (s.ea m) (w := 128) (by omega_using [])
  rw [show 8 * (2 * (e % 8)) = 16 * (e % 8) by omega_using []] at this
  exact this

theorem upd_shufi {i : Nat} (s : State) (d a x : XReg) (hi : i < 8) (h : ∀ e < 16, wd s x e = BitVec.ofNat 16 (2 * i + 256 * (2 * i + 1))) :
    WUpd s ((VOp.vbin .vpshufb .l256 d a x).exec s) d fun e => wd s a (8 * (e / 8) + i) :=
  (WUpd.setV s d fun l => XBinOp.eval .pshufb (s.lane a l) (s.lane x l)).congr fun e he => by
    rw [shufb_word (mod8_lt e) hi (h e he), wd_lane _ _ hi]

/-- The constants of `muStep`. -/
abbrev muCs : List (XReg × Nat) := [(.xmm5, 230), (.xmm6, 231), (.xmm9, 232), (.xmm8, 234)]

theorem mu_rows : ∀ e < 16, rowW 230 e = BitVec.ofNat 16 (2 ^ e) ∧ rowW 231 e = 1665#16 ∧ rowW 232 e = BitVec.ofNat 16 (2 ^ (15 - e)) ∧
    rowW 233 e = 256#16 ∧ rowW 234 e = 514#16 := by decide +kernel

/-- A coefficient of `μ`, from the word `w` with its bit. -/
theorem mu_word (w : BitVec 16) {b : Nat} (hb : b < 16) :
    ((w &&& BitVec.ofNat 16 (2 ^ b)) * BitVec.ofNat 16 (2 ^ (15 - b))).sshiftRight (min (15 : BitVec 8).toNat 16) &&& 1665#16 =
      if w.getLsbD b then 1665#16 else 0#16 := by
  have tp : ∀ n, BitVec.ofNat 16 (2 ^ n) = BitVec.twoPow 16 n := fun n => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat])
  have h15 : ((w &&& BitVec.ofNat 16 (2 ^ b)) * BitVec.ofNat 16 (2 ^ (15 - b))).msb = w.getLsbD b := by
    rw [tp, tp, BitVec.mul_twoPow_eq_shiftLeft, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
    simp [show ¬ 15 < 15 - b by omega_using [], show 15 - (15 - b) = b by omega_using [hb], hb]
  rw [sra15, h15]
  cases w.getLsbD b <;> decide

theorem muHalf_ok {i : Nat} (hi : i < 8) {x : XReg} {m : MemOp} {s : State} (hc : Consts muCs s)
    (h7 : ∀ e < 16, wd s .xmm7 e = BitVec.ofNat 16 (2 * i + 256 * (2 * i + 1))) {f : Nat → BitVec 16} (hf : ∀ e < 16, wd s x e = f (e % 8))
    (hw : InRegions s.wr (s.ea m) 32) :
    WP isa (.block (muHalf x m)) s fun s' => Same [.xmm0] s { s' with mem := s.mem } ∧
      ∃ t : State, s'.mem = s.mem.writeW (s.ea m) (t.ymm .xmm0) ∧
        ∀ e < 16, wd t .xmm0 e = wordAt s.mem (s.ea m) e + if (f i).getLsbD e then 1665#16 else 0#16 := by
  refine wp_vop (upd_shufi (i := i) s .xmm0 x .xmm7 hi h7) fun s1 u1 => wp_vop (upd_and s1 .xmm0 .xmm0 .xmm5) fun s2 u2 =>
    wp_vop (upd_mullw s2 .xmm0 .xmm0 .xmm9) fun s3 u3 => wp_vop (upd_sra s3 .xmm0 .xmm0 15) fun s4 u4 =>
    wp_vop (upd_and s4 .xmm0 .xmm0 .xmm6) fun s5 u5 => ?_
  have S5 : Same [.xmm0] s s5 := ((((u1.same.trans u2.same).trans u3.same).trans u4.same).trans u5.same).mono (by decide)
  have ea5 : s5.ea m = s.ea m := by simp only [State.ea, S5.gpr]
  refine wp_addm (by rw [ea5, S5.rd, S5.wr]; obtain ⟨r, a, b⟩ := hw; exact ⟨r, List.mem_append_right _ a, b⟩) fun s6 u6 => ?_
  have S6 : Same [.xmm0] s s6 := (S5.trans u6.same).mono (by decide)
  refine WP.mono (yst_as (a := s.ea m) (by simp only [State.ea, S6.gpr]) (by rw [S6.wr]; exact hw)) fun s7 ⟨e7, m7⟩ => ?_
  rw [S6.mem] at e7 m7
  refine ⟨(S6.trans (by exact e7)).mono (by decide), s6, m7, fun e he => ?_⟩
  obtain ⟨r1, r2, r3, _⟩ := mu_rows e he
  rw [u6.val e he, ea5, S5.mem, u5.val e he, u4.val e he, u3.val e he, u2.val e he, u1.val e he, u4.other .xmm6 (by decide) e he, u3.other .xmm6 (by decide) e he,
    u2.other .xmm6 (by decide) e he, u1.other .xmm6 (by decide) e he, hc (.xmm6, 231) (by decide) e he, u2.other .xmm9 (by decide) e he,
    u1.other .xmm9 (by decide) e he, hc (.xmm9, 232) (by decide) e he, u1.other .xmm5 (by decide) e he, hc (.xmm5, 230) (by decide) e he, r1, r2, r3,
    hf _ (by omega_using [he, hi]), show (8 * (e / 8) + i) % 8 = i by omega_using [hi], NttR.lo_mul, mu_word _ he, BitVec.add_comm]

/-- After `i` registers of each half of `e₂ + μ`. -/
structure UM (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends Base ecRegs (eW L s₀) s₀ s where
  r8 : s.gpr .r8 = s₀.gpr .r9
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rsi : s.gpr .rsi = s₀.gpr .rsi
  rdx : s.gpr .rdx = s₀.gpr .rdx
  rcx : s.gpr .rcx = s₀.gpr .rcx
  r11 : s.gpr .r11 = s₀.gpr .r9
  rax : s.gpr .rax = e2P L s₀ + BitVec.ofNat 64 (32 * i)
  c : Consts muCs s
  c3 : ∀ e < 16, wd s .xmm3 e = wordAt s₀.mem (s₀.gpr .r8) (e % 8)
  c4 : ∀ e < 16, wd s .xmm4 e = wordAt s₀.mem (s₀.gpr .r8) (8 + e % 8)
  c7 : ∀ e < 16, wd s .xmm7 e = BitVec.ofNat 16 (2 * i + 256 * (2 * i + 1))
  done : ∀ n < 256, wordAt s.mem (e2P L s₀) n = wordAt s₀.mem (e2P L s₀) n + if n % 128 < 16 * i then muW s₀ n else 0#16

theorem UM.r10 {L : Kem} {s₀ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : UM L s₀ i s) : UM L s₀ i s' where
  toBase := h.toBase.one o (by decide) (by decide)
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  rax := by rw [o.keep.gpr (by decide)]; exact h.rax
  c := h.c.one o
  c3 e he := by rw [One.wd o _ e he]; exact h.c3 e he
  c4 e he := by rw [One.wd o _ e he]; exact h.c4 e he
  c7 e he := by rw [One.wd o _ e he]; exact h.c7 e he
  done := by rw [o.mem]; exact h.done

section
open KpkeEnc (EPz rW tB yHat prods)

variable {L : Kem} {s₀ : State} (E : EPz L.zl L s₀) (W : PS L)
include E W

theorem mu_step {i : Nat} (hi : i < 8) {s : State} (h : UM L s₀ i s) :
    WP isa (.block muStep) s fun s' => UM L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  have hwr : ∀ j < 16, InRegions s.wr (e2P L s₀ + BitVec.ofNat 64 (32 * j)) 32 := fun j hj => by
    rw [h.keep.2.2, E.wr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨⟨s₀.gpr .rcx, 512 * (2 * L.k + 1)⟩, by simp, Offset.contains_base _ (by omega_using [hk, hj]) (by omega_using [hk, hj])⟩
  have fr : ∀ {m : Mem} {t : State} {j : Nat}, j < 16 → Frame (eW L s₀) s₀.mem m →
      Frame (eW L s₀) s₀.mem (m.writeW (e2P L s₀ + BitVec.ofNat 64 (32 * j)) (t.ymm .xmm0)) := fun hj hf =>
    hf.writeW (r := ⟨e2P L s₀, 512⟩) (by simp) _ (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))
  have ea1 : s.ea (at_ .rax 0) = e2P L s₀ + BitVec.ofNat 64 (32 * i) := by rw [ea_at, add_ofNat_zero, h.rax]
  rw [show muStep = muHalf .xmm3 (at_ .rax 0) ++ (muHalf .xmm4 (at_ .rax 256) ++
    ([Y.yb .vpaddw .xmm7 .xmm7 .xmm8, .alu .add .rax (.imm 32)] : List Instr)) from rfl, WP.block_append_iff]
  refine WP.mono (muHalf_ok hi h.c h.c7 (f := fun e => wordAt s₀.mem (s₀.gpr .r8) e) h.c3 (by rw [ea1]; exact hwr i (by omega_using [hi])))
    fun s1 ⟨e1, t1, m1, v1⟩ => ?_
  rw [ea1] at m1 v1
  have b1 := h.toBase.wrs e1 (by decide) (by rw [m1]; exact fr (by omega_using [hi]) h.frame)
  have g1 : s1.gpr = s.gpr := e1.gpr
  have w1 : s1.wr = s.wr := e1.wr
  have z1 : ∀ r, r ≠ .xmm0 → ∀ e < 16, wd s1 r e = wd s r e := fun r hr e he => e1.other r (by simpa using hr) e he
  have ea2 : s1.ea (at_ .rax 256) = e2P L s₀ + BitVec.ofNat 64 (32 * (i + 8)) := by
    rw [ea_at, g1, h.rax, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (e2P L s₀ + BitVec.ofNat 64 ·) (by omega_using [])
  have cm : ∀ p ∈ muCs, p.1 ≠ .xmm0 ∧ p.1 ≠ .xmm7 := by decide
  rw [WP.block_append_iff]
  refine WP.mono (muHalf_ok hi (x := .xmm4) (fun p hp e he => (z1 _ (cm p hp).1 e he).trans (h.c p hp e he))
    (fun e he => (z1 _ (by decide) e he).trans (h.c7 e he)) (f := fun e => wordAt s₀.mem (s₀.gpr .r8) (8 + e))
    (fun e he => (z1 _ (by decide) e he).trans (h.c4 e he)) (by rw [ea2, w1]; exact hwr (i + 8) (by omega_using [hi]))) fun s2 ⟨e2, t2, m2, v2⟩ => ?_
  rw [ea2] at m2 v2
  have b2 := b1.wrs e2 (by decide) (by rw [m2]; exact fr (by omega_using [hi]) b1.frame)
  have g2 : s2.gpr = s.gpr := e2.gpr.trans g1
  have z2 : ∀ r, r ≠ .xmm0 → ∀ e < 16, wd s2 r e = wd s r e := fun r hr e he => (e2.other r (by simpa using hr) e he).trans (z1 r hr e he)
  have d2 : ∀ n < 256, wordAt s2.mem (e2P L s₀) n = wordAt s₀.mem (e2P L s₀) n + if n % 128 < 16 * (i + 1) then muW s₀ n else 0#16 := fun n hn => by
    have hr : ∀ {j : Nat}, n / 16 = j → 16 * j + n % 16 = n := fun hj => by omega_using [hj]
    rw [m2, word_store _ _ (by omega_using [hi]) _ _ (by omega_using [hn])]
    split
    · rename_i hni
      have hb := hr hni
      rw [v2 _ (by omega_using []), show 32 * (i + 8) = 2 * (16 * (i + 8)) by omega_using [], wordAt_off, hb, m1, word_store _ _ (by omega_using [hi]) _ _ (by omega_using [hn]),
        ifn (show ¬ n / 16 = i by omega_using [hni]), h.done n hn, ifn (show ¬ n % 128 < 16 * i by omega_using [hni, hn, hi]),
        ifp (show n % 128 < 16 * (i + 1) by omega_using [hni, hi]), BitVec.add_zero, muW, show 8 + i = n / 16 by omega_using [hni]]
    · rename_i hni
      rw [m1, word_store _ _ (by omega_using [hi]) _ _ (by omega_using [hn])]
      split
      · rename_i hni'
        have hb := hr hni'
        rw [v1 _ (by omega_using []), show 32 * i = 2 * (16 * i) by omega_using [], wordAt_off, hb, h.done n hn, ifn (show ¬ n % 128 < 16 * i by omega_using [hni', hi]),
          ifp (show n % 128 < 16 * (i + 1) by omega_using [hni', hi]), BitVec.add_zero, muW, hni']
      · rename_i hni'
        rw [h.done n hn]
        exact congrArg _ (ite_congr (by simp only [eq_iff_iff]; omega_using [hni, hni', hn, hi]) (fun _ => rfl) fun _ => rfl)
  refine wp_vop (upd_addw s2 .xmm7 .xmm7 .xmm8) fun s8 u8 => WP.mono (add_ok s8 .rax (c := 32) (by decide)) fun s9 o9 => ⟨?_, by
    rw [o9.keep.gpr (by decide), u8.gpr, g2]⟩
  have z9 : ∀ r, r ≠ .xmm0 → r ≠ .xmm7 → ∀ e < 16, wd s9 r e = wd s r e := fun r h0 h7 e he => by
    rw [One.wd o9 _ e he, u8.other _ h7 e he, z2 r h0 e he]
  have g9 : ∀ r, r ≠ .rax → s9.gpr r = s.gpr r := fun r hr => by rw [o9.keep.gpr (by simpa using hr), u8.gpr, g2]
  exact {
    toBase := (b2.same u8.same (by decide)).one o9 (by decide) (by decide)
    r8 := by rw [g9 _ (by decide)]; exact h.r8
    rdi := by rw [g9 _ (by decide)]; exact h.rdi
    rsi := by rw [g9 _ (by decide)]; exact h.rsi
    rdx := by rw [g9 _ (by decide)]; exact h.rdx
    rcx := by rw [g9 _ (by decide)]; exact h.rcx
    r11 := by rw [g9 _ (by decide)]; exact h.r11
    rax := by rw [o9.val, u8.gpr, g2, h.rax]; exact ptr_step ..
    c := fun p hp e he => (z9 _ (cm p hp).1 (cm p hp).2 e he).trans (h.c p hp e he)
    c3 := fun e he => by rw [z9 _ (by decide) (by decide) e he]; exact h.c3 e he
    c4 := fun e he => by rw [z9 _ (by decide) (by decide) e he]; exact h.c4 e he
    c7 := fun e he => by
      rw [One.wd o9 _ e he, u8.val e he, z2 _ (by decide) e he, z2 _ (by decide) e he, h.c7 e he, h.c (.xmm8, 234) (by decide) e he, (mu_rows e he).2.2.2.2,
        ← BitVec.ofNat_add]
      exact congrArg _ (by omega_using [])
    done := by rw [o9.mem, u8.mem]; exact d2 }

theorem mu_start : WP isa (.block (([.mov .r11 (.reg .r9), .leaSym .r9 yTbl, yrow .xmm15 0] : List Instr) ++ muRows ++
    ([.mov .r8 (.reg .r11), .mov .rax (.reg .rcx), .alu .add .rax (.imm (BitVec.ofNat 32 (1024 * L.k)))] : List Instr))) s₀ (UM L s₀ 0) := by
  have hk := W.ct.2.2.2.1
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .r9)] : List Instr))).mpr (WP.mono (mov_ok s₀ .r11 .r9) fun s1 o1 => WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩)
  have o2 : One .r9 (s1.syms yTbl) s1 (s1.setReg .r9 (s1.syms yTbl)) := Z.one_of ..
  generalize s1.setReg .r9 (s1.syms yTbl) = s2 at o2
  refine (WP.block_append_iff (M := isa) (l₁ := ([yrow .xmm15 0] : List Instr))).mpr (WP.mono (yrow_ok (by decide) (by rw [o2.val, o2.syms])) fun s3 u3 => ?_)
  have g3 : ∀ r, r ≠ .r9 → r ≠ .r11 → s3.gpr r = s₀.gpr r := fun r h9 h11 => by
    rw [u3.gpr, o2.keep.gpr (by simpa using h9), o1.keep.gpr (by simpa using h11)]
  have rr : ∀ o, o + 16 ≤ 32 → InRegions (s3.rd ++ s3.wr) (s₀.gpr .r8 + BitVec.ofNat 64 o) 16 := fun o ho => by
    rw [u3.rd, u3.wr, o2.keep.2.1, o2.keep.2.2, o1.keep.2.1, o1.keep.2.2, E.rd]
    exact ⟨⟨s₀.gpr .r8, 32⟩, List.mem_append_left _ (by simp), Offset.contains_base _ ho (by omega_using [ho])⟩
  have ea3 : ∀ {s : State} o, s.gpr = s3.gpr → s.ea (at_ .r8 o) = s₀.gpr .r8 + BitVec.ofNat 64 o := fun o h => by rw [ea_at, h, g3 _ (by decide) (by decide)]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vbroadcasti128 .xmm3 (at_ .r8 0)] : List Instr))).mpr (WP.mono (ybc_ok (by
    rw [ea3 0 rfl]; exact rr 0 (by decide))) fun s4 u4 => ?_)
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vbroadcasti128 .xmm4 (at_ .r8 16)] : List Instr))).mpr (WP.mono (ybc_ok (by
    rw [ea3 16 u4.gpr, u4.rd, u4.wr]; exact rr 16 (by decide))) fun s4' u4' => ?_)
  have h9 : s4'.gpr .r9 = s4'.syms yTbl := by rw [u4'.gpr, u4.gpr, u3.gpr, o2.val, u4'.syms, u4.syms, u3.syms, o2.syms]
  refine (WP.block_append_iff (M := isa) (l₁ := ([(.xmm5, 230), (.xmm6, 231), (.xmm9, 232), (.xmm7, 233), (.xmm8, 234)] : List (XReg × Nat)).map
    fun p => yrow p.1 p.2)).mpr (WP.mono (rows_set _ (by decide) (by decide) h9) fun s5 ⟨u5, v5⟩ => ?_)
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .r11)] : List Instr))).mpr (WP.mono (mov_ok s5 .r8 .r11) fun s6 o6 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s6 .rax .rcx) fun s7 o7 =>
      WP.mono (add_ok s7 .rax (c := 1024 * L.k) (by omega_using [hk])) fun s8 o8 => ?_))
  have g5 : s5.gpr = s3.gpr := by rw [u5.gpr, u4'.gpr, u4.gpr]
  have g : ∀ r, r ≠ .r9 → r ≠ .r11 → r ≠ .r8 → r ≠ .rax → s8.gpr r = s₀.gpr r := fun r h1 h2 h3 h4 => by
    rw [o8.keep.gpr (by simpa using h4), o7.keep.gpr (by simpa using h4), o6.keep.gpr (by simpa using h3), g5, g3 r h1 h2]
  have r11 : s3.gpr .r11 = s₀.gpr .r9 := by rw [u3.gpr, o2.keep.gpr (by decide), o1.val]
  have z8 : ∀ r, ∀ e < 16, wd s8 r e = wd s5 r e := fun r e he => by rw [One.wd o8 _ e he, One.wd o7 _ e he, One.wd o6 _ e he]
  have m3 : s3.mem = s₀.mem := by rw [u3.mem, o2.mem, o1.mem]
  have m8 : s8.mem = s₀.mem := by rw [o8.mem, o7.mem, o6.mem, u5.mem, u4'.mem, u4.mem, m3]
  exact {
    keep := ⟨fun r hr => g r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
        (by rintro rfl; exact hr (by decide)), by
      rw [o8.keep.2.1, o7.keep.2.1, o6.keep.2.1, u5.rd, u4'.rd, u4.rd, u3.rd, o2.keep.2.1, o1.keep.2.1], by
      rw [o8.keep.2.2, o7.keep.2.2, o6.keep.2.2, u5.wr, u4'.wr, u4.wr, u3.wr, o2.keep.2.2, o1.keep.2.2]⟩
    frame := by rw [m8]; exact Frame.refl _ _
    r9 := by
      rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), u5.gpr, h9, o8.syms, o7.syms, o6.syms, u5.syms]
    q := fun e he => by
      rw [z8 _ e he, u5.other _ (by decide) e he, u4'.other _ (by decide) e he, u4.other _ (by decide) e he, u3.val e he]; exact q_row e he
    r8 := by rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.val, g5, r11]
    rdi := g _ (by decide) (by decide) (by decide) (by decide)
    rsi := g _ (by decide) (by decide) (by decide) (by decide)
    rdx := g _ (by decide) (by decide) (by decide) (by decide)
    rcx := g _ (by decide) (by decide) (by decide) (by decide)
    r11 := by rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), g5, r11]
    rax := by
      rw [o8.val, o7.val, o6.keep.gpr (by decide), g5, g3 _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero, e2P, ← Nat.mul_assoc]
    c := fun p hp e he => (z8 _ e he).trans (v5 p ((by decide : ∀ p ∈ muCs, p ∈ ([(.xmm5, 230), (.xmm6, 231), (.xmm9, 232), (.xmm7, 233),
      (.xmm8, 234)] : List (XReg × Nat))) p hp) e he)
    c3 := fun e he => by
      rw [z8 _ e he, u5.other _ (by decide) e he, u4'.other _ (by decide) e he, u4.val e he, ea3 0 rfl, m3, add_ofNat_zero]
    c4 := fun e he => by
      rw [z8 _ e he, u5.other _ (by decide) e he, u4'.val e he, ea3 16 u4.gpr, u4.mem, m3]; exact wordAt_off _ _ 8 _
    c7 := fun e he => by rw [z8 _ e he, v5 (.xmm7, 233) (by decide) e he, (mu_rows e he).2.2.2.1]
    done := fun n hn => by rw [m8, ifn (by omega_using []), BitVec.add_zero] }

end

/-! ## The whole function -/

theorem words_keep {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (wR p).Disjoint r) {f : Poly}
    (h : ∀ e < 256, Rep 1 (wordAt m p e) f[e]!) : ∀ e < 256, Rep 1 (wordAt m' p e) f[e]! := fun e he => by
  rw [Z.word_keep hf hd he]; exact h e he

theorem sumP_frame {rs : List Region} {m m' : Mem} {p e : Addr} {V : Poly} (hf : Frame rs m m') (hp : ∀ r ∈ rs, Region.Disjoint ⟨p, 512⟩ r)
    (he : ∀ r ∈ rs, Region.Disjoint ⟨e, 512⟩ r) (h : SumP m p e V) : SumP m' p e V := fun n hn => by
  rw [Z.word_keep hf hp hn, Z.word_keep hf he hn]; exact h n hn

theorem xc_ne (d : Nat) : .xmm15 ∉ (cCs d).map (·.1) := by simp [cCs]

section
open KpkeEnc (EPz tB yHat)
open Z (eU Fac add_assoc_poly eL eS wQ fQ eL_length eS_acc r_is sub_s e2_scr r_word a_is t_is eL_t pe_ok du_le ct_cov prods_u prods_v zq_add)

variable {L : Kem} {s₀ : State}

/-- What holds from `e₂ + μ` on. -/
structure EB (L : Kem) (s₀ s : State) : Prop extends Base ecRegs (eW L s₀) s₀ s where
  r8 : s.gpr .r8 = s₀.gpr .r9
  e2 : ∀ n < 256, (wordAt s.mem (e2P L s₀) n).toNat ≤ 4993 ∧
    (wordAt s.mem (e2P L s₀) n).toNat % 3329 = ((VG.Spec.MlKem.add (KpkeEnc.rW s₀ (2 * L.k)) (muF s₀))[n]!).val

theorem EB.one {s s' : State} (h : EB L s₀ s) {r : Reg} {v : BitVec 64} (o : One r v s s') (hr : r ∈ ecRegs) (h9 : r ≠ .r9) (h8 : r ≠ .r8) : EB L s₀ s' where
  toBase := h.toBase.one o hr h9
  r8 := by rw [o.keep.gpr (by simpa using Ne.symm h8)]; exact h.r8
  e2 := by rw [o.mem]; exact h.e2

theorem EB.same {s s' : State} (h : EB L s₀ s) {ds : List XReg} (u : Same ds s s') (hd : .xmm15 ∉ ds) : EB L s₀ s' where
  toBase := h.toBase.same u hd
  r8 := by rw [u.gpr]; exact h.r8
  e2 := by rw [u.mem]; exact h.e2

/-- After `j` transforms. -/
structure EN (L : Kem) (s₀ : State) (j : Nat) (s : State) : Prop extends EB L s₀ s where
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rsi : s.gpr .rsi = s₀.gpr .rsi
  rdx : s.gpr .rdx = s₀.gpr .rdx
  rcx : s.gpr .rcx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * j)
  r11 : s.gpr .r11 = fQ s₀ j
  c : Consts gCs s
  fac : ∀ j' < j, Fac s.mem (fQ s₀ j') (yHat L s₀)[j']!

/-- Before sum `i`. -/
structure ES (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends EB L s₀ s where
  rdi : s.gpr .rdi = wQ L s₀ i
  r11 : s.gpr .r11 = s₀.gpr .rdi
  fac : ∀ j < L.k, Fac s.mem (fQ s₀ j) (yHat L s₀)[j]!
  c : Consts tCs s
  done : ∀ i' < i, ∀ e < 256, Rep 1 (wordAt s.mem (wQ L s₀ i') e) (eS L s₀ i')[e]!

/-- After `i` rows of `Â`. -/
structure ER (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends ES L s₀ (i + 1) s where
  rsi : s.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (512 * i)
  rdx : s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * L.k)

/-- After `i` inverse transforms. -/
structure EV (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends EB L s₀ s where
  rdi : s.gpr .rdi = wQ L s₀ i
  r11 : s.gpr .r11 = s₀.gpr .rdi
  rdx : s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * L.k)
  done : ∀ i' < i, ∀ e < 256, Rep 1 (wordAt s.mem (wQ L s₀ i') e) (VG.Spec.MlKem.nttInv (eS L s₀ i'))[e]!
  rest : ∀ i', i ≤ i' → i' < L.k + 1 → ∀ e < 256, Rep 1 (wordAt s.mem (wQ L s₀ i') e) (eS L s₀ i')[e]!

theorem EN.r10 {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : EN L s₀ j s) : EN L s₀ j s' where
  toEB := h.toEB.one o (by decide) (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  c := h.c.one o
  fac := by rw [o.mem]; exact h.fac

theorem ES.one {i : Nat} {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : ES L s₀ i s) (hr : r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r10]) :
    ES L s₀ i s' := by
  have e : r ∈ ecRegs ∧ r ≠ .r9 ∧ r ≠ .r8 ∧ .rdi ∉ [r] ∧ .r11 ∉ [r] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  exact {
    toEB := h.toEB.one o e.1 e.2.1 e.2.2.1
    rdi := by rw [o.keep.gpr e.2.2.2.1]; exact h.rdi
    r11 := by rw [o.keep.gpr e.2.2.2.2]; exact h.r11
    fac := by rw [o.mem]; exact h.fac
    c := h.c.one o
    done := by rw [o.mem]; exact h.done }

theorem ER.r10 {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : ER L s₀ j s) : ER L s₀ j s' where
  toES := h.toES.one o (by decide)
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx

theorem EV.r10 {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : EV L s₀ j s) : EV L s₀ j s' where
  toEB := h.toEB.one o (by decide) (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  done := by rw [o.mem]; exact h.done
  rest := by rw [o.mem]; exact h.rest

/-- Before the compression of `u`. -/
structure EU (L : Kem) (s₀ σ : State) : Prop where
  keep : Keep ecRegs s₀ σ
  frame : Frame (eW L s₀) s₀.mem σ.mem
  u : ∀ i < L.k, SumP σ.mem (wQ L s₀ (i + 1)) (s₀.gpr .rcx + BitVec.ofNat 64 (512 * (L.k + i))) (eU L s₀ i)
  v : SumP σ.mem (wQ L s₀ 0) (e2P L s₀)
    (VG.Spec.MlKem.add (VG.Spec.MlKem.nttInv (eS L s₀ 0)) (VG.Spec.MlKem.add (KpkeEnc.rW s₀ (2 * L.k)) (muF s₀)))

/-- After `i` polynomials of `u`. -/
structure EP' (L : Kem) (s₀ σ : State) (i : Nat) (s : State) : Prop where
  keep : Keep ecRegs s₀ s
  r9 : s.gpr .r9 = s.syms yTbl
  c : Consts (cCs L.du) s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  rdi : s.gpr .rdi = wQ L s₀ (i + 1)
  rdx : s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * (L.k + i))
  r11 : s.gpr .r11 = s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * i)
  frame : Frame [⟨s₀.gpr .rdi, L.ctLen⟩] σ.mem s.mem
  done : ∀ i' < i, bytesAt s.mem (s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * i')) (32 * L.du) = Spec.MlKem.compressEncode L.du (eU L s₀ i')

theorem EP'.r10 {σ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : EP' L s₀ σ i s) : EP' L s₀ σ i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  r9 := by rw [o.keep.gpr (by decide), o.syms]; exact h.r9
  c := h.c.one o
  q := fun e he => (One.wd o _ e he).trans (h.q e he)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  frame := by rw [o.mem]; exact h.frame
  done := by rw [o.mem]; exact h.done

section

variable (E : EPz L.zl L s₀) (W : PS L)
include E W

omit W in
/-- A block that writes to the working space. -/
theorem EB.step {s s' : State} (h : EB L s₀ s) (b : Base ecRegs (eW L s₀) s₀ s') (g : s'.gpr .r8 = s.gpr .r8) {o : Region}
    (hf : Frame [o] s.mem s'.mem) (ho : Region.Sub o ⟨s₀.gpr .r9, L.zl⟩) : EB L s₀ s' where
  toBase := b
  r8 := by rw [g]; exact h.r8
  e2 := fun n hn => by
    rw [Z.word_keep hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact (e2_scr E (by omega)).sub_right ho) hn]
    exact h.e2 n hn

omit W in
theorem EB.left {s s' : State} (h : EB L s₀ s) {cs : List (XReg × Nat)} {rs : List Reg} {o : Region} (K : Left cs rs [o] s s') (hr : ∀ r ∈ rs, r ∈ ecRegs)
    (h9 : .r9 ∉ rs) (h8 : .r8 ∉ rs) (ho : Region.Sub o ⟨s₀.gpr .r9, L.zl⟩) : EB L s₀ s' :=
  h.step E (h.toBase.left K hr h9 fun r hr => ⟨_, List.mem_cons_self .., by rw [List.mem_singleton.mp hr]; exact ho⟩) (K.keep.gpr h8) K.frame ho

theorem en_step {j : Nat} (hj : j < L.k) {s : State} (h : EN L s₀ j s) :
    WP isa (nttB Y.fwdG) s fun s' => EN L s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  refine WP.mono (nttBG_ok (F := KpkeEnc.rW s₀ j) h.r9 h.q h.c ?_ ?_ ?_ fun i hi => ?_) fun s1 ⟨K, g1, g2, F⟩ => ⟨?_, K.keep.gpr (by decide)⟩
  · rw [h.rcx, h.keep.2.2, h.keep.2.1, E.wr]
    exact cov_one (R := ⟨s₀.gpr .rcx, 512 * (2 * L.k + 1)⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
  · rw [h.r11, h.keep.2.2, E.wr]
    exact cov_one (R := ⟨s₀.gpr .r9, L.zl⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
  · rw [h.rcx, h.r11]; exact (e2_scr E (by omega)).sub_right (sub_s W (by omega))
  · rw [h.rcx]; exact Rep.of_can (r_word E W h.frame (by omega) hi)
  rw [h.r11] at F K g2
  exact {
    toEB := h.toEB.left E K (by decide) (by decide) (by decide) (sub_s W (by omega))
    rdi := by rw [K.keep.gpr (by decide)]; exact h.rdi
    rsi := by rw [K.keep.gpr (by decide)]; exact h.rsi
    rdx := by rw [K.keep.gpr (by decide)]; exact h.rdx
    rcx := by rw [g1, h.rcx]; exact ptr_step ..
    r11 := by rw [g2]; exact ptr_step ..
    c := K.cs
    fac := fun j' hj' => by
      by_cases e : j' = j
      · subst e; rw [EncMulY.vecAtW16_map_get _ _ hj]; exact F
      · exact (h.fac j' (by omega)).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega) (by omega) (by omega) }

/-- What `rowLoop_ok` needs of memory. -/
theorem es_mem {i : Nat} (hi : i < L.k + 1) {s : State} (h : ES L s₀ i s) :
    (∀ j < L.k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (yHat L s₀)[j]!) ∧
    (∀ j < L.k, (pR (s.gpr .r8 + BitVec.ofNat 64 (1024 * j))).Disjoint (wR (s.gpr .rdi))) ∧
    Covers [⟨s.gpr .r8, 1024 * L.k⟩] (s.rd ++ s.wr) ∧ Covers [wR (s.gpr .rdi)] s.wr := by
  have hk := W.ct.2.2.2.1
  rw [h.r8, h.rdi, h.keep.2.2, E.wr]
  refine ⟨h.fac, fun j hj => Offset.disjoint _ (by omega) (by omega) (by omega), Covers.right ?_, ?_⟩
  · have := Offset.contains_base (s₀.gpr .r9) (n := 1024 * L.k) (d := 0) (k := L.zl) (by omega) (by omega)
    rw [add_ofNat_zero] at this
    exact cov_one (by simp) this
  · exact cov_one (R := ⟨s₀.gpr .r9, L.zl⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))

/-- Sum `i`, from `rowLoop_ok` for it. -/
theorem es_end {i : Nat} (hi : i < L.k + 1) {D : Nat → Addr} {s s1 : State} (h : ES L s₀ i s) (r : RInv s D (eS L s₀ i) 16 s1) {s2 : State}
    (o : One .rdi (s1.gpr .rdi + BitVec.ofNat 64 1024) s1 s2) : ES L s₀ (i + 1) s2 := by
  have hk := W.ct.2.2.2.1
  have hf := r.frame
  have hd := r.done
  rw [h.rdi] at hf hd
  have hs : Region.Sub (wR (wQ L s₀ i)) ⟨s₀.gpr .r9, L.zl⟩ := sub_s W (by omega)
  have hq : ∀ e < 16, wd s1 .xmm15 e = 3329#16 := fun e he => by rw [r.vec _ (by decide) e he]; exact h.q e he
  have b1 : EB L s₀ s1 := h.toEB.step E {
    keep := (h.keep.trans r.keep).mono (by decide)
    frame := h.frame.trans (hf.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., hs⟩)
    r9 := by rw [r.keep.gpr (by decide), r.syms]; exact h.r9
    q := hq } (r.keep.gpr (by decide)) hf hs
  exact {
    toEB := b1.one o (by decide) (by decide) (by decide)
    rdi := by rw [o.val, r.keep.gpr (by decide), h.rdi]; exact ptr_step ..
    r11 := by rw [o.keep.gpr (by decide), r.keep.gpr (by decide)]; exact h.r11
    fac := fun j hj => by
      rw [o.mem]
      exact (h.fac j hj).frame hf fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
    c := Consts.one (fun p hp e he => (r.vec _ ((by decide : ∀ p ∈ tCs, p.1 ∉ tmps) p hp) e he).trans (h.c p hp e he)) o
    done := fun i' hi' => by
      rw [o.mem]
      by_cases e : i' = i
      · subst e; exact hd
      · exact words_keep hf (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)) (h.done i' (by omega)) }

theorem eRow12_ok {s : State} (h : ES L s₀ 0 s) (hc : Consts rCs s) (hdx : s.gpr .rdx = s₀.gpr .rdx) :
    WP isa (row12 L.k) s (RInv s (fun b => s₀.gpr .rdx + BitVec.ofNat 64 (24 * b)) (eS L s₀ 0) 16) := by
  have hk := W.ct.2.2.2.1
  obtain ⟨m1, m2, m3, m4⟩ := es_mem E W (by omega) h
  refine rowLoop_ok (ld := sLd) (D := fun b => s₀.gpr .rdx + BitVec.ofNat 64 (24 * b)) (by omega) (by omega) (eS_acc L s₀ 0)
    (by rw [hdx, Nat.mul_zero, add_ofNat_zero]) h.c m1 m2 m3 m4 (fun b hb u r _ j hj => ?_) fun b _ u hu => ?_
  · change LdOk _ ((eL L s₀ 0)[j]!) b u
    rw [eL_t hj]
    refine sLd_ok (P := s₀.gpr .rdx) (n := 384 * L.k) hb (by omega) (by omega) (by omega) (fun p hp e he => (r.vec _ ((by decide : ∀ p ∈ sCs, p.1 ∉ tmps) p hp) e he).trans (hc p (List.mem_append_left _ hp) e he))
      (fun e he => (r.vec _ (by decide) e he).trans (h.q e he)) ?_ r.rdx ?_
    · refine t_is E W (h.frame.trans (r.frame.sub fun r hr => ?_))
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_s W (by omega)⟩
    · rw [r.keep.2.1, h.keep.2.1, E.rd]
      have := Offset.contains_base (s₀.gpr .rdx) (n := 384 * L.k) (d := 0) (k := 384 * L.k) (by omega) (by omega)
      rw [add_ofNat_zero] at this
      exact cov_one (R := ⟨s₀.gpr .rdx, 384 * L.k⟩) (by simp) this
  · have := add_ok u .rdx (c := 24) (by decide)
    rw [hu, ptr_step] at this
    exact this

theorem er_step {i : Nat} (hi : i < L.k) {s : State} (h : ER L s₀ i s) :
    WP isa (.seq (row (512 * L.k) L.k) (.block [.alu .add .rdi (.imm 1024), .alu .add .rsi (.imm 512)])) s fun s' =>
      ER L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  obtain ⟨m1, m2, m3, m4⟩ := es_mem E W (by omega) h.toES
  have hL : ∀ j < L.k, (eL L s₀ (i + 1))[j]! = VG.Proof.MlKem.polyAtW 16 s₀.mem (s₀.gpr .rsi + BitVec.ofNat 64 (512 * (L.k * j + i))) := fun j hj => by
    rw [eL, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, EncMulY.colW_get _ _ hi hj]
  have hkk : ∀ j < L.k, L.k * j + i < L.k * L.k := fun j hj =>
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left L.k (Nat.succ_le_of_lt hj))
  have h16 : L.k * L.k ≤ 16 := Nat.mul_le_mul (show L.k ≤ 4 by omega) (show L.k ≤ 4 by omega)
  rw [row, show ([yst (ax .rdi 0) .xmm0] : List Instr) = [yst (ax .rdi 0) .xmm0] ++ [] from rfl]
  refine WP.seq (WP.mono (rowLoop_ok (ld := fun j => [yld .xmm0 (ax .rsi (512 * L.k * j))]) (ex := [])
    (D := fun _ => s₀.gpr .rcx + BitVec.ofNat 64 (512 * L.k)) (by omega) (by omega)
    (eS_acc L s₀ (i + 1)) h.rdx h.c m1 m2 m3 m4 (fun b hb u r hr j hj => ?_) (fun _ _ u hu => WP.block_nil ?_)) fun s1 r => ?_)
  · change LdOk _ ((eL L s₀ (i + 1))[j]!) b u
    have hsi : u.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (512 * i) := (r.keep.gpr (by decide)).trans h.rsi
    have hf := h.frame.trans (r.frame.sub (rs' := eW L s₀) fun r hr => by
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_s W (by omega)⟩)
    rw [hL j hj]
    refine ld16_ok hb hr (by rw [hsi, EncMulY.a16_addr]) ?_ fun e he => VG.Proof.MlKem.polyIsW_toNat (a_is E hf (hkk j hj)) he
    rw [r.keep.2.1, h.keep.2.1, E.rd]
    have h1 := hkk j hj
    exact cov_one (R := ⟨s₀.gpr .rsi, 512 * (L.k * L.k)⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
  · exact ⟨hu, Keep.refl _ _, rfl, fun _ _ => rfl, rfl⟩
  refine (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdi (.imm 1024)] : List Instr))).mpr
    (WP.mono (add_ok s1 .rdi (c := 1024) (by decide)) fun s2 o2 => WP.mono (add_ok s2 .rsi (c := 512) (by decide)) fun s3 o3 => ⟨?_, by
      rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), r.keep.gpr (by decide)]⟩)
  exact {
    toES := (es_end E W (by omega) h.toES r o2).one o3 (by decide)
    rsi := by rw [o3.val, o2.keep.gpr (by decide), r.keep.gpr (by decide), h.rsi]; exact ptr_step ..
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide)]; exact r.rdx }

theorem ev_step {i : Nat} (hi : i < L.k + 1) {s : State} (h : EV L s₀ i s) :
    WP isa (.seq Y.nttInv (.block [.alu .add .rdi (.imm 1024)])) s fun s' => EV L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hk := W.ct.2.2.2.1
  refine WP.seq (WP.mono (nttInv_ok (F := eS L s₀ i) h.r9 h.q ?_ (by rw [h.rdi]; exact h.rest i (Nat.le_refl _) hi)) fun s1 ⟨K, g, F⟩ => ?_)
  · rw [h.rdi, h.keep.2.2, E.wr]
    exact cov_one (R := ⟨s₀.gpr .r9, L.zl⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
  rw [h.rdi] at F K g
  refine WP.mono (add_ok s1 .rdi (c := 1024) (by decide)) fun s2 o => ⟨?_, by rw [o.keep.gpr (by decide), K.keep.gpr (by decide)]⟩
  have hd : ∀ i' < L.k + 1, i' ≠ i → ∀ r ∈ [wR (wQ L s₀ i)], (wR (wQ L s₀ i')).Disjoint r :=
    fun i' hi' e r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  exact {
    toEB := (h.toEB.left E K (by decide) (by decide) (by decide) (sub_s W (by omega))).one o (by decide) (by decide) (by decide)
    rdi := by rw [o.val, g]; exact ptr_step ..
    r11 := by rw [o.keep.gpr (by decide), K.keep.gpr (by decide)]; exact h.r11
    rdx := by rw [o.keep.gpr (by decide), K.keep.gpr (by decide)]; exact h.rdx
    done := fun i' hi' => by
      rw [o.mem]
      by_cases e' : i' = i
      · subst e'; exact F
      · exact words_keep K.frame (hd i' (by omega) e') (h.done i' (by omega))
    rest := fun i' h1 h2 => by
      rw [o.mem]; exact words_keep K.frame (hd i' h2 (by omega)) (h.rest i' (by omega) h2) }

theorem eu_step {σ : State} (hσ : EU L s₀ σ) {i : Nat} (hi : i < L.k) {s : State} (h : EP' L s₀ σ i s) :
    WP isa (.seq (cPoly L.du) (.block [.alu .add .rdi (.imm 512)])) s fun s' => EP' L s₀ σ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨hct0, _, _, hk, hdu, hdv, _⟩ := W.ct
  have hDS : DS L.du := hdu.elim .inl fun h => .inr (.inl h)
  obtain ⟨d1, d2, d3⟩ := du_le W hi
  obtain ⟨c1, c2, j1, j2⟩ := pe_ok E W (i := i + 1) (N := L.k + i) (by omega) (by omega)
  obtain ⟨_, _, f3, _, _, _, _, _, _, _, _, f12⟩ := cN_facts hDS
  have f2 : 2 * cN L.du * (256 / cN L.du) = 512 := by rcases hdu with h | h <;> rw [h] <;> rfl
  have hv : 128 ≤ 32 * L.dv := by rcases hdv with h | h <;> rw [h] <;> decide
  have hso : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * i), cT L.du⟩ ⟨s₀.gpr .rdi, L.ctLen⟩ := Offset.sub_base _ (by omega)
  have hrw : s.rd ++ s.wr = s₀.rd ++ s₀.wr := by rw [h.keep.2.1, h.keep.2.2]
  refine WP.seq (WP.mono (cPoly_ok hDS
    (sumP_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact j1) (fun r hr => by rw [List.mem_singleton.mp hr]; exact j2) (hσ.u i hi))
    (by rw [hrw]; exact c1) (by rw [hrw]; exact c2) (by rw [h.keep.2.2]; exact ct_cov E (by omega) (by omega)) (j1.sub_right hso) (j2.sub_right hso)
    h.c h.q h.rdi h.rdx h.r11) fun s1 h1 => WP.mono (add_ok s1 .rdi (c := 512) (by decide)) fun s2 o2 => ⟨?_, by
      rw [o2.keep.gpr (by decide), h1.keep.gpr (by decide)]⟩)
  exact {
    keep := ((h.keep.trans h1.keep).trans o2.keep).mono (by decide)
    r9 := by rw [o2.keep.gpr (by decide), h1.keep.gpr (by decide), o2.syms, h1.syms]; exact h.r9
    c := h1.c.one o2
    q := fun e he => (One.wd o2 _ e he).trans (h1.q e he)
    rdi := by rw [o2.val, h1.rdi, f2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact congrArg _ (congrArg _ (by omega))
    rdx := by rw [o2.keep.gpr (by decide), h1.rdx, f2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg _ (congrArg _ (by omega))
    r11 := by
      rw [o2.keep.gpr (by decide), h1.r11, f3, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg _ (congrArg _ (by rw [Nat.mul_succ (32 * L.du) i]))
    frame := by
      rw [o2.mem]
      exact h.frame.trans (h1.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, hso⟩)
    done := fun i' hi' => by
      rw [o2.mem]
      by_cases e : i' = i
      · subst e; exact h1.bytes hDS
      · have := (du_le W (i := i') (by omega)).1
        have hl : 32 * L.du * i' + 32 * L.du ≤ 32 * L.du * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        rw [bytesAt_frame h1.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl hl) (by omega) (by omega)) (by omega)]
        exact h.done i' (by omega) }

omit E W in
theorem sumP_add {m : Mem} {p e : Addr} {A B : Poly} (ha : ∀ n < 256, Rep 1 (wordAt m p n) A[n]!)
    (hb : ∀ n < 256, (wordAt m e n).toNat ≤ 4993 ∧ (wordAt m e n).toNat % 3329 = (B[n]!).val) : SumP m p e (VG.Spec.MlKem.add A B) := fun n hn => by
  obtain ⟨a1, a2, a3⟩ := ha n hn
  obtain ⟨b1, b2⟩ := hb n hn
  have b3 := BitVec.toInt_eq_toNat_of_lt (x := wordAt m e n) (by omega)
  rw [SumW, VG.Proof.MlKem.add_get _ _ (by rw [VG.Proof.MlKem.n_eq]; omega), Z.zq_add, ← b2, b3]
  omega

theorem wp_enc : WP isa (encrypt L.k L.du L.dv) s₀ fun s' => gprPreserved s₀ s' ∧ (kpkeEncK L).post s₀ s' := by
  obtain ⟨hct0, hct1, hct2, hk, hdu, hdv, _⟩ := W.ct
  have hDS : DS L.du := hdu.elim .inl fun h => .inr (.inl h)
  have hDV : DS L.dv := .inr (.inr hdv)
  refine WP.seq (WP.mono (mu_start E W) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (r10Loop_ok (by decide) (by decide) (UM L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => mu_step E W hi h) h1) fun s2 h2 => ?_)
  have b2 : EB L s₀ s2 := {
    toBase := h2.toBase
    r8 := h2.r8
    e2 := fun n hn => by
      have h := VG.Proof.MlKem.polyIsW_toNat (r_is E (N := 2 * L.k) (by omega)) hn
      have h' : (wordAt s₀.mem (e2P L s₀) n).toNat = _ := h
      have hl : ((KpkeEnc.rW s₀ (2 * L.k))[n]!).val < 3329 := VG.Proof.MlKem.val_lt _
      have hm := muF_val s₀ hn
      rw [h2.done n hn, ite_eq_left (by omega), VG.Proof.MlKem.add_get _ _ (by rw [VG.Proof.MlKem.n_eq]; omega), zq_add, hm, muW, BitVec.toNat_add, h']
      split <;> (simp only [BitVec.toNat_ofNat]; omega) }
  refine WP.seq (WP.mono (rows_set gCs (by decide) (by decide) h2.r9) fun s2' ⟨u2, k2⟩ => ?_)
  have h2' : EN L s₀ 0 s2' := {
    toEB := b2.same u2 (by decide)
    rdi := by rw [u2.gpr]; exact h2.rdi
    rsi := by rw [u2.gpr]; exact h2.rsi
    rdx := by rw [u2.gpr]; exact h2.rdx
    rcx := by rw [u2.gpr, h2.rcx, Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [u2.gpr, h2.r11, fQ, Nat.mul_zero, add_ofNat_zero]
    c := k2
    fac := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (EN L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => en_step E W hi h) h2') fun s3 h3 => ?_)
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (sRows_ok h3.r9) fun s4 ⟨u4, c4⟩ => ?_))
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r10 (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s4 .r10 .rcx) fun s5 o5 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s5 .rax .rdi) fun s6 o6 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .r11)] : List Instr))).mpr (WP.mono (mov_ok s6 .rdi .r11) fun s7 o7 =>
    WP.mono (mov_ok s7 .r11 .rax) fun s8 o8 => ?_)))
  have c8 : Consts rCs s8 := (((c4.one o5).one o6).one o7).one o8
  have h8 : ES L s₀ 0 s8 := {
    toEB := ((((h3.toEB.same u4 (by decide)).one o5 (by decide) (by decide) (by decide)).one o6 (by decide) (by decide) (by decide)).one o7 (by decide)
      (by decide) (by decide)).one o8 (by decide) (by decide) (by decide)
    rdi := by rw [o8.keep.gpr (by decide), o7.val, o6.keep.gpr (by decide), o5.keep.gpr (by decide), u4.gpr]; exact h3.r11
    r11 := by rw [o8.val, o7.keep.gpr (by decide), o6.val, o5.keep.gpr (by decide), u4.gpr]; exact h3.rdi
    fac := by rw [o8.mem, o7.mem, o6.mem, o5.mem, u4.mem]; exact h3.fac
    c := c8.mono (by decide)
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (eRow12_ok E W h8 c8 ?_) fun s9 r9 => ?_)
  · rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), u4.gpr]; exact h3.rdx
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdi (.imm 1024)] : List Instr))).mpr
    (WP.mono (add_ok s9 .rdi (c := 1024) (by decide)) fun s10 o10 => WP.mono (mov_ok s10 .rdx .r10) fun s11 o11 => ?_))
  have h11 : ER L s₀ 0 s11 := {
    toES := (es_end E W (by omega) h8 r9 o10).one o11 (by decide)
    rsi := by
      rw [o11.keep.gpr (by decide), o10.keep.gpr (by decide), r9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide),
        o5.keep.gpr (by decide), u4.gpr, h3.rsi, Nat.mul_zero, add_ofNat_zero]
    rdx := by
      rw [o11.val, o10.keep.gpr (by decide), r9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.val, u4.gpr, h3.rcx] }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (ER L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => er_step E W hi h) h11) fun s12 h12 => ?_)
  refine WP.seq (WP.mono (sub_ok s12 .rdi (c := 1024 * (L.k + 1)) (by omega)) fun s13 o13 => ?_)
  have h13 : EV L s₀ 0 s13 := {
    toEB := h12.toEB.one o13 (by decide) (by decide) (by decide)
    rdi := by rw [o13.val, h12.rdi, wQ, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]; rfl
    r11 := by rw [o13.keep.gpr (by decide)]; exact h12.r11
    rdx := by rw [o13.keep.gpr (by decide)]; exact h12.rdx
    done := fun _ h => absurd h (Nat.not_lt_zero _)
    rest := fun i' _ h => by rw [o13.mem]; exact h12.done i' h }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (EV L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => ev_step E W hi h) h13) fun s14 h14 => ?_)
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * L.k)))] : List Instr))).mpr
    (WP.mono (sub_ok s14 .rdi (c := 1024 * L.k) (by omega)) fun s15 o15 => ?_))
  have b15 := h14.toEB.one o15 (by decide) (by decide) (by decide)
  refine WP.mono (cRows_ok hDS b15.r9) fun s16 ⟨u16, k16⟩ => ?_
  have b16 := b15.same u16 (xc_ne _)
  have hσ : EU L s₀ s16 := {
    keep := b16.keep
    frame := b16.frame
    u := fun i hi => by
      rw [u16.mem, o15.mem]
      refine sumP_add (h14.done (i + 1) (by omega)) fun n hn => ?_
      have := r_word E W h14.frame (N := L.k + i) (by omega) hn
      have hl : ((KpkeEnc.rW s₀ (L.k + i))[n]!).val < 3329 := VG.Proof.MlKem.val_lt _
      rw [this]
      exact ⟨by omega, Nat.mod_eq_of_lt hl⟩
    v := by
      rw [u16.mem, o15.mem]
      exact sumP_add (h14.done 0 (by omega)) h14.e2 }
  have h16 : EP' L s₀ s16 0 s16 := {
    keep := hσ.keep
    r9 := b16.r9
    c := k16
    q := b16.q
    rdi := by
      rw [u16.gpr, o15.val, h14.rdi, wQ, show 1024 * (L.k + (L.k + 1)) = 1024 * (L.k + (0 + 1)) + 1024 * L.k by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.add_sub_cancel]
    rdx := by rw [u16.gpr, o15.keep.gpr (by decide)]; exact h14.rdx
    r11 := by rw [u16.gpr, o15.keep.gpr (by decide), h14.r11, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (EP' L s₀ s16) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => eu_step E W hσ hi h) h16) fun s17 h17 => ?_)
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rdi (.imm (BitVec.ofNat 32 (1024 * (L.k + 1))))] : List Instr))).mpr
    (WP.mono (sub_ok s17 .rdi (c := 1024 * (L.k + 1)) (by omega)) fun s18 o18 => ?_))
  refine WP.mono (cRows_ok hDV (by rw [o18.keep.gpr (by decide), o18.syms]; exact h17.r9)) fun s19 ⟨u19, k19⟩ => ?_
  have K : Keep ecRegs s₀ s19 := ⟨fun r hr => by
    rw [u19.gpr, o18.keep.gpr (fun h => hr (by rw [List.mem_singleton.mp h]; decide))]; exact h17.keep.gpr hr, by
      rw [u19.rd, o18.keep.2.1, h17.keep.2.1], by rw [u19.wr, o18.keep.2.2, h17.keep.2.2]⟩
  have hrw : s19.rd ++ s19.wr = s₀.rd ++ s₀.wr := by rw [K.2.1, K.2.2]
  have f19 : Frame [⟨s₀.gpr .rdi, L.ctLen⟩] s16.mem s19.mem := by rw [u19.mem, o18.mem]; exact h17.frame
  have hT : cT L.dv = 32 * L.dv := by rcases hdv with h | h <;> rw [h] <;> rfl
  obtain ⟨c1, c2, j1, j2⟩ := pe_ok E W (i := 0) (N := 2 * L.k) (by omega) (by omega)
  have hso : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (32 * L.du * L.k), cT L.dv⟩ ⟨s₀.gpr .rdi, L.ctLen⟩ := Offset.sub_base _ (by omega)
  refine WP.seq (WP.mono (cPoly_ok hDV
    (sumP_frame f19 (fun r hr => by rw [List.mem_singleton.mp hr]; exact j1) (fun r hr => by rw [List.mem_singleton.mp hr]; exact j2) hσ.v)
    (by rw [hrw]; exact c1) (by rw [hrw]; exact c2) (by rw [K.2.2]; exact ct_cov E (by omega) (by omega)) (j1.sub_right hso) (j2.sub_right hso) k19
    (fun e he => by rw [u19.other _ (xc_ne _) e he, One.wd o18 _ e he]; exact h17.q e he) ?_ ?_ ?_) fun s20 h20 => ?_)
  · rw [u19.gpr, o18.val, h17.rdi, wQ, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]; rfl
  · rw [u19.gpr, o18.keep.gpr (by decide), h17.rdx, ← Nat.two_mul]
  · rw [u19.gpr, o18.keep.gpr (by decide), h17.r11]
  have f20 : Frame [⟨s₀.gpr .rdi, L.ctLen⟩] s16.mem s20.mem :=
    f19.trans (h20.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, hso⟩)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => ((K.trans h20.keep).mono (rs' := ecRegs) (by decide)).gpr ?_, ?_⟩, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (f20.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
      (hσ.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    · rw [List.mem_singleton.mp hr]; exact E.xC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.xS
      · exact E.xR.sub_right (Offset.sub_base _ (by omega))
  · change bytesAt s20.mem _ _ = _
    refine KpkeEnc.ct_eq (fun i hi => ?_) ?_
    · obtain ⟨d1, _, _⟩ := du_le W hi
      rw [bytesAt_frame h20.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl d1) (by omega) (by omega)) (by omega), u19.mem, o18.mem,
        h17.done i hi, prods_u hi]
    · rw [prods_v, add_assoc_poly]
      exact h20.bytes hDV

end

end

end VG.Proof.MlKem.X86_64.Y
