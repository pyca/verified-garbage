module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.RowPackZ
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.RowPack
public import VerifiedGarbage.Proof.MlKem.X86_64.Enc512
import VerifiedGarbage.Proof.MlKem.X86_64.S4Zmm
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.RowPackZ
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Avx512
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.RowPack

/-!
# ML-DSA on x86-64: `vg_mldsa_row_pack_avx512`

Every step says where a bit of a register comes from (`zb`): merging
(`sel_ok`), `vpermt2d` (`perm_ok`), the byte shuffle and `vpermw` (`gather_ok`)
and the rotations (`rol_ok`). So bit `P` of the 320 written to `pk` is bit
`P % 10` of the high bits of coefficient `P / 10` (`hi_ok`), and that of the 416
written to `sk` is bit `P % 13` of the field of coefficient `P / 13` (`lo_ok`).
-/

-- separate module: `ML-DSA`'s AVX-512 backend is long, and does not depend on how this function is proven

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Round.RowPackZ

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round.RowPackZ
open VG.Spec.MlDsa (q)
open VG.Impl.MlDsa.X86_64.Round.Avx512 (zconst zsh)
open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zadd)
open VG.Impl.MlKem.X86_64 (at_ rcxLoop)
open VG.Proof.MlKem.X86_64 (Keep ifp ifn add_ofNat_zero)
open VG.Proof.MlKem.X86_64.Z (Same WUpd wp_zop zupd_same lane_bit zdword_word zdword_toNat ternlogE4 rowW)
open VG.Impl.MlDsa.X86_64.Round (qImm)
open VG.Proof.MlKem.X86_64.S4 (ZUpd ZUpd.setZ)

/-! ## The bits of a register -/

/-- Bit `P` of `zmm r`. -/
def zb (s : State) (r : XReg) (P : Nat) : Bool := (s.zlane r (P / 128)).getLsbD (P % 128)

theorem zb_word (s : State) (r : XReg) (P : Nat) : zb s r P = (s.zword r (P / 16)).getLsbD (P % 16) := by
  rw [zb, lane_bit _ _ _ (Nat.mod_lt _ (by decide)), show 8 * (P / 128) + P % 128 / 16 = P / 16 by omega_using [], Nat.mod_mod_of_dvd _ (by decide)]

theorem zb_dword (s : State) (r : XReg) (P : Nat) : zb s r P = (s.zdword r (P / 32)).getLsbD (P % 32) := by
  rw [zb_word, zdword_word, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
    show P / 16 / 2 = P / 32 by omega_using [], show 16 * (P / 16 % 2) + P % 16 = P % 32 by omega_using []]

theorem Same.zb {ds : List XReg} {s s' : State} (h : Same ds s s') {r : XReg} (hr : r ∉ ds) {P : Nat} (hP : P < 512) :
    zb s' r P = RowPackZ.zb s r P := by
  rw [zb_word, zb_word, h.other r hr _ (by omega_using [hP])]

theorem ZUpd.zb {s s' : State} {d : XReg} {v : Nat → BitVec 128} (h : ZUpd s s' d v) {P : Nat} (hP : P < 512) :
    zb s' d P = (v (P / 128)).getLsbD (P % 128) := by
  rw [RowPackZ.zb, h.val _ (by omega_using [hP])]

/-! ## The instructions -/

theorem bit_psrlq (a : BitVec 128) {n g t : Nat} (hn : n < 64) (hg : g < 2) (ht : t + n < 64) :
    (XShiftOp.eval .psrlq a (BitVec.ofNat 8 n)).getLsbD (64 * g + t) = a.getLsbD (64 * g + t + n) := by
  have e : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hn])
  have b : ∀ x : BitVec 128, ∀ t < 64, x.getLsbD (64 * g + t) = (qword x g).getLsbD t := fun x t ht => by
    rw [qword, BitVec.getLsbD_extractLsb', decide_eq_true ht, Bool.true_and]
  rw [b _ _ (by omega_using [ht]), StraightY.qword_psrlq _ (by rw [e]; exact Nat.le_of_lt_succ hn) hg, e, BitVec.getLsbD_ushiftRight, Nat.add_assoc, b _ _ ht,
    Nat.add_comm n]

/-- A shift down of each quadword. -/
theorem srl_ok (s : State) (d x : XReg) {n : Nat} (hn : n < 64) : WP isa (.block [zsh .vpsrlq d x n]) s fun s' => Same [d] s s' ∧
    ∀ P < 512, P % 64 + n < 64 → zb s' d P = zb s x (P + n) := by
  have u : ZUpd s ((ZOp.vshift .vpsrlq d x (BitVec.ofNat 8 n)).exec s) d fun l => XShiftOp.eval .psrlq (s.zlane x l) (BitVec.ofNat 8 n) :=
    ZUpd.setZ s d fun l => XShiftOp.eval .psrlq (s.zlane x l) (BitVec.ofNat 8 n)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨zupd_same u, fun P hP h => ?_⟩⟩
  rw [ZUpd.zb u hP, show P % 128 = 64 * (P % 128 / 64) + P % 64 by omega_using [], bit_psrlq _ hn (by omega_using []) h, zb,
    show (P + n) / 128 = P / 128 by omega_using [h], show (P + n) % 128 = 64 * (P % 128 / 64) + P % 64 + n by omega_using [h]]

/-- Merging. -/
theorem sel_ok (s : State) {x m : XReg} {n : Nat} (hx : x ≠ .xmm1) (hm : m ≠ .xmm1) (hn : n < 64) :
    WP isa (.block (sel x m n)) s fun s' => Same [.xmm1, x] s s' ∧
      ∀ P < 512, P % 64 + n < 64 → zb s' x P = if zb s m P then zb s x P else zb s x (P + n) := by
  rw [show sel x m n = [zsh .vpsrlq .xmm1 x n] ++ [.zop (.vpternlogd x .xmm1 m 0xE4)] from rfl, WP.block_append_iff]
  refine WP.mono (srl_ok s .xmm1 x hn) fun s1 ⟨a1, v1⟩ => ?_
  have u : ZUpd s1 ((ZOp.vpternlogd x .xmm1 m 0xE4).exec s1) x fun l => ternlog (s1.zlane x l) (s1.zlane .xmm1 l) (s1.zlane m l) 0xE4 :=
    ZUpd.setZ s1 x fun l => ternlog (s1.zlane x l) (s1.zlane .xmm1 l) (s1.zlane m l) 0xE4
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨a1.trans (zupd_same u), fun P hP h => ?_⟩⟩
  rw [ZUpd.zb u hP, ternlogE4 _ _ _ _ (Nat.mod_lt _ (by decide))]
  change (if zb s1 m P then zb s1 x P else zb s1 .xmm1 P) = _
  rw [Same.zb a1 (by simpa using hm) hP, Same.zb a1 (by simpa using hx) hP, v1 P hP h]

/-- The even doublewords of two registers. -/
theorem perm_ok (s : State) {d b i : XReg} (hi : ∀ e < 16, s.zdword i e = BitVec.ofNat 32 (2 * e)) :
    WP isa (.block [.zop (.vpermt2d d i b)]) s fun s' => Same [d] s s' ∧
      ∀ P < 512, zb s' d P = if P < 256 then zb s d (64 * (P / 32) + P % 32) else zb s b (64 * (P / 32 - 8) + P % 32) := by
  have u := VG.Proof.MlKem.X86_64.Z.upd_perm s d i b
  refine wp_zop u fun s1 u1 => WP.block_nil ⟨u1.same, fun P hP => ?_⟩
  have e : (s.zdword i (P / 32)).toNat % 32 = 2 * (P / 32) := by
    rw [hi _ (by omega_using [hP]), BitVec.toNat_ofNat]; omega_using [hP]
  rw [zb_word, u1.val _ (by omega_using [hP]), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
    show P / 16 / 2 = P / 32 by omega_using [], show 16 * (P / 16 % 2) + P % 16 = P % 32 by omega_using [], State.perm2Dword]
  dsimp only
  rw [e]
  by_cases h : P < 256
  · rw [ifp h, ifp (by omega_using [h]), zb_dword, show (64 * (P / 32) + P % 32) / 32 = 2 * (P / 32) by omega_using [],
      show (64 * (P / 32) + P % 32) % 32 = P % 32 by omega_using []]
  · rw [ifn h, ifn (by omega_using [h]), zb_dword, show (64 * (P / 32 - 8) + P % 32) / 32 = 2 * (P / 32) - 16 by omega_using [h],
      show (64 * (P / 32 - 8) + P % 32) % 32 = P % 32 by omega_using []]

/-- `vpermw`. -/
theorem permw_ok (s : State) {d i a : XReg} {f : Nat → Nat} (hi : ∀ w < 32, (s.zword i w).toNat = f w ∧ f w < 32) :
    WP isa (.block [.zop (.vpermw d i a)]) s fun s' => Same [d] s s' ∧ ∀ P < 512, zb s' d P = zb s a (16 * f (P / 16) + P % 16) := by
  refine wp_zop (VG.Proof.MlKem.X86_64.Z.upd_permw s d i a) fun s1 u1 => WP.block_nil ⟨u1.same, fun P hP => ?_⟩
  obtain ⟨h1, h2⟩ := hi (P / 16) (by omega_using [hP])
  rw [zb_word, u1.val _ (by omega_using [hP]), h1, Nat.mod_eq_of_lt h2, zb_word, show (16 * f (P / 16) + P % 16) / 16 = f (P / 16) by omega_using [],
    show (16 * f (P / 16) + P % 16) % 16 = P % 16 by omega_using []]

theorem bit_qword (s : State) (r : XReg) {j t : Nat} (ht : t < 64) : (s.zqword r j).getLsbD t = zb s r (64 * j + t) := by
  rw [State.zqword, qword, BitVec.getLsbD_extractLsb', decide_eq_true ht, Bool.true_and, zb, show (64 * j + t) / 128 = j / 2 by omega_using [ht],
    show (64 * j + t) % 128 = 64 * (j % 2) + t by omega_using [ht]]

/-- The rotations. -/
theorem rol_ok (s : State) {d a c : XReg} (hc : ∀ j < 8, s.zqword c j = BitVec.ofNat 64 (rot j)) :
    WP isa (.block [.zop (.vprolvq d a c)]) s fun s' => Same [d] s s' ∧
      ∀ j < 8, ∀ t < 52, zb s' d (64 * j + rot j + t) = zb s a (64 * j + t) := by
  have u : ZUpd s ((ZOp.vprolvq d a c).exec s) d fun i => s.rolvQword a c (2 * i + 1) ++ s.rolvQword a c (2 * i) :=
    ZUpd.setZ s d fun i => s.rolvQword a c (2 * i + 1) ++ s.rolvQword a c (2 * i)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨zupd_same u, fun j hj t ht => ?_⟩⟩
  have hr : rot j ≤ 12 := (by decide : ∀ j < 8, rot j ≤ 12) j hj
  have key : (s.rolvQword a c j).getLsbD (rot j + t) = zb s a (64 * j + t) := by
    rw [State.rolvQword, hc j hj, show (BitVec.ofNat 64 (rot j)).toNat % 64 = rot j by rw [BitVec.toNat_ofNat]; omega_using [hr],
      BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt (by omega_using [hr]), ifn (by omega_using []), decide_eq_true (by omega_using [hr, ht]), Bool.true_and,
      Nat.add_sub_cancel_left, bit_qword _ _ (by omega_using [ht])]
  rw [ZUpd.zb u (by omega_using [hj, hr, ht]), show (64 * j + rot j + t) / 128 = j / 2 by omega_using [hr, ht], BitVec.getLsbD_append]
  by_cases h : j % 2 = 0
  · rw [ifp (by omega_using [h, hr, ht]), show 2 * (j / 2) = j by omega_using [h], show (64 * j + rot j + t) % 128 = rot j + t by omega_using [h, hr, ht], key]
  · rw [ifn (by omega_using [h, hr, ht]), show 2 * (j / 2) + 1 = j by omega_using [h],
      show (64 * j + rot j + t) % 128 - 64 = rot j + t by omega_using [h, hr, ht], key]

theorem ternlog1B (a b c : BitVec 128) (j : Nat) (hj : j < 128) :
    (ternlog a b c 0x1B).getLsbD j = !(if c.getLsbD j then a.getLsbD j else b.getLsbD j) := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0x1B : BitVec 8).getLsbD 0 = true from rfl,
    show (0x1B : BitVec 8).getLsbD 1 = true from rfl, show (0x1B : BitVec 8).getLsbD 2 = false from rfl, show (0x1B : BitVec 8).getLsbD 3 = true from rfl,
    show (0x1B : BitVec 8).getLsbD 4 = true from rfl, show (0x1B : BitVec 8).getLsbD 5 = false from rfl, show (0x1B : BitVec 8).getLsbD 6 = false from rfl,
    show (0x1B : BitVec 8).getLsbD 7 = false from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj,
    decide_true, Bool.true_and]
  generalize a.getLsbD j = x; generalize b.getLsbD j = y; generalize c.getLsbD j = z
  revert x y z; decide

/-- The bits of one register or of the other, inverted. -/
theorem pick_ok (s : State) (d b m : XReg) : WP isa (.block [.zop (.vpternlogd d b m 0x1B)]) s fun s' => Same [d] s s' ∧
    ∀ P < 512, zb s' d P = !(if zb s m P then zb s d P else zb s b P) := by
  have u : ZUpd s ((ZOp.vpternlogd d b m 0x1B).exec s) d fun l => ternlog (s.zlane d l) (s.zlane b l) (s.zlane m l) 0x1B :=
    ZUpd.setZ s d fun l => ternlog (s.zlane d l) (s.zlane b l) (s.zlane m l) 0x1B
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨zupd_same u, fun P hP => ?_⟩⟩
  rw [ZUpd.zb u hP, ternlog1B _ _ _ _ (Nat.mod_lt _ (by decide))]; rfl

/-! ## The table -/

/-- Lane `l` of row `k`. -/
abbrev tl (k l : Nat) : BitVec 128 := tab.getD (8 * k + (2 * l + 1)) 0 ++ tab.getD (8 * k + 2 * l) 0

theorem trow_ok {s : State} {r : XReg} {k : Nat} (hk : k < 9) (hb : s.gpr .r11 = s.syms tbl) :
    WP isa (.block [trow r k]) s fun s' => Same [r] s s' ∧ ∀ l < 4, s'.zlane r l = tl k l := by
  have hn : (s.ea (at_ .r11 (64 * k)) - s.gpr (at_ .r11 (64 * k)).base).toNat = 64 * k := by
    rw [VG.Proof.MlKem.X86_64.ea_at, show (at_ .r11 (64 * k)).base = .r11 from rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  have u := ZUpd.setZ s r fun l => tab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ tab.getD (64 * k / 8 + 2 * l) 0
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [trow, exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [show tab.length = 72 from by decide]; omega_using [hk]⟩], WP.block_nil ⟨zupd_same u, fun l hl => ?_⟩⟩
  rw [u.val l hl, show 64 * k / 8 = 8 * k by omega_using []]

/-- What the rows hold. -/
theorem rows_ok : (∀ e < 16, dword (tl 0 (e / 4)) (e % 4) = BitVec.ofNat 32 (2 * e)) ∧
    (∀ P < 512, (tl 1 (P / 128)).getLsbD (P % 128) = decide (P % 64 < 20)) ∧
    (∀ e < 32, word (tl 2 (e / 8)) (e % 8) = rowW 122 e) ∧ (∀ e < 32, word (tl 3 (e / 8)) (e % 8) = rowW 123 e) ∧
    (∀ P < 512, (tl 4 (P / 128)).getLsbD (P % 128) = decide (P % 64 < 26)) ∧
    (∀ j < 8, qword (tl 5 (j / 2)) (j % 2) = BitVec.ofNat 64 (rot j)) ∧
    (∀ e < 32, (word (tl 6 (e / 8)) (e % 8)).toNat = src 0 e ∧ src 0 e < 32) ∧
    (∀ e < 32, (word (tl 7 (e / 8)) (e % 8)).toNat = src 1 e ∧ src 1 e < 32) ∧
    ∀ P < 512, (tl 8 (P / 128)).getLsbD (P % 128) = decide (P / 52 % 2 = 0) := by decide +kernel

/-- The constants. -/
structure KS (s : State) : Prop where
  r11 : s.gpr .r11 = s.syms tbl
  rax : s.gpr .rax = BitVec.ofNat 64 (2 ^ 40 - 1)
  r8 : s.gpr .r8 = BitVec.ofNat 64 (2 ^ 52 - 1)
  c15 : ∀ e < 16, s.zdword .xmm15 e = qImm
  c14 : ∀ e < 16, s.zdword .xmm14 e = 4095
  c12 : ∀ e < 16, s.zdword .xmm12 e = 1023
  c7 : ∀ e < 16, s.zdword .xmm7 e = 8191
  c13 : ∀ e < 16, s.zdword .xmm13 e = BitVec.ofNat 32 (2 * e)
  c9 : ∀ P < 512, zb s .xmm9 P = decide (P % 64 < 20)
  c8 : ∀ P < 512, zb s .xmm8 P = decide (P % 64 < 26)
  c10 : ∀ e < 32, s.zword .xmm10 e = rowW 122 e
  c11 : ∀ e < 32, s.zword .xmm11 e = rowW 123 e

theorem zdword_same {ds : List XReg} {s s' : State} (h : Same ds s s') {r : XReg} (hr : r ∉ ds) {e : Nat} (he : e < 16) :
    s'.zdword r e = s.zdword r e := by
  apply BitVec.eq_of_toNat_eq
  rw [zdword_toNat, zdword_toNat, h.other r hr _ (by omega_using [he]), h.other r hr _ (by omega_using [he])]

/-- What the code writes. -/
abbrev wk : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4]

theorem KS.same {s s' : State} (h : KS s) (k : Same wk s s') : KS s' where
  r11 := by rw [k.gpr, k.syms]; exact h.r11
  rax := by rw [k.gpr]; exact h.rax
  r8 := by rw [k.gpr]; exact h.r8
  c15 := fun e he => by rw [zdword_same k (by decide) he]; exact h.c15 e he
  c14 := fun e he => by rw [zdword_same k (by decide) he]; exact h.c14 e he
  c12 := fun e he => by rw [zdword_same k (by decide) he]; exact h.c12 e he
  c7 := fun e he => by rw [zdword_same k (by decide) he]; exact h.c7 e he
  c13 := fun e he => by rw [zdword_same k (by decide) he]; exact h.c13 e he
  c9 := fun P hP => by rw [Same.zb k (by decide) hP]; exact h.c9 P hP
  c8 := fun P hP => by rw [Same.zb k (by decide) hP]; exact h.c8 P hP
  c10 := fun e he => by rw [k.other _ (by decide) e he]; exact h.c10 e he
  c11 := fun e he => by rw [k.other _ (by decide) e he]; exact h.c11 e he

/-- A constant that masks the low bits of each doubleword. -/
theorem mask_bit {s : State} {r : XReg} {w : Nat} (h : ∀ e < 16, s.zdword r e = BitVec.ofNat 32 (2 ^ w - 1)) {P : Nat} (hP : P < 512) :
    zb s r P = decide (P % 32 < w) := by
  have p : P % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [zb_dword, h _ (by omega_using [hP]), BitVec.getLsbD_ofNat, decide_eq_true p, Bool.true_and, Nat.testBit_two_pow_sub_one]

/-! ## The fields -/

/-- Fields of `w` bits from bit `b` of `U`, those of `k` coefficients in the low bits of each group of `M` bits. -/
abbrev fld (U : Nat → BitVec 32) (w b k M P : Nat) : Bool := (U (k * (P / M) + P % M / w)).getLsbD (b + P % M % w)

theorem bit_eq (U : Nat → BitVec 32) {c c' i i' : Nat} (hc : c = c') (hi : i = i') : (U c).getLsbD i = (U c').getLsbD i' := by rw [hc, hi]

/-- The coefficients' doublewords. -/
theorem u_bit {s : State} {r : XReg} {U : Nat → BitVec 32} (h : ∀ e < 16, s.zdword r e = U e) {P c i : Nat} (hP : P < 512) (hc : P / 32 = c)
    (hi : P % 32 = i) : zb s r P = (U c).getLsbD i := by rw [zb_dword, h _ (by omega_using [hP]), hc, hi]

theorem hi1_ok {s : State} (hk : KS s) {d x : XReg} (hd : (d, x) = (.xmm0, .xmm3) ∨ (d, x) = (.xmm2, .xmm4)) {U : Nat → BitVec 32}
    (hx : ∀ e < 16, s.zdword x e = U e) :
    WP isa (.block ([zsh .vpsrlq d x 13] ++ sel d .xmm12 22)) s fun s' => Same [.xmm1, d] s s' ∧
      ∀ P < 512, P % 64 < 20 → zb s' d P = fld U 10 13 2 64 P := by
  have hd' : d ≠ .xmm1 ∧ .xmm12 ∉ [d] := by
    simp only [Prod.mk.injEq] at hd; rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  rw [WP.block_append_iff]
  refine WP.mono (srl_ok s d x (by decide)) fun s1 ⟨a1, v1⟩ => WP.mono (sel_ok s1 hd'.1 (by decide) (by decide)) fun s2 ⟨a2, v2⟩ =>
    ⟨(a1.trans a2).mono (by simp), fun P hP h => ?_⟩
  rw [v2 P hP (by omega_using [h]), Same.zb a1 hd'.2 hP, mask_bit (w := 10) hk.c12 hP]
  by_cases c : P % 32 < 10
  · rw [decide_eq_true c, ifp rfl, v1 _ hP (by omega_using [h])]
    exact u_bit hx (by omega_using [hP, h]) (by omega_using [hP, h, c]) (by omega_using [hP, h, c])
  · rw [decide_eq_false c, ifn (by decide), v1 _ (by omega_using [hP, h]) (by omega_using [h])]
    exact u_bit hx (by omega_using [hP, h]) (by omega_using [hP, h, c]) (by omega_using [hP, h, c])

theorem lo1_ok {s : State} (hk : KS s) {x : XReg} (hd : x = .xmm3 ∨ x = .xmm4) {U : Nat → BitVec 32} (hx : ∀ e < 16, s.zdword x e = U e) :
    WP isa (.block (sel x .xmm7 19)) s fun s' => Same [.xmm1, x] s s' ∧ ∀ P < 512, P % 64 < 26 → zb s' x P = fld U 13 0 2 64 P := by
  refine WP.mono (sel_ok s (by rcases hd with rfl | rfl <;> decide) (by decide) (by decide)) fun s2 ⟨a2, v2⟩ => ⟨a2, fun P hP h => ?_⟩
  rw [v2 P hP (by omega_using [h]), mask_bit (w := 13) hk.c7 hP]
  by_cases c : P % 32 < 13
  · rw [decide_eq_true c, ifp rfl]
    exact u_bit hx hP (by omega_using [hP, h, c]) (by omega_using [hP, h, c])
  · rw [decide_eq_false c, ifn (by decide)]
    exact u_bit hx (by omega_using [hP, h]) (by omega_using [hP, h, c]) (by omega_using [hP, h, c])

/-- The fields of two registers together, then those of each quadword. -/
theorem join_ok {s : State} (hk : KS s) {d b m : XReg} {w o n : Nat} (hw : (d, b, m, w, n) = (.xmm0, .xmm2, .xmm9, 10, 12) ∨ (d, b, m, w, n) = (.xmm3, .xmm4, .xmm8, 13, 6))
    {U : Nat → BitVec 32} (hd : ∀ P < 512, P % 64 < 2 * w → zb s d P = fld U w o 2 64 P)
    (hb : ∀ P < 512, P % 64 < 2 * w → zb s b P = fld (fun e => U (16 + e)) w o 2 64 P) :
    WP isa (.block (([.zop (.vpermt2d d .xmm13 b)] : List Instr) ++ sel d m n)) s fun s' => Same [.xmm1, d] s s' ∧
      ∀ P < 512, P % 64 < 4 * w → zb s' d P = fld U w o 4 64 P := by
  have hm : d ≠ .xmm1 ∧ m ≠ .xmm1 ∧ m ∉ [d] ∧ n < 64 ∧ (∀ P < 512, zb s m P = decide (P % 64 < 2 * w)) ∧ (w = 10 ∧ n = 12 ∨ w = 13 ∧ n = 6) := by
    simp only [Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, by decide, hk.c9, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, by decide, by decide, hk.c8, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
  rw [WP.block_append_iff]
  refine WP.mono (perm_ok s hk.c13) fun s1 ⟨a1, v1⟩ => WP.mono (sel_ok s1 h1 h2 h4) fun s2 ⟨a2, v2⟩ =>
    ⟨(a1.trans a2).mono (by simp), fun P hP h => ?_⟩
  have z : ∀ P < 512, P % 32 < 2 * w → zb s1 d P = fld U w o 2 32 P := fun P hP h => by
    rw [v1 P hP]
    split
    · rename_i c
      rw [hd _ (by omega_using [c]) (by omega_using [h]), fld, show (64 * (P / 32) + P % 32) / 64 = P / 32 by omega_using [],
        show (64 * (P / 32) + P % 32) % 64 = P % 32 by omega_using []]
    · rename_i c
      rw [hb _ (by omega_using [c, hP]) (by omega_using [h]), fld, show (64 * (P / 32 - 8) + P % 32) / 64 = P / 32 - 8 by omega_using [],
        show (64 * (P / 32 - 8) + P % 32) % 64 = P % 32 by omega_using []]
      exact bit_eq U (by omega_using [c]) rfl
  rw [v2 P hP (by rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [h]), Same.zb a1 h3 hP, h5 P hP]
  by_cases c : P % 64 < 2 * w
  · rw [decide_eq_true c, ifp rfl, z P hP (by rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [c])]
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact bit_eq U (by omega_using [c]) (congrArg (o + ·) (by omega_using [c]))
  · rw [decide_eq_false c, ifn (by decide), z _ (by rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [hP, h]) (by rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [c, h])]
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact bit_eq U (by omega_using [c, h]) (congrArg (o + ·) (by omega_using [c, h]))

/-- The high bits of 32 coefficients. -/
theorem hi_ok {s : State} (hk : KS s) {U : Nat → BitVec 32} (h3 : ∀ e < 16, s.zdword .xmm3 e = U e) (h4 : ∀ e < 16, s.zdword .xmm4 e = U (16 + e)) :
    WP isa (.block hi) s fun s' => Same [.xmm0, .xmm1, .xmm2] s s' ∧ ∀ P < 320, zb s' .xmm1 P = (U (P / 10)).getLsbD (13 + P % 10) := by
  rw [hi, WP.block_append_iff]
  refine WP.mono (hi1_ok hk (.inl rfl) h3) fun s1 ⟨a1, v1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (hi1_ok (hk.same (a1.mono (by decide))) (.inr rfl) (U := fun e => U (16 + e)) fun e he => by
    rw [zdword_same a1 (by decide) he, h4 e he]) fun s2 ⟨a2, v2⟩ => ?_
  have k2 := hk.same ((a1.trans a2).mono (by decide))
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (join_ok k2 (.inl rfl) (fun P hP h => by rw [Same.zb a2 (by decide) hP]; exact v1 P hP h) v2) fun s3 ⟨a3, v3⟩ => ?_
  have k3 := k2.same (a3.mono (by decide))
  refine WP.mono (VG.Proof.MlKem.X86_64.Z.gather_ok (y := .xmm1) VG.Proof.MlKem.X86_64.Z.gr_rows.1 (by decide) (by decide) (by decide) k3.c10 k3.c11)
    fun s4 ⟨a4, v4⟩ => ⟨(((a1.trans a2).trans a3).trans a4).mono (by decide), fun P hP => ?_⟩
  have g := v4 (P / 80) (by omega_using [hP]) (P % 80 / 8) (by omega_using []) (P % 8) (by omega_using [])
  rw [zb_word, show P / 16 = 5 * (P / 80) + P % 80 / 8 / 2 by omega_using [], show P % 16 = 8 * (P % 80 / 8 % 2) + P % 8 by omega_using [], g]
  have r := v3 (64 * (P / 40) + P % 40) (by omega_using [hP]) (by omega_using [])
  rw [zb, show (64 * (P / 40) + P % 40) / 128 = P / 80 by omega_using [],
    show (64 * (P / 40) + P % 40) % 128 = 8 * (P % 80 / 8 / 5 * 8 + P % 80 / 8 % 5) + P % 8 by omega_using []] at r
  rw [r]
  exact bit_eq U (by omega_using []) (congrArg (13 + ·) (by omega_using []))

/-- Where bit `P` of the output comes from. -/
theorem src_ok : ∀ P < 416, 16 * src (P / 52 % 2) (P / 16) + P % 16 = 64 * (P / 52) + rot (P / 52) + P % 52 := by decide +kernel

/-- The fields of the low bits of 32 coefficients. -/
theorem lo_ok {s : State} (hk : KS s) {U : Nat → BitVec 32} (h3 : ∀ e < 16, s.zdword .xmm3 e = U e) (h4 : ∀ e < 16, s.zdword .xmm4 e = U (16 + e)) :
    WP isa (.block lo) s fun s' => Same wk s s' ∧ ∀ P < 416, zb s' .xmm0 P = !(U (P / 13)).getLsbD (P % 13) := by
  rw [lo, WP.block_append_iff]
  refine WP.mono (lo1_ok hk (.inl rfl) h3) fun s1 ⟨a1, v1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (lo1_ok (hk.same (a1.mono (by decide))) (.inr rfl) (U := fun e => U (16 + e)) fun e he => by
    rw [zdword_same a1 (by decide) he, h4 e he]) fun s2 ⟨a2, v2⟩ => ?_
  have k2 := hk.same ((a1.trans a2).mono (by decide))
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (join_ok k2 (.inr rfl) (fun P hP h => by rw [Same.zb a2 (by decide) hP]; exact v1 P hP h) v2) fun s3 ⟨a3, v3⟩ => ?_
  have k3 := k2.same (a3.mono (by decide))
  obtain ⟨_, _, _, _, _, r5, r6, r7, r8⟩ := rows_ok
  rw [show ∀ a b c d e f g h : Instr, [a, b] ++ [c, d, e, f, g, h] = [a] ++ ([b] ++ ([c] ++ ([d] ++ ([e] ++ ([f] ++ ([g] ++ [h])))))) from
    fun _ _ _ _ _ _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) k3.r11) fun s4 ⟨a4, v4⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (rol_ok s4 fun j hj => by rw [State.zqword, v4 _ (by omega_using [hj]), r5 j hj]) fun s5 ⟨a5, v5⟩ => ?_
  have k5 := k3.same ((a4.trans a5).mono (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) k5.r11) fun s6 ⟨a6, v6⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (permw_ok s6 (f := src 0) fun w hw => by rw [State.zword, v6 _ (by omega_using [hw])]; exact r6 w hw) fun s7 ⟨a7, v7⟩ => ?_
  have k7 := k5.same ((a6.trans a7).mono (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) k7.r11) fun s8 ⟨a8, v8⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (permw_ok s8 (f := src 1) fun w hw => by rw [State.zword, v8 _ (by omega_using [hw])]; exact r7 w hw) fun s9 ⟨a9, v9⟩ => ?_
  have k9 := k7.same ((a8.trans a9).mono (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) k9.r11) fun s10 ⟨a10, v10⟩ => WP.mono (pick_ok s10 .xmm0 .xmm1 .xmm2) fun s11 ⟨a11, v11⟩ =>
    ⟨(((((((((a1.trans a2).trans a3).trans a4).trans a5).trans a6).trans a7).trans a8).trans a9).trans (a10.trans a11)).mono (by decide), fun P hP => ?_⟩
  have hP' : P < 512 := by omega_using [hP]
  have hs := src_ok P hP
  have hr : rot (P / 52) ≤ 12 := (by decide : ∀ j < 8, rot j ≤ 12) _ (by omega_using [hP])
  have fin : zb s5 .xmm3 (64 * (P / 52) + rot (P / 52) + P % 52) = (U (P / 13)).getLsbD (P % 13) := by
    rw [v5 _ (by omega_using [hP]) _ (Nat.mod_lt _ (by decide)), Same.zb a4 (by decide) (by omega_using [hP]), v3 _ (by omega_using [hP]) (by omega_using [])]
    exact bit_eq U (by omega_using []) (by omega_using [])
  have m8 : zb s10 .xmm2 P = decide (P / 52 % 2 = 0) := by rw [zb, v10 _ (by omega_using [hP])]; exact r8 P hP'
  rw [v11 P hP', m8, Same.zb (a8.trans (a9.trans a10)) (by decide) hP',
    Same.zb a10 (by decide) hP', v7 P hP', v9 P hP']
  refine congrArg (!·) ?_
  by_cases c : P / 52 % 2 = 0
  · rw [decide_eq_true c, ifp rfl, ← fin, ← hs, c, Same.zb a6 (by decide)]
    rw [← c, hs]; omega_using [hP, hr]
  · have c1 : P / 52 % 2 = 1 := by omega_using [c]
    rw [decide_eq_false c, ifn (by decide), ← fin, ← hs, c1, Same.zb (a6.trans (a7.trans a8)) (by decide)]
    rw [← c1, hs]; omega_using [hP, hr]

/-! ## The coefficients -/

open VG.Proof.MlDsa.Arith (coeffAddr coeffAddr_add)
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlDsa.X86_64.Round.Avx512 (eval eval_ok ops dsts minD zconst_ok)
open VG.Proof.MlDsa.X86_64.Round.RowPack (uF hiF loF sv Env outB hiO loO hiF_lt loF_lt two_step W)

theorem same_z {ds : List XReg} {s s' : State} (h : VG.Proof.MlDsa.X86_64.Arith.Avx512.Same ds s s') : Same ds s s' :=
  ⟨fun r hr e he => by rw [zdword_word, zdword_word, h.other r hr _ (by omega_using [he])], h.gpr, h.mem, h.rd, h.wr, h.syms⟩

theorem red_ok {a b : BitVec 32} (ha : a.toNat < q) (hb : b.toNat < q) :
    (minD (a + b) (a + b - qImm) + 4095).toNat = uF (a.toNat + b.toNat) := by
  rw [show q = 8380417 from rfl] at ha hb
  have s : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add]; omega_using [ha, hb]
  have t : (a + b - qImm).toNat = if a.toNat + b.toNat < 8380417 then a.toNat + b.toNat + 4286586879 else a.toNat + b.toNat - 8380417 := by
    rw [BitVec.toNat_sub, s, show qImm.toNat = 8380417 from rfl]; simp only [Nat.reducePow, Nat.reduceSub]; split <;> rename_i c <;> omega_using [ha, hb, c]
  have m : (minD (a + b) (a + b - qImm)).toNat = (a.toNat + b.toNat) % 8380417 := by
    rw [minD, BitVec.ult, s, t]
    by_cases c : a.toNat + b.toNat < 8380417
    · rw [ifp c, decide_eq_true (by omega_using [c]), ifp rfl, s, Nat.mod_eq_of_lt c]
    · rw [ifn c, decide_eq_false (by omega_using [c]), ifn (by decide), t, ifn c]; omega_using [ha, hb, c]
  rw [BitVec.toNat_add, m, uF, show q = 8380417 from rfl, show (4095 : BitVec 32).toNat = 4095 from rfl]
  omega_using []

/-- What the code needs of memory. -/
structure In (m : Mem) (T S : Addr) (i : Nat) (s : State) : Prop where
  mem : s.mem = m
  rdi : s.gpr .rdi = coeffAddr T (32 * i)
  rsi : s.gpr .rsi = coeffAddr S (32 * i)
  pt : Arith.pR T ∈ s.rd ++ s.wr
  ps : Arith.pR S ∈ s.rd ++ s.wr
  ct : ∀ c < 256, (coeffAt m T c).toNat < q
  cs : ∀ c < 256, (coeffAt m S c).toNat < q

/-- The arithmetic of `uOf`. -/
def redI (d : XReg) : List Instr :=
  [Impl.MlDsa.X86_64.Arith.Avx512.zb .vpaddd d d .xmm0, Impl.MlDsa.X86_64.Arith.Avx512.zb .vpsubd .xmm0 d .xmm15,
    Impl.MlDsa.X86_64.Arith.Avx512.zb .vpminud d d .xmm0, Impl.MlDsa.X86_64.Arith.Avx512.zb .vpaddd d d .xmm14]

theorem uOf_ok {m : Mem} {T S : Addr} {i k : Nat} {s : State} (h : In m T S i s) (hc : KS s) (hi : i < 8) {d : XReg} (hd : (d, k) = (.xmm3, 0) ∨ (d, k) = (.xmm4, 1)) :
    WP isa (.block (uOf d k)) s fun s' => Same [.xmm0, d] s s' ∧ ∀ e < 16, (s'.zdword d e).toNat = uF (sv m T S (32 * i + (16 * k + e))) := by
  have hk : k < 2 := by simp only [Prod.mk.injEq] at hd; omega_using [hd]
  have ea : ∀ (s' : State) (r : Reg) (P : Addr), s'.gpr r = coeffAddr P (32 * i) → s'.ea (at_ r (64 * k)) = coeffAddr P (16 * (2 * i + k)) := fun s' r P e => by
    rw [VG.Proof.MlKem.X86_64.ea_at, e, show 64 * k = 4 * (16 * k) by omega_using [], coeffAddr_add]; exact congrArg _ (by omega_using [])
  have hd0 : .xmm0 ∉ [d] ∧ .xmm14 ∉ [d, .xmm0] ∧ .xmm15 ∉ [d, .xmm0] ∧ d ∉ [XReg.xmm0] := by
    simp only [Prod.mk.injEq] at hd; rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  rw [show uOf d k = [.vmovdqu32Load d (at_ .rdi (64 * k))] ++ ([.vmovdqu32Load .xmm0 (at_ .rsi (64 * k))] ++
    redI d) from rfl, WP.block_append_iff]
  refine WP.mono (VG.Proof.MlDsa.X86_64.Arith.Avx512.zload_ok (p := T) (j := 2 * i + k) (by omega_using [hi, hk]) (ea s _ _ h.rdi) h.pt) fun s1 u1 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.MlDsa.X86_64.Arith.Avx512.zload_ok (p := S) (j := 2 * i + k) (by omega_using [hi, hk]) (ea s1 _ _ (by rw [u1.gpr]; exact h.rsi))
    (by rw [u1.rd, u1.wr]; exact h.ps)) fun s2 u2 => ?_
  have a12 := (same_z u1.same).trans (same_z u2.same)
  have hop : ops (redI d) = true ∧
      dsts (redI d) = [d, .xmm0, d, d] ∧
      ∀ x, VG.Proof.MlDsa.X86_64.Round.Avx512.eval (redI d) x d =
        minD (x d + x .xmm0) (x d + x .xmm0 - x .xmm15) + x .xmm14 := by
    simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by decide, by decide, fun _ => rfl⟩
  refine WP.mono (eval_ok hop.1 s2) fun s3 ⟨a3, v3⟩ => ⟨?_, fun e he => ?_⟩
  · rw [hop.2.1] at a3
    exact (a12.trans (same_z a3)).mono (by simp)
  · have hx : 16 * (2 * i + k) + e = 32 * i + (16 * k + e) := by omega_using []
    rw [v3 e he, hop.2.2, u2.val e he, (same_z u2.same |> fun a => zdword_same a hd0.2.2.2 he), u1.val e he, u1.mem, h.mem, hx,
      zdword_same a12 (by simpa [or_comm] using hd0.2.2.1) he, zdword_same a12 (by simpa [or_comm] using hd0.2.1) he, hc.c15 e he, hc.c14 e he]
    exact red_ok (h.ct _ (by omega_using [hi, hk, he])) (h.cs _ (by omega_using [hi, hk, he]))

/-! ## The bytes -/

theorem nE_bit {w : Nat} {E : Nat → Nat} (h : ∀ c < 8, E c < 2 ^ w) {P : Nat} (hw : 0 < w) (hP : P < 8 * w) :
    (W1.nE w E).testBit P = (E (P / w)).testBit (P % w) := by
  have a : ∀ {x N Q : Nat}, x < 2 ^ w → (x + 2 ^ w * N).testBit Q = if Q < w then x.testBit Q else N.testBit (Q - w) := fun hx => by
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx]
  have hr := Nat.mod_lt P hw
  have hc : P / w < 8 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hP)
  have hs := Nat.div_add_mod P w
  revert hr hc hs
  generalize P / w = c; generalize P % w = r
  intro hr hc hs
  subst hs
  have l : ∀ k, w * (k + 1) + r - w = w * k + r := fun k => by rw [Nat.mul_succ]; omega_using []
  have g : ∀ k, ¬ w * (k + 1) + r < w := fun k => by rw [Nat.mul_succ]; omega_using []
  have z : w * 0 + r < w := by rw [Nat.mul_zero, Nat.zero_add]; exact hr
  have zr : w * 0 + r = r := by rw [Nat.mul_zero, Nat.zero_add]
  unfold W1.nE
  match c, hc with
  | 0, _ => rw [a (h 0 (by decide)), ifp z, zr]
  | 1, _ => rw [a (h 0 (by decide)), ifn (g 0), l 0, a (h 1 (by decide)), ifp z, zr]
  | 2, _ => rw [a (h 0 (by decide)), ifn (g 1), l 1, a (h 1 (by decide)), ifn (g 0), l 0, a (h 2 (by decide)), ifp z, zr]
  | 3, _ => rw [a (h 0 (by decide)), ifn (g 2), l 2, a (h 1 (by decide)), ifn (g 1), l 1, a (h 2 (by decide)), ifn (g 0), l 0, a (h 3 (by decide)), ifp z, zr]
  | 4, _ => rw [a (h 0 (by decide)), ifn (g 3), l 3, a (h 1 (by decide)), ifn (g 2), l 2, a (h 2 (by decide)), ifn (g 1), l 1, a (h 3 (by decide)), ifn (g 0), l 0,
      a (h 4 (by decide)), ifp z, zr]
  | 5, _ => rw [a (h 0 (by decide)), ifn (g 4), l 4, a (h 1 (by decide)), ifn (g 3), l 3, a (h 2 (by decide)), ifn (g 2), l 2, a (h 3 (by decide)), ifn (g 1), l 1,
      a (h 4 (by decide)), ifn (g 0), l 0, a (h 5 (by decide)), ifp z, zr]
  | 6, _ => rw [a (h 0 (by decide)), ifn (g 5), l 5, a (h 1 (by decide)), ifn (g 4), l 4, a (h 2 (by decide)), ifn (g 3), l 3, a (h 3 (by decide)), ifn (g 2), l 2,
      a (h 4 (by decide)), ifn (g 1), l 1, a (h 5 (by decide)), ifn (g 0), l 0, a (h 6 (by decide)), ifp z, zr]
  | 7, _ => rw [a (h 0 (by decide)), ifn (g 6), l 6, a (h 1 (by decide)), ifn (g 5), l 5, a (h 2 (by decide)), ifn (g 4), l 4, a (h 3 (by decide)), ifn (g 3), l 3,
      a (h 4 (by decide)), ifn (g 2), l 2, a (h 5 (by decide)), ifn (g 1), l 1, a (h 6 (by decide)), ifn (g 0), l 0, zr]

/-- A bit of the encoding of fields of `w` bits. -/
theorem outB_bit {w : Nat} (hw : W w) {F : Nat → Nat} (h : ∀ c, F c < 2 ^ w) (k : Nat) {b : Nat} (hb : b < 8) :
    (outB w F k).getLsbD b = (F ((8 * k + b) / w)).testBit ((8 * k + b) % w) := by
  have p : 0 < w := by omega_using [hw]
  have hr := Nat.mod_lt k p
  rw [outB, Pack.bytesOf, BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, Nat.testBit_div_two_pow, nE_bit (fun _ _ => h _) p (by omega_using [hr, hb])]
  have e : 8 * k + b = w * (8 * (k / w)) + (b + 8 * (k % w)) := by
    have := Nat.div_add_mod k w
    rw [Nat.mul_left_comm]; omega_using [this]
  rw [e, Nat.mul_add_div p, Nat.mul_add_mod]

/-- `n` bytes written, a bit at a time. -/
theorem written_of {m m' : Mem} {o : Addr} {n : Nat} {v : Nat → Byte} (hf : Frame [⟨o, n⟩] m m')
    (h : ∀ j < n, m' (o + BitVec.ofNat 64 j) = v j) : VG.Proof.MlKem.X86_64.Written m m' o n v := fun x => by
  split
  · rename_i c
    rw [← h _ c, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · rename_i c
    refine hf x fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    intro hc
    have hc' : (x - o).toNat + 1 ≤ n := hc
    exact c (by omega_using [hc'])

/-- The bytes of the fields of `w` bits of 32 coefficients. -/
theorem bytes_ok {w : Nat} (hw : W w) {F : Nat → Nat} (h : ∀ c, F c < 2 ^ w) {s : State} {r : XReg} {i : Nat}
    (hb : ∀ P < 32 * w, zb s r P = (F (32 * i + P / w)).testBit (P % w)) : ∀ j < 4 * w, (s.zmm r).extractLsb' (8 * j) 8 = outB w F (4 * w * i + j) := by
  intro j hj
  have p : 0 < w := by omega_using [hw]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb'
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hb', Bool.true_and, outB_bit hw h _ hb', VG.Proof.MlKem.X86_64.Z.zmm_bit _ _ (by omega_using [hj, hw, hb']),
    ← zb_word, hb _ (by omega_using [hj, hb']), show 8 * (4 * w * i + j) + b = w * (32 * i) + (8 * j + b) by
      rw [show w * (32 * i) = 8 * (4 * w * i) by rw [Nat.mul_left_comm, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]]; omega_using [],
    Nat.mul_add_div p, Nat.mul_add_mod]

/-! ## The loop -/

open VG.Proof.MlKem.X86_64.Z (One add2_ok add_ok mov_ok one_of kSt_ok rcxLoop_ok)

variable {m : Mem} {T S pk sk : Addr} {rd wr : List Region}

/-- After `i` steps. -/
structure J (m : Mem) (T S pk sk : Addr) (rd wr : List Region) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr T (32 * i)
  rsi : s.gpr .rsi = coeffAddr S (32 * i)
  rdx : s.gpr .rdx = pk + BitVec.ofNat 64 (40 * i)
  r9 : s.gpr .r9 = sk + BitVec.ofNat 64 (52 * i)
  rd : s.rd = rd
  wr : s.wr = wr
  ks : KS s
  fr : Frame [⟨pk, 320⟩, ⟨sk, 416⟩] m s.mem
  bp : ∀ k < 40 * i, s.mem (pk + BitVec.ofNat 64 k) = outB 10 (hiO m T S) k
  bs : ∀ k < 52 * i, s.mem (sk + BitVec.ofNat 64 k) = outB 13 (loO m T S) k

theorem KS.one {s s' : State} {r : Reg} {v : BitVec 64} (h : KS s) (o : One r v s s') (hr : r ≠ .r11 ∧ r ≠ .rax ∧ r ≠ .r8) : KS s' where
  r11 := by rw [o.keep.gpr (by simpa using hr.1.symm), o.syms]; exact h.r11
  rax := by rw [o.keep.gpr (by simpa using hr.2.1.symm)]; exact h.rax
  r8 := by rw [o.keep.gpr (by simpa using hr.2.2.symm)]; exact h.r8
  c15 := fun e he => by rw [zd o]; exact h.c15 e he
  c14 := fun e he => by rw [zd o]; exact h.c14 e he
  c12 := fun e he => by rw [zd o]; exact h.c12 e he
  c7 := fun e he => by rw [zd o]; exact h.c7 e he
  c13 := fun e he => by rw [zd o]; exact h.c13 e he
  c9 := fun P hP => by rw [zb_word, o.zw, ← zb_word]; exact h.c9 P hP
  c8 := fun P hP => by rw [zb_word, o.zw, ← zb_word]; exact h.c8 P hP
  c10 := fun e he => by rw [o.zw]; exact h.c10 e he
  c11 := fun e he => by rw [o.zw]; exact h.c11 e he
where
  zd {s s' : State} {r : Reg} {v : BitVec 64} (o : One r v s s') {x : XReg} {e : Nat} : s'.zdword x e = s.zdword x e := by
    apply BitVec.eq_of_toNat_eq; rw [zdword_toNat, zdword_toNat, o.zw, o.zw]

theorem KS.mem {s : State} (h : KS s) (m : Mem) (k : KReg → BitVec 64) : KS { s with mem := m, kreg := k } :=
  ⟨h.r11, h.rax, h.r8, h.c15, h.c14, h.c12, h.c7, h.c13, h.c9, h.c8, h.c10, h.c11⟩

theorem hi_bit (x i : Nat) : (uF x).testBit (13 + i) = (hiF x).testBit i := by
  rw [hiF, show (8192 : Nat) = 2 ^ 13 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]

theorem lo_bit (x : Nat) {i : Nat} (hi : i < 13) : (!(uF x).testBit i) = (loF x).testBit i := by
  rw [loF, show 8191 - uF x % 8192 = 2 ^ 13 - (uF x % 2 ^ 13 + 1) by omega_using [], Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (by decide)),
    decide_eq_true hi, Bool.true_and, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

theorem bOn_ok : State.bOn (BitVec.ofNat 64 (2 ^ 40 - 1)) = List.range 40 ∧ State.bOn (BitVec.ofNat 64 (2 ^ 52 - 1)) = List.range 52 := by decide +kernel

theorem step_ok (E : Env m T S pk sk rd wr) {i : Nat} (hi8 : i < 8) {s : State} (h : J m T S pk sk rd wr i s) :
    WP isa (.block step) s fun s' => J m T S pk sk rd wr (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  have et : ∀ c < 256, coeffAt s.mem T c = coeffAt m T c := fun c hc => VG.Proof.MlDsa.Round.coeffAt_frame h.fr E.dt hc
  have es : ∀ c < 256, coeffAt s.mem S c = coeffAt m S c := fun c hc => VG.Proof.MlDsa.Round.coeffAt_frame h.fr E.ds hc
  have ev : ∀ c < 256, sv s.mem T S c = sv m T S c := fun c hc => by unfold sv; rw [et c hc, es c hc]
  have inp : ∀ s' : State, s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → In s.mem T S i s' := fun s' g e r w =>
    ⟨e, by rw [g]; exact h.rdi, by rw [g]; exact h.rsi, by rw [r, h.rd]; exact List.mem_append_left _ E.rt, by rw [r, h.rd]; exact List.mem_append_left _ E.rs,
      fun c hc => by rw [et c hc]; exact E.ct c hc, fun c hc => by rw [es c hc]; exact E.cs c hc⟩
  have cov : ∀ {P : Addr} {n l : Nat}, (⟨P, l⟩ : Region) ∈ wr → n * i + n ≤ l → Covers [⟨P + BitVec.ofNat 64 (n * i), n⟩] wr := by
    intro P n l hm hl
    exact Covers.of_sub fun r hr => ⟨_, hm, n * i, by rw [List.mem_singleton.mp hr], by rw [List.mem_singleton.mp hr]; exact hl⟩
  rw [step, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (uOf_ok (inp s rfl rfl rfl rfl) h.ks hi8 (.inl rfl)) fun s1 ⟨a1, v1⟩ => ?_
  refine WP.mono (uOf_ok (inp s1 a1.gpr a1.mem a1.rd a1.wr) (h.ks.same (a1.mono (by decide))) hi8 (.inr rfl)) fun s2 ⟨a2, v2⟩ => ?_
  have a12 := (a1.trans a2).mono (ds' := wk) (by decide)
  have k2 := h.ks.same a12
  obtain ⟨U, hU⟩ : ∃ U : Nat → BitVec 32, U = fun e => if e < 16 then s2.zdword .xmm3 e else s2.zdword .xmm4 (e - 16) := ⟨_, rfl⟩
  have u3 : ∀ e < 16, s2.zdword .xmm3 e = U e := fun e he => by rw [hU]; dsimp only; rw [ifp he]
  have u4 : ∀ e < 16, s2.zdword .xmm4 e = U (16 + e) := fun e _ => by rw [hU]; dsimp only; rw [ifn (by omega_using []), Nat.add_sub_cancel_left]
  have uv : ∀ e < 32, (U e).toNat = uF (sv m T S (32 * i + e)) := fun e he => by
    rw [← ev _ (by omega_using [hi8, he])]
    by_cases c : e < 16
    · rw [← u3 e c, zdword_same a2 (by decide) c, v1 e c]; exact congrArg (fun c => uF (sv s.mem T S c)) (by omega_using [])
    · obtain ⟨f, rfl⟩ : ∃ f, e = 16 + f := ⟨e - 16, by omega_using [c]⟩
      rw [← u4 f (by omega_using [he]), v2 f (by omega_using [he])]
  rw [WP.block_append_iff]
  refine WP.mono (hi_ok k2 u3 u4) fun s3 ⟨a3, v3⟩ => ?_
  have k3 := k2.same (a3.mono (by decide))
  have dx : s3.gpr .rdx = pk + BitVec.ofNat 64 (40 * i) := by rw [a3.gpr, a12.gpr]; exact h.rdx
  have w3 : s3.wr = wr := by rw [a3.wr, a12.wr]; exact h.wr
  rw [WP.block_append_iff]
  refine WP.mono (kSt_ok bOn_ok.1 (by decide) k3.rax (by rw [w3, dx]; exact cov E.rp (by omega_using [hi8]))) fun s4 ⟨m4, kr4, e4, f4, b4⟩ => ?_
  have k4 : KS s4 := by rw [e4]; exact k3.mem _ _
  rw [WP.block_append_iff]
  refine WP.mono (lo_ok k4 (U := U) (fun e he => by rw [e4]; exact (zdword_same a3 (by decide) he).trans (u3 e he))
    fun e he => by rw [e4]; exact (zdword_same a3 (by decide) he).trans (u4 e he)) fun s5 ⟨a5, v5⟩ => ?_
  have k5 := k4.same a5
  have g5 : s5.gpr = s.gpr := by rw [a5.gpr, e4, ← a12.gpr, ← a3.gpr]
  have r9 : s5.gpr .r9 = sk + BitVec.ofNat 64 (52 * i) := by rw [g5]; exact h.r9
  have w5 : s5.wr = wr := by rw [a5.wr, e4]; exact w3
  rw [WP.block_append_iff]
  refine WP.mono (kSt_ok bOn_ok.2 (by decide) k5.r8 (by rw [w5, r9]; exact cov E.rk (by omega_using [hi8]))) fun s6 ⟨m6, kr6, e6, f6, b6⟩ => ?_
  have k6 : KS s6 := by rw [e6]; exact k5.mem _ _
  have g6 : s6.gpr = s.gpr := by rw [e6]; exact g5
  have wP : VG.Proof.MlKem.X86_64.Written s.mem m4 (pk + BitVec.ofNat 64 (40 * i)) 40 fun j => outB 10 (hiO m T S) (40 * i + j) := by
    rw [dx] at f4 b4
    rw [show s3.mem = s.mem by rw [a3.mem, a12.mem]] at f4
    refine written_of f4 fun j hj => (b4 j hj).trans (bytes_ok (w := 10) (.inl rfl) (fun _ => hiF_lt _) (fun P hP => ?_) j hj)
    rw [v3 P hP, BitVec.getLsbD, uv _ (by omega_using [hP]), hi_bit]
  have wS : VG.Proof.MlKem.X86_64.Written m4 m6 (sk + BitVec.ofNat 64 (52 * i)) 52 fun j => outB 13 (loO m T S) (52 * i + j) := by
    rw [r9] at f6 b6
    rw [show s5.mem = m4 by rw [a5.mem, e4]] at f6
    refine written_of f6 fun j hj => (b6 j hj).trans (bytes_ok (w := 13) (.inr rfl) (fun _ => loF_lt _) (fun P hP => ?_) j hj)
    rw [v5 P hP, BitVec.getLsbD, uv _ (by omega_using [hP]), lo_bit _ (Nat.mod_lt _ (by decide))]
  have st := two_step h.fr E.dk h.bp h.bs wP wS (by omega_using [hi8]) (by omega_using [hi8]) (by decide) (by decide)
  rw [show [zadd .rdi 2, zadd .rsi 2, .alu .add .rdx (.imm 40), .alu .add .r9 (.imm 52)] = [zadd .rdi 2, zadd .rsi 2] ++
    ([.alu .add .rdx (.imm 40), .alu .add .r9 (.imm 52)] : List Instr) from rfl, WP.block_append_iff]
  refine WP.mono (add2_ok s6 .rdi .rsi (c := 128) (c' := 128) (by decide) (by decide)) fun s8 ⟨s7, o7, o8⟩ => ?_
  refine WP.mono (add2_ok s8 .rdx .r9 (c := 40) (c' := 52) (by decide) (by decide)) fun s10 ⟨s9, o9, o10⟩ => ?_
  have m10 : s10.mem = m6 := by rw [o10.mem, o9.mem, o8.mem, o7.mem, e6]
  refine ⟨{
    rdi := by rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.val, g6, h.rdi]; exact coeffAddr_add _ _ 32
    rsi := by rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.val, o7.keep.gpr (by decide), g6, h.rsi]; exact coeffAddr_add _ _ 32
    rdx := by rw [o10.keep.gpr (by decide), o9.val, o8.keep.gpr (by decide), o7.keep.gpr (by decide), g6, h.rdx, Offset.add_add]; rfl
    r9 := by rw [o10.val, o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), g6, h.r9, Offset.add_add]; rfl
    rd := by rw [o10.keep.2.1, o9.keep.2.1, o8.keep.2.1, o7.keep.2.1, e6]; show s5.rd = _; rw [a5.rd, e4]; show s3.rd = _; rw [a3.rd, a12.rd, h.rd]
    wr := by rw [o10.keep.2.2, o9.keep.2.2, o8.keep.2.2, o7.keep.2.2, e6]; exact w5
    ks := (((k6.one o7 (by decide)).one o8 (by decide)).one o9 (by decide)).one o10 (by decide)
    fr := by rw [m10]; exact st.1
    bp := by rw [m10]; exact st.2.1
    bs := by rw [m10]; exact st.2.2 }, ?_⟩
  rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), g6]

/-! ## The function -/

/-- What the constants are set up through. -/
abbrev cr : List Reg := [.rax, .r8, .r11]

theorem csts_ok (s : State) : WP isa (.block csts) s fun s' => KS s' ∧ Keep cr s s' ∧ s'.mem = s.mem := by
  rw [csts, WP.block_append_iff]
  refine WP.mono (zconst_ok .xmm15 _ s) fun s1 ⟨v1, o1, k1, m1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zconst_ok .xmm14 _ s1) fun s2 ⟨v2, o2, k2, m2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zconst_ok .xmm12 _ s2) fun s3 ⟨v3, o3, k3, m3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zconst_ok .xmm7 _ s3) fun s4 ⟨v4, o4, k4, m4⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.block_cons_iff.mpr ⟨s4.setReg .r11 (s4.syms tbl), rfl, WP.block_nil ?_⟩
  have o5 := one_of s4 .r11 (s4.syms tbl)
  generalize s4.setReg .r11 (s4.syms tbl) = s5 at o5
  have b5 : s5.gpr .r11 = s5.syms tbl := by rw [o5.val, o5.syms]
  obtain ⟨r0, r1, r2, r3, r4, _⟩ := rows_ok
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) b5) fun s6 ⟨a6, v6⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) (by rw [a6.gpr, a6.syms]; exact b5)) fun s7 ⟨a7, v7⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) (by rw [a7.gpr, a7.syms, a6.gpr, a6.syms]; exact b5)) fun s8 ⟨a8, v8⟩ => ?_
  have a68 := (a6.trans a7).trans a8
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) (by rw [a68.gpr, a68.syms]; exact b5)) fun s9 ⟨a9, v9⟩ => ?_
  have a69 := a68.trans a9
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by decide) (by rw [a69.gpr, a69.syms]; exact b5)) fun s10 ⟨a10, v10⟩ => ?_
  have a := a69.trans a10
  rw [WP.block_append_iff]
  refine WP.block_cons_iff.mpr ⟨s10.setReg .rax (BitVec.ofNat 64 (2 ^ 40 - 1)), rfl, WP.block_nil ?_⟩
  have o11 := one_of s10 .rax (BitVec.ofNat 64 (2 ^ 40 - 1))
  generalize s10.setReg .rax (BitVec.ofNat 64 (2 ^ 40 - 1)) = s11 at o11
  refine WP.block_cons_iff.mpr ⟨s11.setReg .r8 (BitVec.ofNat 64 (2 ^ 52 - 1)), rfl, WP.block_nil ?_⟩
  have o12 := one_of s11 .r8 (BitVec.ofNat 64 (2 ^ 52 - 1))
  generalize s11.setReg .r8 (BitVec.ofNat 64 (2 ^ 52 - 1)) = s12 at o12
  have z : ∀ r e, s12.zword r e = s10.zword r e := fun r e => (o12.zw r e).trans (o11.zw r e)
  have zd : ∀ r, r ∉ [XReg.xmm13, .xmm9, .xmm10, .xmm11, .xmm8] → ∀ e < 16, s12.zdword r e = s4.zdword r e := fun r hr e he => by
    apply BitVec.eq_of_toNat_eq
    rw [zdword_toNat, zdword_toNat, z, z, a.other r hr _ (by omega_using [he]), a.other r hr _ (by omega_using [he]), o5.zw, o5.zw]
  have lz : ∀ {r : XReg} {P : Nat}, zb s12 r P = zb s10 r P := fun {r P} => by rw [zb_word, z, ← zb_word]
  refine ⟨{
    r11 := by rw [o12.keep.gpr (by decide), o11.keep.gpr (by decide), o12.syms, o11.syms, a.gpr, a.syms]; exact b5
    rax := by rw [o12.keep.gpr (by decide), o11.val]
    r8 := o12.val
    c15 := fun e he => by rw [zd _ (by decide) e he, o4 _ (by decide) e he, o3 _ (by decide) e he, o2 _ (by decide) e he, v1 e he]
    c14 := fun e he => by rw [zd _ (by decide) e he, o4 _ (by decide) e he, o3 _ (by decide) e he, v2 e he]
    c12 := fun e he => by rw [zd _ (by decide) e he, o4 _ (by decide) e he, v3 e he]
    c7 := fun e he => by rw [zd _ (by decide) e he, v4 e he]
    c13 := fun e he => by
      rw [← r0 e he, ← v6 _ (by omega_using [he])]
      apply BitVec.eq_of_toNat_eq
      show _ = (s6.zdword .xmm13 e).toNat
      rw [← zdword_same (((a7.trans a8).trans a9).trans a10) (by decide) he, zdword_toNat, zdword_toNat, z, z]
    c9 := fun P hP => by rw [lz, Same.zb ((a8.trans a9).trans a10) (by decide) hP, zb, v7 _ (by omega_using [hP])]; exact r1 P hP
    c8 := fun P hP => by rw [lz, zb, v10 _ (by omega_using [hP])]; exact r4 P hP
    c10 := fun e he => by rw [z, (a9.trans a10).other _ (by decide) e he, State.zword, v8 _ (by omega_using [he])]; exact r2 e he
    c11 := fun e he => by rw [z, a10.other _ (by decide) e he, State.zword, v9 _ (by omega_using [he])]; exact r3 e he }, ?_, ?_⟩
  · have ka : Keep [] s5 s10 := ⟨fun r _ => by rw [a.gpr], a.rd, a.wr⟩
    exact ((((((k1.trans k2).trans k3).trans k4).trans o5.keep).trans ka).trans (o11.keep.trans o12.keep)).mono (by decide)
  · rw [o12.mem, o11.mem, a.mem, o5.mem, m4, m3, m2, m1]

theorem all_ok (E : Env m T S pk sk rd wr) {s : State} (h1 : s.gpr .rdi = T)
    (h2 : s.gpr .rsi = S) (h3 : s.gpr .rdx = pk) (h4 : s.gpr .rcx = sk) (h5 : s.rd = rd) (h6 : s.wr = wr) (h7 : s.mem = m) :
    WP isa rowPackZ s fun s' => Frame [⟨pk, 320⟩, ⟨sk, 416⟩] m s'.mem ∧ (∀ k < 320, s'.mem (pk + BitVec.ofNat 64 k) = outB 10 (hiO m T S) k) ∧
      ∀ k < 416, s'.mem (sk + BitVec.ofNat 64 k) = outB 13 (loO m T S) k := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (mov_ok s .r9 .rcx) fun s1 o1 => WP.mono (csts_ok s1) fun s2 ⟨k2, g2, m2⟩ => WP.seq ?_
  have g := o1.keep.trans g2
  refine WP.mono (rcxLoop_ok (by decide) (by decide) (J m T S pk sk rd wr) (fun i v s s' o h => {
      rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
      rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
      rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
      r9 := by rw [o.keep.gpr (by decide)]; exact h.r9
      rd := o.keep.2.1.trans h.rd
      wr := o.keep.2.2.trans h.wr
      ks := h.ks.one o (by decide)
      fr := by rw [o.mem]; exact h.fr
      bp := by rw [o.mem]; exact h.bp
      bs := by rw [o.mem]; exact h.bs }) (fun i hi s h => step_ok E hi h) {
    rdi := by rw [g.gpr (by decide), h1, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero]
    rsi := by rw [g.gpr (by decide), h2, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero]
    rdx := by rw [g.gpr (by decide), h3, Nat.mul_zero, add_ofNat_zero]
    r9 := by rw [g2.gpr (by decide), o1.val, h4, Nat.mul_zero, add_ofNat_zero]
    rd := g.2.1.trans h5
    wr := g.2.2.trans h6
    ks := k2
    fr := by rw [m2, o1.mem, h7]; exact Frame.refl _ _
    bp := fun k hk => absurd hk (by rw [Nat.mul_zero]; exact Nat.not_lt_zero _)
    bs := fun k hk => absurd hk (by rw [Nat.mul_zero]; exact Nat.not_lt_zero _) }) fun s3 h3 => ?_
  exact WP.mono (VG.Proof.MlDsa.X86_64.Round.Avx512.yepi_ok s3) fun s4 ⟨m4, _⟩ => by rw [m4]; exact ⟨h3.fr, h3.bp, h3.bs⟩

/-! ## The contract -/

open VG.Proof.MlDsa (rowPackSig rowPackContract)
open VG.Proof.MlDsa.X86_64.Round.RowPack (rowK rowSat pk_bytes sk_bytes)
open VG.Proof.MlKem.X86_64 (WP.keep writesOnly_of gprPreserved_of)

theorem rowPackZ_correct (s : State) (hs : rowK.pre s) :
    ∃ t s', Exec isa rowPackZ s t s' ∧ abiPreserved s s' ∧ rowK.post s s' := by
  obtain ⟨h1, h2, d1, d2, d3, d4, d5, r1, r2, r3, r4, la, lb⟩ := hs
  have E : Env s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) s.rd s.wr :=
    { rt := by rw [h1]; simp
      rs := by rw [h1]; simp
      rp := by rw [h2]; simp
      rk := by rw [h2]; simp
      dt := List.forall_mem_cons.mpr ⟨d1, List.forall_mem_singleton.mpr d2⟩
      ds := List.forall_mem_cons.mpr ⟨d3, List.forall_mem_singleton.mpr d4⟩
      dk := d5.symm
      ct := la
      cs := lb }
  obtain ⟨t, s', he, ⟨hf, hp, hk⟩, kp⟩ := WP.keep (c := rowPackZ) [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r11]
    (all_ok E rfl rfl rfl rfl rfl rfl rfl) (writesOnly_of (by decide +kernel))
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he
    (gprPreserved_of kp (by decide) hf (List.forall_mem_cons.mpr ⟨r3, List.forall_mem_singleton.mpr r4⟩)), pk_bytes la lb hp, sk_bytes la lb hk⟩

theorem rowPackZ_ct : ConstantTime isa rowK.pre rowK.pub rowPackZ :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rsi, .rdx, .rcx, .rsp] []) (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]) fun _ h => by cases h) (by taint_decide)

theorem rowPackZ_verified : Verified X86_64.target rowPackZ (rowPackContract X86_64.abi) :=
  Verified.of_correct rowPackZ_correct rowPackZ_ct (by
    round_implies [rowPackContract, rowPackSig, rowK, X86_64.abi, X86_64.argRegs] [rowSat] using rowSat)

end VG.Proof.MlDsa.X86_64.Round.RowPackZ
