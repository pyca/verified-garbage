module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.WindowsZ
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Half
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.SmallBits
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay21
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.WindowsZ
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# ML-DSA on x86-64: products by a challenge with AVX-512

`vg_mldsa_add_windows`: `Sm` says what a sum's registers hold, bytes modulo
256, while the windows are added, and `split_ok` that `split` leaves the sums of
the lower and the upper halves.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.WindowsZ

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith VG.Impl.MlDsa.X86_64.Arith.WindowsZ
open VG.Proof.MlDsa.X86_64.Arith (ea_atD)
open VG.Proof.MlDsa.X86_64.Arith.ZDot (ZOnly setZ_ok lane_readW512)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (DUpd wp_zop upd_addd upd_subd upd_minud upd_perm perm_get zload_ok zloadR_ok zstore_ok qword_psrlq)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (coeffAt_write512 pR_contains64)
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (relCount taintEx)
open VG.Proof.MlDsa.X86_64.Half
open VG.Proof.MlKem.X86_64 (Keep XOnly ifp ifn GOnly add_ofNat_zero wp_countdown ofNat64_beq_zero writesIn writesOnly_of
  ofNat64_pred WP.keep gprPreserved_of Rel2 relInv relStart taintRel read_zero)
open VG.Spec.MlDsa (q)
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa (coeffAt winByte sumNat sumNat_le sumNat_add sumNat_congr)

/-! ## Bytes -/

/-- Byte `k` of a quadword. -/
abbrev qb (x : BitVec 64) (k : Nat) : BitVec 8 := x.extractLsb' (8 * k) 8

theorem qb_qword (x : BitVec 128) {i : Nat} : qb (qword x (i / 8)) (i % 8) = byte x i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [qb, qword, byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and,
    decide_eq_true (show 8 * (i % 8) + r < 64 by omega_using [hr])]
  exact congrArg _ (by omega_using [])

theorem byte_ofBytes (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (ofBytes f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  exact getLsbD_ofBytes f hi hr

theorem byte_paddb (a b : BitVec 128) {i : Nat} (hi : i < 16) :
    (byte (XBinOp.eval .paddb a b) i).toNat = ((byte a i).toNat + (byte b i).toNat) % 256 := by
  rw [show XBinOp.eval .paddb a b = ofBytes (fun i => byte a i + byte b i) from rfl, byte_ofBytes _ hi, BitVec.toNat_add]

theorem qb_nat (x : BitVec 64) (k : Nat) : (qb x k).toNat = x.toNat / 2 ^ (8 * k) % 256 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- Half a byte down. -/
theorem byte_srl4 (x : BitVec 128) {i : Nat} (hi : i < 16) : (byte (XShiftOp.eval .psrlq x 4) i).toNat =
    (byte x i).toNat / 16 + if i % 8 = 7 then 0 else 16 * ((byte x (i + 1)).toNat % 16) := by
  rw [← qb_qword, qword_psrlq _ (by decide) (by omega_using [hi]), ← qb_qword (i := i), qb_nat, qb_nat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (4 : BitVec 8).toNat = 4 from rfl, Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have hx := (qword x (i / 8)).isLt
  split
  · rename_i h
    rw [h]
    generalize (qword x (i / 8)).toNat = y at hx
    omega_using [hx]
  · rename_i h
    rw [← qb_qword (i := i + 1), show (i + 1) / 8 = i / 8 by omega_using [h], show (i + 1) % 8 = i % 8 + 1 by omega_using [h], qb_nat,
      Nat.mul_succ, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    generalize (qword x (i / 8)).toNat / 2 ^ (8 * (i % 8)) = y
    omega_using []

/-- The upper half of a byte moved half a byte up. -/
theorem byte_sll4 (x : BitVec 128) {i : Nat} (hi : i < 16) :
    (byte (XShiftOp.eval .psllq x 4) i).toNat / 16 = (byte x i).toNat % 16 := by
  have hq : qword (XShiftOp.eval .psllq x 4) (i / 8) = qword x (i / 8) <<< 4 := by
    rw [show XShiftOp.eval .psllq x 4 = (qword x 1 <<< 4) ++ (qword x 0 <<< 4) from rfl]
    rcases (by omega_using [hi] : i / 8 = 0 ∨ i / 8 = 1) with h | h <;> rw [h]
    · exact qword_app0 _ _
    · exact qword_app1 _ _
  have e : (byte (XShiftOp.eval .psllq x 4) i).extractLsb' 4 4 = (byte x i).extractLsb' 0 4 := by
    rw [← qb_qword, hq, ← qb_qword (i := i)]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, decide_eq_true hr, Bool.true_and,
      decide_eq_true (show 4 + r < 8 by omega_using [hr]), decide_eq_true (show 0 + r < 8 by omega_using [hr]),
      decide_eq_true (show 8 * (i % 8) + (4 + r) < 64 by omega_using [hr]),
      decide_eq_false (show ¬8 * (i % 8) + (4 + r) < 4 by omega_using []), Bool.not_false]
    exact congrArg _ (by omega_using [])
  have := congrArg BitVec.toNat e
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero] at this
  have h1 := (byte (XShiftOp.eval .psllq x 4) i).isLt
  omega_using [this, h1]

theorem byte_pandn (a b : BitVec 128) (i : Nat) : byte (XBinOp.eval .pandn a b) i = ~~~byte a i &&& byte b i ∨ 16 ≤ i := by
  by_cases h : 16 ≤ i
  · exact .inr h
  · refine .inl ?_
    rw [show XBinOp.eval .pandn a b = ~~~a &&& b from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hr, Bool.true_and,
      decide_eq_true (show 8 * i + r < 128 by omega_using [hr, h])]

theorem andn_f0 (a : BitVec 8) : (~~~a &&& 0xf0#8).toNat = 240 - 16 * (a.toNat / 16) := by revert a; decide

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A lane-wise instruction. -/
theorem zb_ok (op : ZBinOp) (d a b : XReg)
    (k : ∀ s', (∀ l < 4, s'.zlane d l = op.sse.eval (s.zlane a l) (s.zlane b l)) ∧ ZOnly [d] s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (zb op d a b :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [zb, exec]; rfl,
    k _ (setZ_ok s d fun l => op.sse.eval (s.zlane a l) (s.zlane b l))⟩

/-- A shift by a constant. -/
theorem zs_ok (op : ZShiftOp) (d a : XReg) (n : BitVec 8)
    (k : ∀ s', (∀ l < 4, s'.zlane d l = op.sse.eval (s.zlane a l) n) ∧ ZOnly [d] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (zs op d a n :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [zs, exec]; rfl, k _ (setZ_ok s d fun l => op.sse.eval (s.zlane a l) n)⟩

/-- A load of 64 bytes. -/
theorem zld_ok {d : XReg} {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 64)
    (k : ∀ s', (∀ l < 4, s'.zlane d l = s.mem.readW (s.ea m + BitVec.ofNat 64 (16 * l)) 128) ∧ ZOnly [d] s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdqu32Load d m :: is)) s Q := by
  obtain ⟨a, b⟩ := setZ_ok s d fun l => (s.mem.readW (s.ea m) 512).extractLsb' (128 * l) 128
  exact WP.block_cons_iff.mpr ⟨_, by simp only [exec, State.load512, hr, ite_true, Option.map_some],
    k _ ⟨fun l hl => by rw [a l hl, lane_readW512 _ _ hl], b⟩⟩

theorem byte_readW (m : Mem) (a : Addr) {i : Nat} (hi : i < 16) : byte (m.readW a 128) i = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 16) hi]
  simp only [byte, Mem.readW]
  rfl

theorem tab_length : tab.length = 80 := by decide

/-- Lane `l` of row `k` of the table. -/
def tl (k l : Nat) : BitVec 128 := tab.getD (8 * k + 2 * l + 1) 0 ++ tab.getD (8 * k + 2 * l) 0

theorem trowO_ok {d : XReg} {m : MemOp} {k : Nat} (hk : k < 10) (hb : s.gpr m.base = s.syms tbl)
    (hm : s.ea m = s.gpr m.base + BitVec.ofNat 64 (64 * k))
    (c : ∀ s', (∀ l < 4, s'.zlane d l = tl k l) ∧ ZOnly [d] s s' ∧ s'.syms = s.syms → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdqu32Tbl d m tbl tab :: is)) s Q := by
  have hn : (s.ea m - s.gpr m.base).toNat = 64 * k := by
    rw [hm, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  obtain ⟨a, b⟩ := setZ_ok s d fun l => tab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ tab.getD (64 * k / 8 + 2 * l) 0
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [tab_length]; omega_using [hk]⟩], c _ ⟨fun l hl => ?_, b, rfl⟩⟩
  rw [a l hl, show 64 * k / 8 = 8 * k by omega_using [], ← Nat.add_assoc]
  rfl

theorem trow_ok {d : XReg} {k : Nat} (hk : k < 10) (hb : s.gpr .rax = s.syms tbl)
    (c : ∀ s', (∀ l < 4, s'.zlane d l = tl k l) ∧ ZOnly [d] s s' ∧ s'.syms = s.syms → WP isa (.block is) s' Q) :
    WP isa (.block (trow d k :: is)) s Q :=
  trowO_ok hk hb (ea_atD ..) c

end

/-- Code on general-purpose registers. -/
structure Gz (rs : List Reg) (s s' : State) : Prop where
  keep : Keep rs s s'
  mem : s'.mem = s.mem
  zlane : ∀ r l, s'.zlane r l = s.zlane r l

theorem Gz.of {rs : List Reg} {s s' : State} (h : GOnly rs s s') (hy : s'.ymmHi = s.ymmHi) (hz : s'.zmmHi = s.zmmHi) :
    Gz rs s s' :=
  ⟨h.keep, h.mem, fun r l => by simp only [State.zlane, State.lane]; rw [h.xmm, hy, hz]⟩

/-! ## The sums -/

/-- What the sum `a`'s registers of the bytes `64 k` to `64 k + 63` hold: `L j` and `H j` are the sums of the lower and
the upper halves of the bytes `j`. -/
def Sm (a k : Nat) (L H : Nat → Nat) (s : State) : Prop := ∀ l < 4, ∀ i < 16,
  (byte (s.zlane (rS a k) l) i).toNat = (16 + L (64 * k + (16 * l + i)) + 16 * H (64 * k + (16 * l + i))) % 256 ∧
    (byte (s.zlane (rS a (k + 2)) l) i).toNat =
      ((if i % 8 = 7 then 0 else 16 + 16 * L (64 * k + (16 * l + i) + 1)) + H (64 * k + (16 * l + i))) % 256

theorem Sm.keep {a k : Nat} {L H : Nat → Nat} {s s' : State} (h : Sm a k L H s)
    (hl : ∀ l < 4, s'.zlane (rS a k) l = s.zlane (rS a k) l ∧ s'.zlane (rS a (k + 2)) l = s.zlane (rS a (k + 2)) l) : Sm a k L H s' :=
  fun l hl' i hi => by rw [(hl l hl').1, (hl l hl').2]; exact h l hl' i hi

theorem Sm.congr {a k : Nat} (hk : k < 2) {L H L' H' : Nat → Nat} {s : State} (h : Sm a k L H s) (e : ∀ j < 128, L j = L' j ∧ H j = H' j) :
    Sm a k L' H' s := fun l hl i hi => by
  have h' := h l hl i hi
  rw [(e (64 * k + (16 * l + i)) (by omega_using [hk, hl, hi])).1, (e (64 * k + (16 * l + i)) (by omega_using [hk, hl, hi])).2] at h'
  refine ⟨h'.1, h'.2.trans (congrArg (· % 256) (congrArg (· + _) ?_))⟩
  refine ite_congr rfl (fun _ => rfl) fun c => ?_
  rw [(e (64 * k + (16 * l + i) + 1) (by omega_using [hk, hl, hi, c])).1]

theorem rS_xi : ∀ a < 3, ∀ k < 4, Avx512.xi (rS a k) = 4 * a + k := by decide

theorem rS_inj {a k a' k' : Nat} (ha : a < 3) (hk : k < 4) (ha' : a' < 3) (hk' : k' < 4) (e : rS a k = rS a' k') : a = a' ∧ k = k' := by
  have := congrArg Avx512.xi e
  rw [rS_xi a ha k hk, rS_xi a' ha' k' hk'] at this
  omega_using [this, hk, hk']

theorem rS_ne : ∀ a < 3, ∀ k < 4, rS a k ∉ [XReg.xmm12, .xmm13, .xmm14, .xmm15] := by decide

/-- The registers that `addTo a k` writes. -/
abbrev aR (a k : Nat) : List XReg := [.xmm12, rS a k, rS a (k + 2)]

/-- 64 bytes `X` added to the sum `a`. -/
theorem addTo_ok {a k : Nat} (ha : a < 3) (hk : k < 2) {s : State} {X L H : Nat → Nat}
    (hx : ∀ l < 4, ∀ i < 16, (byte (s.zlane .xmm12 l) i).toNat = X (64 * k + (16 * l + i))) (h : Sm a k L H s) :
    WP isa (.block (addTo a k)) s fun s' => Sm a k (fun j => L j + X j % 16) (fun j => H j + X j / 16) s' ∧ ZOnly (aR a k) s s' := by
  have n1 := rS_ne a ha k (by omega_using [hk]); have n2 := rS_ne a ha (k + 2) (by omega_using [hk])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n1 n2
  have n3 : rS a (k + 2) ≠ rS a k := fun e => absurd (rS_inj ha (by omega_using [hk]) ha (by omega_using [hk]) e).2 (by omega_using [])
  refine zb_ok .vpaddb _ _ _ fun s1 ⟨v1, o1⟩ => zs_ok .vpsrlq _ _ _ fun s2 ⟨v2, o2⟩ => zb_ok .vpaddb _ _ _ fun s3 ⟨v3, o3⟩ =>
    WP.block_nil ⟨fun l hl i hi => ?_, ((o1.trans o2).trans o3).mono (by simp)⟩
  obtain ⟨h1, h2⟩ := h l hl i hi
  constructor
  · rw [o3.lane _ (by simpa using n3.symm) l hl, o2.lane _ (by simpa using n1.1) l hl, v1 l hl,
      show ZBinOp.vpaddb.sse = .paddb from rfl, byte_paddb _ _ hi, h1, hx l hl i hi]
    dsimp only
    generalize X (64 * k + (16 * l + i)) = x
    omega_using []
  · rw [v3 l hl, show ZBinOp.vpaddb.sse = .paddb from rfl, byte_paddb _ _ hi, o2.lane _ (by simpa using n2.1) l hl,
      o1.lane _ (by simpa using n3) l hl, h2, v2 l hl, show ZShiftOp.vpsrlq.sse = .psrlq from rfl, byte_srl4 _ hi,
      o1.lane _ (by simpa using Ne.symm n1.1) l hl, hx l hl i hi]
    dsimp only
    split
    · omega_using []
    · rename_i h7
      rw [hx l hl (i + 1) (by omega_using [hi, h7]), show 64 * k + (16 * l + (i + 1)) = 64 * k + (16 * l + i) + 1 from rfl]
      generalize X (64 * k + (16 * l + i) + 1) = x
      omega_using []

/-- The masks of `split`, in lane `l`. -/
theorem masks : ∀ l < 4, ∀ i < 16, byte (tl 7 l) i = 0xf0#8 ∧ byte (tl 8 l) i = if i % 8 = 7 then 0#8 else 0xf0#8 := by decide

/-- The sums of the lower halves and of the upper halves, apart. -/
def Ap (a k : Nat) (L H : Nat → Nat) (s : State) : Prop := ∀ l < 4, ∀ i < 16,
  (byte (s.zlane (rS a k) l) i).toNat = L (64 * k + (16 * l + i)) ∧
    (byte (s.zlane (rS a (k + 2)) l) i).toNat = H (64 * k + (16 * l + i))

theorem split_ok {a k : Nat} (ha : a < 3) (hk : k < 2) {s : State} {L H : Nat → Nat} (h7 : ∀ l < 4, s.zlane .xmm13 l = tl 7 l)
    (h8 : ∀ l < 4, s.zlane .xmm14 l = tl 8 l) (hb : ∀ j < 128, L j ≤ 255 ∧ H j ≤ 255) (h : Sm a k L H s) :
    WP isa (.block (split a k)) s fun s' => Ap a k L H s' ∧ ZOnly (aR a k) s s' := by
  have n1 := rS_ne a ha k (by omega_using [hk]); have n2 := rS_ne a ha (k + 2) (by omega_using [hk])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n1 n2
  have n3 : rS a (k + 2) ≠ rS a k := fun e => absurd (rS_inj ha (by omega_using [hk]) ha (by omega_using [hk]) e).2 (by omega_using [])
  refine zs_ok .vpsrlq _ _ _ fun s1 ⟨v1, o1⟩ => zb_ok .vpandnq _ _ _ fun s2 ⟨v2, o2⟩ => zb_ok .vpaddb _ _ _ fun s3 ⟨v3, o3⟩ =>
    zs_ok .vpsllq _ _ _ fun s4 ⟨v4, o4⟩ => zb_ok .vpandnq _ _ _ fun s5 ⟨v5, o5⟩ => zb_ok .vpaddb _ _ _ fun s6 ⟨v6, o6⟩ =>
    WP.block_nil ⟨fun l hl i hi => ?_, (((((o1.trans o2).trans o3).trans o4).trans o5).trans o6).mono (by simp)⟩
  obtain ⟨h1, h2⟩ := h l hl i hi
  obtain ⟨b1, b2⟩ := hb (64 * k + (16 * l + i)) (by omega_using [hk, hl, hi])
  have e3 : (byte (s3.zlane (rS a (k + 2)) l) i).toNat = H (64 * k + (16 * l + i)) := by
    rw [v3 l hl, show ZBinOp.vpaddb.sse = .paddb from rfl, byte_paddb _ _ hi, o2.lane _ (by simpa using n2.1) l hl,
      o1.lane _ (by simpa using n2.1) l hl, h2, v2 l hl, show ZBinOp.vpandnq.sse = .pandn from rfl,
      (byte_pandn _ _ i).resolve_right (Nat.not_le_of_lt hi), o1.lane .xmm14 (by decide) l hl, h8 l hl, (masks l hl i hi).2]
    split
    · rename_i c
      rw [BitVec.and_zero, BitVec.toNat_ofNat]
      omega_using [b2]
    · rename_i c
      rw [andn_f0, v1 l hl, show ZShiftOp.vpsrlq.sse = .psrlq from rfl, byte_srl4 _ hi, ifn c,
        (h l hl (i + 1) (by omega_using [hi, c])).1, show 64 * k + (16 * l + (i + 1)) = 64 * k + (16 * l + i) + 1 from rfl]
      have := (byte (s.zlane (rS a k) l) i).isLt
      generalize L (64 * k + (16 * l + i) + 1) = x
      generalize H (64 * k + (16 * l + i) + 1) = y
      omega_using [b2, this]
  refine ⟨?_, by rw [o6.lane _ (by simpa using n3) l hl, o5.lane _ (by simpa using n2.1) l hl, o4.lane _ (by simpa using n2.1) l hl, e3]⟩
  rw [v6 l hl, show ZBinOp.vpaddb.sse = .paddb from rfl, byte_paddb _ _ hi, o5.lane _ (by simpa using n1.1) l hl,
    o4.lane _ (by simpa using n1.1) l hl, o3.lane _ (by simpa using n3.symm) l hl, o2.lane _ (by simpa using n1.1) l hl,
    o1.lane _ (by simpa using n1.1) l hl, h1, v5 l hl, show ZBinOp.vpandnq.sse = .pandn from rfl,
    (byte_pandn _ _ i).resolve_right (Nat.not_le_of_lt hi), o4.lane .xmm13 (by decide) l hl, o3.lane .xmm13 (by simpa using Ne.symm n2.2.1) l hl,
    o2.lane .xmm13 (by decide) l hl, o1.lane .xmm13 (by decide) l hl, h7 l hl, (masks l hl i hi).1, andn_f0, v4 l hl,
    show ZShiftOp.vpsllq.sse = .psllq from rfl, byte_sll4 _ hi, e3]
  omega_using [b1]

/-! ## The windows -/

/-- The sums of all of the `A` registers. -/
def Sg (A : Nat) (L H : Nat → Nat → Nat) (s : State) : Prop := ∀ a < A, ∀ k < 2, Sm a k (L a) (H a) s

/-- `F` added to the sum `a`. -/
def up (L : Nat → Nat → Nat) (a : Nat) (F : Nat → Nat) (b j : Nat) : Nat := L b j + if b = a then F j else 0

/-- The registers of the sums, and two for a window. -/
def sR : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13]

theorem rS_mem : ∀ a < 3, ∀ k < 4, rS a k ∈ sR := by decide

theorem aR_sub {a k : Nat} (ha : a < 3) (hk : k < 2) : ∀ r ∈ aR a k, r ∈ sR := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · decide
  · exact rS_mem a ha k (by omega_using [hk])
  · exact rS_mem a ha _ (by omega_using [hk])

theorem not_aR {a k b i : Nat} (ha : a < 3) (hk : k < 2) (hb : b < 3) (hi : i < 4) (h : b ≠ a ∨ (i ≠ k ∧ i ≠ k + 2)) : rS b i ∉ aR a k := fun hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with e | e | e
  · exact rS_ne b hb i hi (by rw [e]; decide)
  · have := rS_inj hb hi ha (by omega_using [hk]) e; omega_using [this, h]
  · have := rS_inj hb hi ha (by omega_using [hk]) e; omega_using [this, h]

/-- `ld k` leaves the bytes `64 k` to `64 k + 63` of `X` in `xmm12`. -/
def Loads (ld : Nat → List Instr) (X : Nat → Nat) (s : State) : Prop := ∀ k < 2, ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
  WP isa (.block (ld k)) s' fun t => (∀ l < 4, ∀ i < 16, (byte (t.zlane .xmm12 l) i).toNat = X (64 * k + (16 * l + i))) ∧ ZOnly [.xmm12, .xmm13] s' t

/-- What `ld` loads added to the sum `a`. -/
theorem adds_ok {A a : Nat} (hA : A ≤ 3) (ha : a < A) {ld : Nat → List Instr} {X : Nat → Nat} {L H : Nat → Nat → Nat} {s : State}
    (hl : Loads ld X s) (h : Sg A L H s) : WP isa (.block ((List.range 2).flatMap fun k => ld k ++ addTo a k)) s fun s' =>
      Sg A (up L a fun j => X j % 16) (up H a fun j => X j / 16) s' ∧ ZOnly sR s s' := by
  have ha3 : a < 3 := by omega_using [hA, ha]
  rw [show ((List.range 2).flatMap fun k => ld k ++ addTo a k) = (ld 0 ++ addTo a 0) ++ ((ld 1 ++ addTo a 1) ++ ([] : List Instr)) from rfl, List.append_nil,
    WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (hl 0 (by decide) s rfl rfl rfl rfl) fun s1 ⟨x1, o1⟩ => ?_
  have nx : ∀ b < 3, ∀ i < 4, rS b i ∉ [XReg.xmm12, .xmm13] := fun b hb i hi hr => rS_ne b hb i hi (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr.elim .inl fun h => .inr (.inl h))
  have k1 : Sg A L H s1 := fun b hb k hk => (h b hb k hk).keep fun l hl =>
    ⟨o1.lane _ (nx b (by omega_using [hb, hA]) k (by omega_using [hk])) l hl, o1.lane _ (nx b (by omega_using [hb, hA]) _ (by omega_using [hk])) l hl⟩
  refine WP.mono (addTo_ok ha3 (by decide) x1 (k1 a ha 0 (by decide))) fun s2 ⟨h2, o2⟩ => ?_
  have k2 : ∀ b < A, ∀ k < 2, (b ≠ a ∨ k ≠ 0) → Sm b k (L b) (H b) s2 := fun b hb k hk e => (k1 b hb k hk).keep fun l hl =>
    ⟨o2.lane _ (not_aR ha3 (by decide) (by omega_using [hb, hA]) (by omega_using [hk]) (by omega_using [e, hk])) l hl,
      o2.lane _ (not_aR ha3 (by decide) (by omega_using [hb, hA]) (by omega_using [hk]) (by omega_using [e, hk])) l hl⟩
  rw [WP.block_append_iff]
  refine WP.mono (hl 1 (by decide) s2 (by rw [o2.gpr, o1.gpr]) (by rw [o2.mem, o1.mem]) (by rw [o2.rd, o1.rd]) (by rw [o2.wr, o1.wr])) fun s3 ⟨x3, o3⟩ => ?_
  have k3 : Sm a 1 (L a) (H a) s3 := (k2 a ha 1 (by decide) (.inr (by decide))).keep fun l hl =>
    ⟨o3.lane _ (nx a ha3 _ (by decide)) l hl, o3.lane _ (nx a ha3 _ (by decide)) l hl⟩
  refine WP.mono (addTo_ok ha3 (by decide) x3 k3) fun s4 ⟨h4, o4⟩ => ⟨fun b hb k hk => ?_, (((o1.trans o2).trans o3).trans o4).mono fun r hr => ?_⟩
  · have hb3 : b < 3 := by omega_using [hb, hA]
    have kp : (b ≠ a ∨ k ≠ 1) → ∀ l < 4, s4.zlane (rS b k) l = s2.zlane (rS b k) l ∧ s4.zlane (rS b (k + 2)) l = s2.zlane (rS b (k + 2)) l := fun e l hl =>
      ⟨by rw [o4.lane _ (not_aR ha3 (by decide) hb3 (by omega_using [hk]) (by omega_using [e, hk])) l hl, o3.lane _ (nx b hb3 _ (by omega_using [hk])) l hl],
        by rw [o4.lane _ (not_aR ha3 (by decide) hb3 (by omega_using [hk]) (by omega_using [e, hk])) l hl, o3.lane _ (nx b hb3 _ (by omega_using [hk])) l hl]⟩
    by_cases e : b = a
    · subst e
      refine Sm.congr hk (L := fun j => L b j + X j % 16) (H := fun j => H b j + X j / 16) ?_ fun j _ => by simp only [up, ite_true, and_self]
      rcases (by omega_using [hk] : k = 0 ∨ k = 1) with rfl | rfl
      · exact h2.keep (kp (.inr (by decide)))
      · exact h4
    · exact Sm.congr hk ((k2 b hb k hk (.inl e)).keep (kp (.inl e))) fun j _ => by simp only [up, e, ite_false, Nat.add_zero, and_self]
  · simp only [List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · revert r; decide
    · exact aR_sub ha3 (by decide) r hr
    · revert r; decide
    · exact aR_sub ha3 (by decide) r hr

/-- `wR i` is the address of 128 bytes `X`. -/
def At (X : Nat → Nat) (i : Nat) (s : State) : Prop :=
  InRegions (s.rd ++ s.wr) (s.gpr (wR i)) 128 ∧ ∀ j < 128, (s.mem (s.gpr (wR i) + BitVec.ofNat 64 j)).toNat = X j

theorem At.keep {X : Nat → Nat} {i : Nat} {rs : List XReg} {s s' : State} (h : At X i s) (o : ZOnly rs s s') : At X i s' :=
  ⟨by rw [o.rd, o.wr, o.gpr]; exact h.1, by rw [o.mem, o.gpr]; exact h.2⟩

theorem ld_ok {X : Nat → Nat} {i k : Nat} (hk : k < 2) {d : XReg} {s : State} (h : At X i s) {is : List Instr} {Q : State → Prop}
    (c : ∀ s', (∀ l < 4, ∀ i < 16, (byte (s'.zlane d l) i).toNat = X (64 * k + (16 * l + i))) ∧ ZOnly [d] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdqu32Load d (at_ (wR i) (64 * k)) :: is)) s Q := by
  obtain ⟨⟨r, hr, hc⟩, hX⟩ := h
  refine zld_ok ⟨r, hr, by rw [ea_atD]; exact VG.Proof.MlDsa.SmallBits.contains_off hc (by omega_using [hk])⟩ fun s1 ⟨v1, o1⟩ => c s1 ⟨fun l hl i hi => ?_, o1⟩
  rw [v1 l hl, byte_readW _ _ hi, ea_atD, Offset.add_add, Offset.add_add]
  exact hX _ (by omega_using [hk, hl, hi])

theorem one_ld {X : Nat → Nat} {i : Nat} {s : State} (h : At X i s) : Loads (fun k => [.vmovdqu32Load .xmm12 (at_ (wR i) (64 * k))]) X s :=
  fun k hk s' eg em er ew => ld_ok hk (show At X i s' by rw [At, er, ew, eg, em]; exact h) fun t ⟨v, o⟩ => WP.block_nil ⟨v, o.mono (by decide)⟩

theorem pair_ld {X Y : Nat → Nat} {i : Nat} {s : State} (h : At X i s) (h' : At Y (i + 1) s) (hs : ∀ j < 128, X j + Y j ≤ 255) :
    Loads (fun k => [.vmovdqu32Load .xmm12 (at_ (wR i) (64 * k)), .vmovdqu32Load .xmm13 (at_ (wR (i + 1)) (64 * k)),
      zb .vpaddb .xmm12 .xmm12 .xmm13]) (fun j => X j + Y j) s :=
  fun k hk s' eg em er ew => ld_ok hk (show At X i s' by rw [At, er, ew, eg, em]; exact h) fun s1 ⟨v1, o1⟩ =>
    ld_ok hk ((show At Y (i + 1) s' by rw [At, er, ew, eg, em]; exact h').keep o1) fun s2 ⟨v2, o2⟩ => zb_ok .vpaddb _ _ _ fun s3 ⟨v3, o3⟩ =>
      WP.block_nil ⟨fun l hl i hi => by
        rw [v3 l hl, show ZBinOp.vpaddb.sse = .paddb from rfl, byte_paddb _ _ hi, o2.lane _ (by decide) l hl, v1 l hl i hi, v2 l hl i hi]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hs _ (by omega_using [hk, hl, hi]))), ((o1.trans o2).trans o3).mono (by decide)⟩

/-! ## The loop -/

/-- The number of sums. -/
def nS (η : Nat) : Nat := if η = 2 then 2 else 3

section
variable (σ : State)
abbrev fA : Addr := σ.gpr .rdi
abbrev wA : Addr := σ.gpr .rsi
abbrev eA : Addr := σ.gpr .rdx
abbrev tau : Nat := (σ.gpr .rcx).toNat
abbrev grp : Nat := (σ.gpr .r8).toNat
/-- The offset of window `i`, and its byte `j`. -/
abbrev off (i : Nat) : Nat := (coeffAt σ.mem (wA σ) i).toNat
@[inherit_doc off] abbrev T (i j : Nat) : Nat := winByte σ.mem (eA σ) (off σ i) j

/-- What holds while the windows are added. -/
structure Env (s : State) : Prop where
  rdi : s.gpr .rdi = fA σ
  rdx : s.gpr .rdx = eA σ
  r8 : s.gpr .r8 = extA (wA σ) (grp σ)
  mem : s.mem = σ.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

/-- The first `n` windows are in the sums, added in `t` steps. -/
def Su (A t n : Nat) (s : State) : Prop := ∃ L H, Sg A L H s ∧ ∀ j < 128,
  (sumNat (fun a => L a j) A = sumNat (fun i => T σ i j % 16) n ∧ sumNat (fun a => H a j) A = sumNat (fun i => T σ i j / 16) n) ∧
    ∀ a < A, L a j ≤ 15 * t ∧ H a j ≤ 15 * t

/-- After `t` steps. -/
structure Gr (η t : Nat) (s : State) : Prop where
  env : Env σ s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (tau σ - step η * t)
  rsi : s.gpr .rsi = coeffAddr (wA σ) (step η * t)
  sums : Su σ (nS η) t (step η * t) s

/-- The precondition. -/
structure Pre (η : Nat) : Prop where
  rd : σ.rd = [⟨wA σ, 3424⟩, ⟨eA σ, 768⟩]
  wr : σ.wr = [pR (fA σ)]
  lo : step η ≤ tau σ
  hi : tau σ / step η ≤ 16
  left : tau σ % step η = 0 ∨ tau σ % step η = left η
  off : ∀ i < tau σ, off σ i ≤ 512
  nib : η = 2 → ∀ i < 640, (σ.mem (eA σ + BitVec.ofNat 64 i)).toNat % 16 ≤ 7 ∧ (σ.mem (eA σ + BitVec.ofNat 64 i)).toNat / 16 ≤ 7

end

variable {σ : State}

theorem Env.z {s s' : State} (h : Env σ s) {rs : List XReg} (o : ZOnly rs s s') : Env σ s' :=
  ⟨by rw [o.gpr, h.rdi], by rw [o.gpr, h.rdx], by rw [o.gpr, h.r8], by rw [o.mem, h.mem], by rw [o.rd, h.rd], by rw [o.wr, h.wr]⟩

theorem Env.g {s s' : State} (h : Env σ s) {rs : List Reg} (o : Gz rs s s') (hr : ∀ r ∈ [Reg.rdi, .rdx, .r8], r ∉ rs) : Env σ s' :=
  ⟨by rw [o.keep.gpr (hr _ (by simp)), h.rdi], by rw [o.keep.gpr (hr _ (by simp)), h.rdx], by rw [o.keep.gpr (hr _ (by simp)), h.r8],
    by rw [o.mem, h.mem], by rw [o.keep.2.1, h.rd], by rw [o.keep.2.2, h.wr]⟩

theorem Su.g {A t n : Nat} {rs : List Reg} {s s' : State} (h : Su σ A t n s) (o : Gz rs s s') : Su σ A t n s' := by
  obtain ⟨L, H, h1, h2⟩ := h
  exact ⟨L, H, fun a ha k hk => (h1 a ha k hk).keep fun l _ => ⟨o.zlane _ l, o.zlane _ l⟩, h2⟩

/-- The registers of the windows' addresses. -/
abbrev ptrR : List Reg := [.rax, .r11, .rcx, .r9]

theorem wR_regs : ∀ i < 4, wR i ∈ ptrR ∧ wR i ≠ .rsi ∧ wR i ≠ .rdx ∧ ∀ j < i, wR j ≠ wR i := by decide

theorem ptr_ok {η : Nat} (hp : Pre σ η) {m i : Nat} (hi : i < 4) (hm : m + i < tau σ) (h61 : tau σ ≤ 67) {s : State} (h : Env σ s) (hs : s.gpr .rsi = coeffAddr (wA σ) m) :
    WP isa (.block [.mov32 (wR i) (.mem (at_ .rsi (4 * i))), .alu .add (wR i) (.reg .rdx)]) s fun s' =>
      s'.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (m + i)) ∧ Gz [wR i] s s' := by
  obtain ⟨n0, n1, n2, _⟩ := wR_regs i hi
  have hr : InRegions (s.rd ++ s.wr) (coeffAddr (wA σ) (m + i)) 4 := ⟨⟨wA σ, 3424⟩, by rw [h.rd, hp.rd]; simp,
    Offset.contains_base (wA σ) (d := 4 * (m + i)) (n := 4) (k := 3424) (by omega_using [hm, h61]) (by omega_using [hm, h61])⟩
  have ea : s.ea (at_ .rsi (4 * i)) = coeffAddr (wA σ) (m + i) := by rw [ea_atD, hs, ← coeffAddr_add]
  vrund [ea, hr, n1, n2, Ne.symm n2]
  refine ⟨?_, ⟨⟨fun r hr => ?_, rfl, rfl⟩, rfl, fun _ _ => rfl⟩⟩
  · rw [h.mem, ← coeffAt_eq, h.rdx, BitVec.add_comm,
      show BitVec.setWidth 64 (coeffAt σ.mem (wA σ) (m + i)) = BitVec.ofNat 64 (off σ (m + i)) from (BitVec.ofNat_toNat ..).symm]
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]

/-- The addresses of `n` windows. -/
theorem ptrs_ok {η : Nat} (hp : Pre σ η) {m N : Nat} (hN : N ≤ 4) (hm : m + N ≤ tau σ) (h61 : tau σ ≤ 67) {s : State} (h : Env σ s)
    (hs : s.gpr .rsi = coeffAddr (wA σ) m) : ∀ n ≤ N, WP isa (.block (ptrs n)) s fun s' =>
      (∀ i < n, s'.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (m + i))) ∧ Gz ptrR s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩
  | n + 1, hn => by
    rw [ptrs, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (ptrs_ok hp hN hm h61 h hs n (by omega_using [hn])) fun s1 ⟨a1, g1⟩ => ?_
    have h4 : n < 4 := by omega_using [hn, hN]
    refine WP.mono (ptr_ok hp (m := m) h4 (by omega_using [hn, hm]) h61 (h.g g1 (by decide)) (by rw [g1.keep.gpr (by decide), hs])) fun s2 ⟨a2, g2⟩ => ⟨fun i hi => ?_, ?_⟩
    · rcases (by omega_using [hi] : i < n ∨ i = n) with hi | rfl
      · rw [g2.keep.gpr (by simpa using (wR_regs n h4).2.2.2 i hi), a1 i hi]
      · exact a2
    · refine ⟨(g1.keep.trans g2.keep).mono fun r hr => ?_, by rw [g2.mem, g1.mem], fun r l => by rw [g2.zlane, g1.zlane]⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · rw [List.mem_singleton.mp hr]; exact (wR_regs n h4).1

/-- The bytes of window `i`. -/
theorem at_win {η : Nat} (hp : Pre σ η) {i k : Nat} (hi : i < tau σ) {s : State} (h : Env σ s)
    (hk : s.gpr (wR k) = eA σ + BitVec.ofNat 64 (off σ i)) : At (T σ i) k s := by
  have ho := hp.off i hi
  refine ⟨⟨⟨eA σ, 768⟩, by rw [h.rd, hp.rd]; simp, by rw [hk]; exact Offset.contains_base (eA σ) (by omega_using [ho]) (by omega_using [ho])⟩, fun j hj => ?_⟩
  rw [hk, Offset.add_add, h.mem]
  rfl

theorem sum2 (f : Nat → Nat) : sumNat f 2 = f 0 + f 1 := by simp only [sumNat, Nat.zero_add]
theorem sum3 (f : Nat → Nat) : sumNat f 3 = f 0 + f 1 + f 2 := by simp only [sumNat, Nat.zero_add]

theorem T_nib (hp : Pre σ 2) {i j : Nat} (hi : i < tau σ) (hj : j < 128) : T σ i j % 16 ≤ 7 ∧ T σ i j / 16 ≤ 7 :=
  hp.nib rfl _ (by have := hp.off i hi; omega_using [this, hj])

theorem T_lt (i j : Nat) : T σ i j < 256 := (σ.mem _).isLt

theorem adds2_ok (hp : Pre σ 2) {t n : Nat} (hn : n + 4 ≤ tau σ) {s : State} (h : Env σ s) (hS : Su σ 2 t n s)
    (ha : ∀ i < 4, s.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (n + i))) :
    WP isa (.block (adds 2)) s fun s' => Su σ 2 (t + 1) (n + 4) s' ∧ ZOnly sR s s' := by
  obtain ⟨L, H, h1, h2⟩ := hS
  have w : ∀ i < 4, At (T σ (n + i)) i s := fun i hi => at_win hp (by omega_using [hi, hn]) h (ha i hi)
  have b : ∀ i < 4, ∀ j < 128, T σ (n + i) j % 16 ≤ 7 ∧ T σ (n + i) j / 16 ≤ 7 := fun i hi j hj => T_nib hp (by omega_using [hi, hn]) hj
  show WP isa (.block (pair 0 0 ++ pair 1 2)) s _
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok (A := 2) (by decide) (by decide) (pair_ld (w 0 (by decide)) (w 1 (by decide)) fun j hj => by
    have x := b 0 (by decide) j hj; have y := b 1 (by decide) j hj; omega_using [x, y]) h1) fun s1 ⟨g1, o1⟩ => ?_
  refine WP.mono (adds_ok (A := 2) (by decide) (by decide) (pair_ld ((w 2 (by decide)).keep o1) ((w 3 (by decide)).keep o1) fun j hj => by
    have x := b 2 (by decide) j hj; have y := b 3 (by decide) j hj; omega_using [x, y]) g1) fun s2 ⟨g2, o2⟩ =>
      ⟨⟨_, _, g2, fun j hj => ?_⟩, (o1.trans o2).mono (by decide)⟩
  obtain ⟨⟨l, r⟩, bd⟩ := h2 j hj
  have b0 := b 0 (by decide) j hj; have b1 := b 1 (by decide) j hj; have b2 := b 2 (by decide) j hj; have b3 := b 3 (by decide) j hj
  have c0 := bd 0 (by decide); have c1 := bd 1 (by decide)
  rw [show ∀ g : Nat → Nat, sumNat g (n + 4) = sumNat g n + g (n + 0) + g (n + 1) + g (n + 2) + g (n + 3) from fun _ => rfl,
    show ∀ g : Nat → Nat, sumNat g (n + 4) = sumNat g n + g (n + 0) + g (n + 1) + g (n + 2) + g (n + 3) from fun _ => rfl, ← l, ← r]
  simp only [sum2, up, ite_true, show (0 : Nat) = 1 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide, ite_false, Nat.add_zero (L _ _), Nat.add_zero (H _ _)]
  refine ⟨⟨by omega_using [b0, b1, b2, b3], by omega_using [b0, b1, b2, b3]⟩, fun a ha => ?_⟩
  rcases (by omega_using [ha] : a = 0 ∨ a = 1) with rfl | rfl <;>
    simp only [ite_true, show (0 : Nat) = 1 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide, ite_false]
  · omega_using [b0, b1, c0]
  · omega_using [b2, b3, c1]

theorem adds4_ok (hp : Pre σ 4) {t n : Nat} (hn : n + 3 ≤ tau σ) {s : State} (h : Env σ s) (hS : Su σ 3 t n s)
    (ha : ∀ i < 3, s.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (n + i))) :
    WP isa (.block (adds 4)) s fun s' => Su σ 3 (t + 1) (n + 3) s' ∧ ZOnly sR s s' := by
  obtain ⟨L, H, h1, h2⟩ := hS
  have w : ∀ i < 3, At (T σ (n + i)) i s := fun i hi => at_win hp (by omega_using [hi, hn]) h (ha i hi)
  show WP isa (.block (one 0 0 ++ (one 1 1 ++ one 2 2))) s _
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok (A := 3) (by decide) (by decide) (one_ld (w 0 (by decide))) h1) fun s1 ⟨g1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok (A := 3) (by decide) (by decide) (one_ld ((w 1 (by decide)).keep o1)) g1) fun s2 ⟨g2, o2⟩ => ?_
  refine WP.mono (adds_ok (A := 3) (by decide) (by decide) (one_ld (((w 2 (by decide)).keep o1).keep o2)) g2) fun s3 ⟨g3, o3⟩ =>
      ⟨⟨_, _, g3, fun j hj => ?_⟩, ((o1.trans o2).trans o3).mono (by decide)⟩
  obtain ⟨⟨l, r⟩, bd⟩ := h2 j hj
  have b0 := T_lt (σ := σ) (n + 0) j; have b1 := T_lt (σ := σ) (n + 1) j; have b2 := T_lt (σ := σ) (n + 2) j
  have c0 := bd 0 (by decide); have c1 := bd 1 (by decide); have c2 := bd 2 (by decide)
  rw [show ∀ g : Nat → Nat, sumNat g (n + 3) = sumNat g n + g (n + 0) + g (n + 1) + g (n + 2) from fun _ => rfl,
    show ∀ g : Nat → Nat, sumNat g (n + 3) = sumNat g n + g (n + 0) + g (n + 1) + g (n + 2) from fun _ => rfl, ← l, ← r]
  simp only [sum3, up, ite_true, show (0 : Nat) = 1 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide, show (0 : Nat) = 2 ↔ False by decide,
    show (1 : Nat) = 2 ↔ False by decide, show (2 : Nat) = 0 ↔ False by decide, show (2 : Nat) = 1 ↔ False by decide, ite_false, Nat.add_zero (L _ _),
    Nat.add_zero (H _ _)]
  refine ⟨⟨by omega_using [], by omega_using []⟩, fun a ha => ?_⟩
  rcases (by omega_using [ha] : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp only [ite_true, show (0 : Nat) = 1 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide, show (0 : Nat) = 2 ↔ False by decide,
      show (1 : Nat) = 2 ↔ False by decide, show (2 : Nat) = 0 ↔ False by decide, show (2 : Nat) = 1 ↔ False by decide, ite_false]
  · omega_using [b0, c0]
  · omega_using [b1, c1]
  · omega_using [b2, c2]

theorem left2_ok (hp : Pre σ 2) {t n : Nat} (hn : n + 3 ≤ tau σ) {s : State} (h : Env σ s) (hS : Su σ 2 t n s)
    (ha : ∀ i < 3, s.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (n + i))) :
    WP isa (.block (addsLeft 2)) s fun s' => Su σ 2 (t + 1) (n + 3) s' ∧ ZOnly sR s s' := by
  obtain ⟨L, H, h1, h2⟩ := hS
  have w : ∀ i < 3, At (T σ (n + i)) i s := fun i hi => at_win hp (by omega_using [hi, hn]) h (ha i hi)
  have b : ∀ i < 3, ∀ j < 128, T σ (n + i) j % 16 ≤ 7 ∧ T σ (n + i) j / 16 ≤ 7 := fun i hi j hj => T_nib hp (by omega_using [hi, hn]) hj
  show WP isa (.block (pair 0 0 ++ one 1 2)) s _
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok (A := 2) (by decide) (by decide) (pair_ld (w 0 (by decide)) (w 1 (by decide)) fun j hj => by
    have x := b 0 (by decide) j hj; have y := b 1 (by decide) j hj; omega_using [x, y]) h1) fun s1 ⟨g1, o1⟩ => ?_
  refine WP.mono (adds_ok (A := 2) (by decide) (by decide) (one_ld ((w 2 (by decide)).keep o1)) g1) fun s2 ⟨g2, o2⟩ =>
      ⟨⟨_, _, g2, fun j hj => ?_⟩, (o1.trans o2).mono (by decide)⟩
  obtain ⟨⟨l, r⟩, bd⟩ := h2 j hj
  have b0 := b 0 (by decide) j hj; have b1 := b 1 (by decide) j hj; have b2 := b 2 (by decide) j hj
  have c0 := bd 0 (by decide); have c1 := bd 1 (by decide)
  rw [show ∀ g : Nat → Nat, sumNat g (n + 3) = sumNat g n + g (n + 0) + g (n + 1) + g (n + 2) from fun _ => rfl,
    show ∀ g : Nat → Nat, sumNat g (n + 3) = sumNat g n + g (n + 0) + g (n + 1) + g (n + 2) from fun _ => rfl, ← l, ← r]
  simp only [sum2, up, ite_true, show (0 : Nat) = 1 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide, ite_false, Nat.add_zero (L _ _), Nat.add_zero (H _ _)]
  refine ⟨⟨by omega_using [b0, b1, b2], by omega_using [b0, b1, b2]⟩, fun a ha => ?_⟩
  rcases (by omega_using [ha] : a = 0 ∨ a = 1) with rfl | rfl <;>
    simp only [ite_true, show (0 : Nat) = 1 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide, ite_false]
  · omega_using [b0, b1, c0]
  · omega_using [b2, c1]

theorem left4_ok (hp : Pre σ 4) {t n : Nat} (hn : n + 1 ≤ tau σ) {s : State} (h : Env σ s) (hS : Su σ 3 t n s)
    (ha : s.gpr (wR 0) = eA σ + BitVec.ofNat 64 (off σ n)) :
    WP isa (.block (addsLeft 4)) s fun s' => Su σ 3 (t + 1) (n + 1) s' ∧ ZOnly sR s s' := by
  obtain ⟨L, H, h1, h2⟩ := hS
  refine WP.mono (adds_ok (A := 3) (a := 0) (by decide) (by decide) (one_ld (at_win hp hn h ha)) h1) fun s1 ⟨g1, o1⟩ => ⟨⟨_, _, g1, fun j hj => ?_⟩, o1⟩
  obtain ⟨⟨l, r⟩, bd⟩ := h2 j hj
  have b0 := T_lt (σ := σ) n j
  have c0 := bd 0 (by decide); have c1 := bd 1 (by decide); have c2 := bd 2 (by decide)
  rw [show ∀ g : Nat → Nat, sumNat g (n + 1) = sumNat g n + g n from fun _ => rfl, show ∀ g : Nat → Nat, sumNat g (n + 1) = sumNat g n + g n from fun _ => rfl, ← l, ← r]
  simp only [sum3, up, ite_true, show (1 : Nat) = 0 ↔ False by decide, show (2 : Nat) = 0 ↔ False by decide, ite_false, Nat.add_zero (L _ _), Nat.add_zero (H _ _)]
  refine ⟨⟨by omega_using [], by omega_using []⟩, fun a ha => ?_⟩
  rcases (by omega_using [ha] : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp only [ite_true, show (1 : Nat) = 0 ↔ False by decide, show (2 : Nat) = 0 ↔ False by decide, ite_false]
  · omega_using [b0, c0]
  · omega_using [c1]
  · omega_using [c2]

theorem step_cases {η : Nat} (hη : η = 2 ∨ η = 4) : (η = 2 ∧ step η = 4 ∧ left η = 3 ∧ nS η = 2) ∨ (η = 4 ∧ step η = 3 ∧ left η = 1 ∧ nS η = 3) := by
  rcases hη with rfl | rfl <;> decide

theorem Pre.le67 {η : Nat} (hη : η = 2 ∨ η = 4) (hp : Pre σ η) : tau σ ≤ 67 := by
  have h16 := hp.hi
  have hs : step η = 3 ∨ step η = 4 := by have := step_cases hη; omega_using [this]
  rcases hs with e | e <;> rw [e] at h16 <;> omega_using [h16]

theorem adds_su {η : Nat} (hη : η = 2 ∨ η = 4) (hp : Pre σ η) {t n : Nat} (hn : n + step η ≤ tau σ) {s : State} (h : Env σ s) (hS : Su σ (nS η) t n s)
    (ha : ∀ i < step η, s.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (n + i))) :
    WP isa (.block (adds η)) s fun s' => Su σ (nS η) (t + 1) (n + step η) s' ∧ ZOnly sR s s' := by
  rcases hη with rfl | rfl
  · exact adds2_ok hp hn h hS ha
  · exact adds4_ok hp hn h hS ha

theorem left_su {η : Nat} (hη : η = 2 ∨ η = 4) (hp : Pre σ η) {t n : Nat} (hn : n + left η ≤ tau σ) {s : State} (h : Env σ s) (hS : Su σ (nS η) t n s)
    (ha : ∀ i < left η, s.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (n + i))) :
    WP isa (.block (addsLeft η)) s fun s' => Su σ (nS η) (t + 1) (n + left η) s' ∧ ZOnly sR s s' := by
  rcases hη with rfl | rfl
  · exact left2_ok hp hn h hS ha
  · exact left4_ok hp hn h hS (ha 0 (by decide))

theorem next_ok {n : Nat} (hn : n = 3 ∨ n = 4) (s : State) : WP isa (.block (next n)) s fun s' => Gz [.rsi, .r10] s s' ∧
    s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 (4 * n) ∧ s'.gpr .r10 = s.gpr .r10 - BitVec.ofNat 64 n ∧
    s'.cf = some (decide ((s.gpr .r10 - BitVec.ofNat 64 n).toNat < n)) := by
  have e : BitVec.signExtend 64 (BitVec.ofNat 32 (4 * n)) = BitVec.ofNat 64 (4 * n) ∧ BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n ∧
      (BitVec.ofNat 64 n).toNat = n := by rcases hn with rfl | rfl <;> decide
  simp only [next]
  vrund [e.1, e.2.1, e.2.2]
  exact Gz.of (by gonlyd) rfl rfl

/-- A step of the loop. -/
theorem step_ok {η : Nat} (hη : η = 2 ∨ η = 4) (hp : Pre σ η) {t : Nat} (ht : t < tau σ / step η) {s : State} (h : Gr σ η t s) :
    WP isa (.seq (.block (ptrs (step η))) (.block (adds η ++ next (step η)))) s fun s' => Gr σ η (t + 1) s' ∧
      s'.cf = some (decide (tau σ - step η * (t + 1) < step η)) := by
  have hc := step_cases hη
  have h16 := hp.hi
  have hs : step η = 3 ∨ step η = 4 := by omega_using [hc]
  have hm : step η * t + step η ≤ tau σ := by
    have := Nat.mul_le_of_le_div _ _ _ (Nat.succ_le_of_lt ht)
    rwa [Nat.succ_mul, Nat.mul_comm] at this
  have h61 : tau σ < 2 ^ 64 := (σ.gpr .rcx).isLt
  have h67 := Pre.le67 hη hp
  have h4 : step η ≤ 4 := by omega_using [hs]
  refine WP.seq (WP.mono (ptrs_ok hp h4 hm h67 h.env h.rsi _ (Nat.le_refl _)) fun s1 ⟨a1, g1⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (adds_su hη hp hm (h.env.g g1 (by decide)) (h.sums.g g1) a1) fun s2 ⟨h2, o2⟩ => ?_
  refine WP.mono (next_ok hs s2) fun s3 ⟨g3, i3, r3, c3⟩ => ?_
  have e10 : s2.gpr .r10 - BitVec.ofNat 64 (step η) = BitVec.ofNat 64 (tau σ - step η * (t + 1)) := by
    rw [o2.gpr, g1.keep.gpr (by decide), h.r10, Nat.mul_succ, ← Nat.sub_sub]
    exact Offset.ofNat_sub_ofNat (by omega_using [hm])
  refine ⟨⟨((h.env.g g1 (by decide)).z o2).g g3 (by decide), by rw [r3, e10], ?_, h2.g g3⟩, ?_⟩
  · rw [i3, o2.gpr, g1.keep.gpr (by decide), h.rsi, coeffAddr_add, Nat.mul_succ]
  · rw [c3, e10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h61])]

/-- All the windows added. -/
def Fin (η : Nat) (s : State) : Prop := Env σ s ∧ ∃ L H, Sg (nS η) L H s ∧ ∀ j < 128,
  (sumNat (fun a => L a j) (nS η) = sumNat (fun i => T σ i j % 16) (tau σ) ∧ sumNat (fun a => H a j) (nS η) = sumNat (fun i => T σ i j / 16) (tau σ)) ∧
    ∀ a < nS η, L a j ≤ 255 ∧ H a j ≤ 255

theorem Su.fin {η t : Nat} {s : State} (h : Su σ (nS η) t (tau σ) s) (ht : t ≤ 17) (he : Env σ s) : Fin (σ := σ) η s := by
  obtain ⟨L, H, h1, h2⟩ := h
  exact ⟨he, L, H, h1, fun j hj => ⟨(h2 j hj).1, fun a ha => by have := (h2 j hj).2 a ha; omega_using [this, ht]⟩⟩

theorem windowsSum_ok {η : Nat} (hη : η = 2 ∨ η = 4) (hp : Pre σ η) {s : State} (h : Gr σ η 0 s) : WP isa (windowsSum η) s (Fin (σ := σ) η) := by
  have hc := step_cases hη
  have hlo := hp.lo
  have hhi := hp.hi
  have hleft := hp.left
  have h0 : 0 < step η := by omega_using [hc]
  have h67 := Pre.le67 hη hp
  have hT : 0 < tau σ / step η := Nat.div_pos hlo h0
  have hdm := Nat.div_add_mod (tau σ) (step η)
  have hml := Nat.mod_lt (tau σ) h0
  refine WP.seq (WP.mono (Q := Gr σ η (tau σ / step η)) (WP.loop (M := isa) (fun k s => ∃ t, k = tau σ / step η - t ∧ t < tau σ / step η ∧ Gr σ η t s)
    ?_ _ s ⟨0, rfl, hT, h⟩) fun s1 h1 => ?_)
  · rintro k s ⟨t, rfl, ht, hs⟩
    refine WP.mono (step_ok hη hp ht hs) fun s' ⟨h', hz⟩ => ?_
    have hev : isa.eval .ae s' = some (!decide (tau σ - step η * (t + 1) < step η)) := by simp only [eval, hz, Option.map_some]
    by_cases he : t + 1 = tau σ / step η
    · refine .inl ⟨by rw [hev, he, decide_eq_true (by omega_using [hdm, hml])]; rfl, he ▸ h'⟩
    · have : step η * (t + 1) + step η ≤ tau σ := by
        rw [← Nat.mul_succ]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega_using [he, ht])) (Nat.le_of_add_right_le (Nat.le_of_eq hdm))
      exact .inr ⟨by rw [hev, decide_eq_false (by omega_using [this])]; rfl, tau σ / step η - (t + 1), by omega_using [ht], t + 1, rfl, by omega_using [he, ht], h'⟩
  have hr : tau σ - step η * (tau σ / step η) = tau σ % step η := by omega_using [hdm]
  refine WP.seq (WP.mono (Q := fun (s2 : State) => Gz [] s1 s2 ∧ s2.zf = some (s1.gpr .r10 == 0))
    (by vrund; exact ⟨Gz.of (by gonlyd) rfl rfl, by rw [BitVec.and_self]⟩) fun s2 ⟨g2, z2⟩ => ?_)
  rw [h1.r10, hr, ofNat64_beq_zero (show tau σ % step η < 2 ^ 64 by omega_using [hml, hc])] at z2
  have hS := h1.sums.g g2
  have hE := h1.env.g g2 (by decide)
  refine WP.ite (M := isa) (decide (tau σ % step η = 0)) z2 (fun hz => WP.block_nil ?_) fun hz => ?_
  · rw [show step η * (tau σ / step η) = tau σ by have := of_decide_eq_true hz; omega_using [hdm, this]] at hS
    exact hS.fin (by omega_using [hhi]) hE
  · have hl := hleft.resolve_left (of_decide_eq_false hz)
    have hn : step η * (tau σ / step η) + left η = tau σ := by rw [← hl]; exact hdm
    refine WP.seq (WP.mono (ptrs_ok hp (N := left η) (m := step η * (tau σ / step η)) (by omega_using [hc]) (Nat.le_of_eq hn) h67 hE
      (by rw [g2.keep.gpr (by decide), h1.rsi]) _ (Nat.le_refl _)) fun s3 ⟨a3, g3⟩ => ?_)
    refine WP.mono (left_su hη hp (Nat.le_of_eq hn) (hE.g g3 (by decide)) (hS.g g3) a3) fun s4 ⟨h4, o4⟩ => ?_
    rw [hn] at h4
    exact h4.fin (by omega_using [hhi]) ((hE.g g3 (by decide)).z o4)

/-! ## The start -/

theorem rows56 : ∀ l < 4, ∀ i < 16, (byte (tl 5 l) i).toNat = 16 ∧ (byte (tl 6 l) i).toNat = if i % 8 = 7 then 0 else 16 := by decide

theorem start_ok : ∀ (n : Nat), n ≤ 3 → ∀ (s : State), s.gpr .rax = s.syms tbl →
    WP isa (.block ((List.range n).flatMap (fun a => [trow (rS a 0) 5, trow (rS a 1) 5, trow (rS a 2) 6, trow (rS a 3) 6]))) s fun s' =>
      Sg n (fun _ _ => 0) (fun _ _ => 0) s' ∧ ZOnly sR s s' ∧ s'.syms = s.syms
  | 0, _, s, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ZOnly.refl _ s, rfl⟩
  | n + 1, hn, s, hs => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (start_ok n (by omega_using [hn]) s hs) fun s1 ⟨h1, o1, y1⟩ => ?_
    refine trow_ok (by decide) (by rw [o1.gpr, y1, hs]) fun s2 ⟨v2, o2, y2⟩ => trow_ok (by decide) (by rw [o2.gpr, o1.gpr, y2, y1, hs]) fun s3 ⟨v3, o3, y3⟩ =>
      trow_ok (by decide) (by rw [o3.gpr, o2.gpr, o1.gpr, y3, y2, y1, hs]) fun s4 ⟨v4, o4, y4⟩ =>
      trow_ok (by decide) (by rw [o4.gpr, o3.gpr, o2.gpr, o1.gpr, y4, y3, y2, y1, hs]) fun s5 ⟨v5, o5, y5⟩ => WP.block_nil ?_
    have hn3 : n < 3 := by omega_using [hn]
    have ne : ∀ {b i k : Nat}, b < 3 → i < 4 → k < 4 → (b ≠ n ∨ i ≠ k) → rS b i ∉ [rS n k] := fun hb hi hk h hr => by
      have := rS_inj hb hi hn3 hk (List.mem_singleton.mp hr); omega_using [this, h]
    have oo := (((o2.trans o3).trans o4).trans o5)
    refine ⟨fun b hb => ?_, (o1.trans oo).mono fun r hr => ?_, by rw [y5, y4, y3, y2, y1]⟩
    · by_cases e : b = n
      · subst e
        have e0 : ∀ l < 4, s5.zlane (rS b 0) l = tl 5 l := fun l hl => by
          rw [o5.lane _ (ne hn3 (by decide) (by decide) (.inr (by decide))) l hl, o4.lane _ (ne hn3 (by decide) (by decide) (.inr (by decide))) l hl,
            o3.lane _ (ne hn3 (by decide) (by decide) (.inr (by decide))) l hl, v2 l hl]
        have e1 : ∀ l < 4, s5.zlane (rS b 1) l = tl 5 l := fun l hl => by
          rw [o5.lane _ (ne hn3 (by decide) (by decide) (.inr (by decide))) l hl, o4.lane _ (ne hn3 (by decide) (by decide) (.inr (by decide))) l hl, v3 l hl]
        have e2 : ∀ l < 4, s5.zlane (rS b 2) l = tl 6 l := fun l hl => by
          rw [o5.lane _ (ne hn3 (by decide) (by decide) (.inr (by decide))) l hl, v4 l hl]
        have fin : ∀ k, (∀ l < 4, s5.zlane (rS b k) l = tl 5 l) → (∀ l < 4, s5.zlane (rS b (k + 2)) l = tl 6 l) → Sm b k (fun _ => 0) (fun _ => 0) s5 :=
          fun k a b l hl i hi => by
            rw [a l hl, b l hl, (rows56 l hl i hi).1, (rows56 l hl i hi).2]
            refine ⟨rfl, ?_⟩
            split <;> rfl
        intro k hk
        rcases (by omega_using [hk] : k = 0 ∨ k = 1) with rfl | rfl
        · exact fin 0 e0 e2
        · exact fin 1 e1 v5
      · have hb' : b < n := by omega_using [hb, e]
        have hb3 : b < 3 := by omega_using [hb', hn3]
        have nr : ∀ i < 4, rS b i ∉ (([rS n 0] ++ [rS n 1]) ++ [rS n 2]) ++ [rS n 3] := fun i hi hr => by
          simp only [List.mem_append] at hr
          rcases hr with ((hr | hr) | hr) | hr
          · exact ne hb3 hi (by decide) (.inl e) hr
          · exact ne hb3 hi (by decide) (.inl e) hr
          · exact ne hb3 hi (by decide) (.inl e) hr
          · exact ne hb3 hi (by decide) (.inl e) hr
        exact fun k hk => (h1 b hb' k hk).keep fun l hl => ⟨oo.lane _ (nr k (by omega_using [hk])) l hl, oo.lane _ (nr _ (by omega_using [hk])) l hl⟩
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | ((rfl | rfl) | rfl) | rfl
      · exact hr
      · exact rS_mem n hn3 _ (by decide)
      · exact rS_mem n hn3 _ (by decide)
      · exact rS_mem n hn3 _ (by decide)
      · exact rS_mem n hn3 _ (by decide)

theorem ext_eq (w g : BitVec 64) : w + BitVec.ofNat 64 2400 - (g &&& 1#64) <<< 10 = extA w g.toNat := by
  have h : g &&& 1#64 = BitVec.ofNat 64 (g.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega_using []
  rw [h, extA]
  rcases (by omega_using [] : g.toNat % 2 = 0 ∨ g.toNat % 2 = 1) with e | e <;> rw [e]
  · rw [ite_eq_right (by decide)]; exact BitVec.sub_zero _
  · rw [ite_eq_left rfl, show (BitVec.ofNat 64 1) <<< 10 = BitVec.ofNat 64 1024 by decide, Offset.add_ofNat_sub _ (by decide)]

theorem args_ok (s : State) : WP isa (.block args) s fun s' => Gz [.r10, .r8, .rax] s s' ∧ s'.gpr .r10 = s.gpr .rcx ∧
    s'.gpr .r8 = extA (s.gpr .rsi) (s.gpr .r8).toNat := by
  refine WP.mono (Q := fun (s' : State) => Gz [.r10, .r8, .rax] s s' ∧ s'.gpr .r10 = s.gpr .rcx ∧
    s'.gpr .r8 = s.gpr .rsi + BitVec.ofNat 64 2400 - (s.gpr .r8 &&& 1#64) <<< 10) ?_ fun s' ⟨a, b, c⟩ => ⟨a, b, by rw [c, ext_eq]⟩
  simp only [args]
  vrund [execShift, show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from rfl, show BitVec.signExtend 64 (2400 : BitVec 32) = BitVec.ofNat 64 2400 from rfl]
  exact Gz.of (by gonlyd) rfl rfl

theorem lea_ok (s : State) {is : List Instr} {Q : State → Prop} (k : ∀ s', Gz [.rax] s s' → s'.gpr .rax = s'.syms tbl → WP isa (.block is) s' Q) :
    WP isa (.block (.leaSym .rax tbl :: is)) s Q := by
  refine WP.block_cons_iff.mpr ⟨s.setReg .rax (s.syms tbl), by simp only [exec], k _ ⟨⟨fun r hr => ?_, rfl, rfl⟩, rfl, fun _ _ => rfl⟩ ?_⟩
  · simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, hr, ite_false]
  · rw [RegUpd.gpr_setReg, ifp rfl]; rfl

theorem init_ok {η : Nat} (hη : η = 2 ∨ η = 4) (σ : State) : WP isa (.block (args ++ init (nS η))) σ (Gr σ η 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (args_ok σ) fun s1 ⟨g1, a1, b1⟩ => ?_
  refine lea_ok s1 fun s2 g2 r2 => ?_
  have hc := step_cases hη
  refine WP.mono (start_ok (nS η) (by omega_using [hc]) s2 r2) fun s3 ⟨h3, o3, _⟩ => ?_
  have g : ∀ r, r ≠ .rax → s3.gpr r = s1.gpr r := fun r h => by rw [o3.gpr, g2.keep.gpr (by simpa using h)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, _, _, h3, fun j _ => ⟨?_, fun a _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩⟩
  · rw [g _ (by decide), g1.keep.gpr (by decide)]
  · rw [g _ (by decide), g1.keep.gpr (by decide)]
  · rw [g _ (by decide), b1]
  · rw [o3.mem, g2.mem, g1.mem]
  · rw [o3.rd, g2.keep.2.1, g1.keep.2.1]
  · rw [o3.wr, g2.keep.2.2, g1.keep.2.2]
  · rw [g _ (by decide), a1, Nat.mul_zero, Nat.sub_zero, tau, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [g _ (by decide), g1.keep.gpr (by decide), Nat.mul_zero]; exact (add_ofNat_zero _).symm
  · rw [Nat.mul_zero, sumNat, sumNat]
    rcases hc with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩

/-! ## The sums' halves -/

/-- Coefficient `j` of the sum of the windows, in the sum `a`. -/
def Gs (L H : Nat → Nat → Nat) (a j : Nat) : Nat := if j < 128 then L a j else H a (j - 128)

theorem splits_ok {n : Nat} (hn : n ≤ 3) {L H : Nat → Nat → Nat} {s : State} (h7 : ∀ l < 4, s.zlane .xmm13 l = tl 7 l)
    (h8 : ∀ l < 4, s.zlane .xmm14 l = tl 8 l) (hb : ∀ j < 128, ∀ a < n, L a j ≤ 255 ∧ H a j ≤ 255) (h : Sg n L H s) : ∀ m ≤ n,
    WP isa (.block ((List.range m).flatMap fun a => split a 0 ++ split a 1)) s fun s' =>
      (∀ a < m, ∀ k < 2, Ap a k (L a) (H a) s') ∧ ZOnly ((List.range m).flatMap fun a => aR a 0 ++ aR a 1) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ZOnly.refl _ s⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (splits_ok hn h7 h8 hb h m (by omega_using [hm])) fun s1 ⟨h1, o1⟩ => ?_
    have hm3 : m < 3 := by omega_using [hm, hn]
    have hmn : m < n := by omega_using [hm]
    have nm : ∀ r, (∀ a < m, r ∉ aR a 0 ∧ r ∉ aR a 1) → r ∉ (List.range m).flatMap fun a => aR a 0 ++ aR a 1 := fun r h hr => by
      obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
      have := h a (List.mem_range.mp ha)
      exact (List.mem_append.mp hr).elim this.1 this.2
    have nc : ∀ r ∈ [XReg.xmm13, .xmm14], ∀ a < 3, ∀ k < 2, r ∉ aR a k := by
      intro r hr a ha k hk h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h' hr
      have x1 := rS_ne a ha k (by omega_using [hk]); have x2 := rS_ne a ha (k + 2) (by omega_using [hk])
      rcases h' with e | e | e
      · subst e; rcases hr with h | h <;> cases h
      · exact x1 (by rw [← e]; rcases hr with h | h <;> rw [h] <;> decide)
      · exact x2 (by rw [← e]; rcases hr with h | h <;> rw [h] <;> decide)
    have c13 : ∀ l < 4, s1.zlane .xmm13 l = tl 7 l := fun l hl => by
      rw [o1.lane _ (nm _ fun a ha => ⟨nc _ (by decide) a (by omega_using [ha, hm3]) 0 (by decide), nc _ (by decide) a (by omega_using [ha, hm3]) 1 (by decide)⟩) l hl, h7 l hl]
    have c14 : ∀ l < 4, s1.zlane .xmm14 l = tl 8 l := fun l hl => by
      rw [o1.lane _ (nm _ fun a ha => ⟨nc _ (by decide) a (by omega_using [ha, hm3]) 0 (by decide), nc _ (by decide) a (by omega_using [ha, hm3]) 1 (by decide)⟩) l hl, h8 l hl]
    have kp : ∀ i < 4, rS m i ∉ (List.range m).flatMap fun a => aR a 0 ++ aR a 1 := fun i hi => nm _ fun a ha =>
      ⟨not_aR (by omega_using [ha, hm3]) (by decide) hm3 hi (.inl (by omega_using [ha])), not_aR (by omega_using [ha, hm3]) (by decide) hm3 hi (.inl (by omega_using [ha]))⟩
    have k1 : ∀ k < 2, Sm m k (L m) (H m) s1 := fun k hk => (h m hmn k hk).keep fun l hl =>
      ⟨o1.lane _ (kp k (by omega_using [hk])) l hl, o1.lane _ (kp _ (by omega_using [hk])) l hl⟩
    have hb' : ∀ j < 128, L m j ≤ 255 ∧ H m j ≤ 255 := fun j hj => hb j hj m hmn
    rw [WP.block_append_iff]
    refine WP.mono (split_ok hm3 (by decide) c13 c14 hb' (k1 0 (by decide))) fun s2 ⟨h2, o2⟩ => ?_
    refine WP.mono (split_ok hm3 (by decide) (fun l hl => by rw [o2.lane _ (nc _ (by decide) m hm3 0 (by decide)) l hl, c13 l hl])
      (fun l hl => by rw [o2.lane _ (nc _ (by decide) m hm3 0 (by decide)) l hl, c14 l hl]) hb' ((k1 1 (by decide)).keep fun l hl =>
        ⟨o2.lane _ (not_aR hm3 (by decide) hm3 (by decide) (.inr (by decide))) l hl, o2.lane _ (not_aR hm3 (by decide) hm3 (by decide) (.inr (by decide))) l hl⟩))
      fun s3 ⟨h3, o3⟩ => ⟨fun a ha k hk => ?_, (o1.trans (o2.trans o3))⟩
    have ha3 : a < 3 := by omega_using [ha, hm3]
    have keep : ∀ {t t' : State}, (∀ l < 4, t'.zlane (rS a k) l = t.zlane (rS a k) l ∧ t'.zlane (rS a (k + 2)) l = t.zlane (rS a (k + 2)) l) →
        Ap a k (L a) (H a) t → Ap a k (L a) (H a) t' := fun hl h' l hl' i hi => by rw [(hl l hl').1, (hl l hl').2]; exact h' l hl' i hi
    by_cases e : a = m
    · subst e
      rcases (by omega_using [hk] : k = 0 ∨ k = 1) with rfl | rfl
      · exact keep (fun l hl => ⟨o3.lane _ (not_aR hm3 (by decide) hm3 (by decide) (.inr (by decide))) l hl,
          o3.lane _ (not_aR hm3 (by decide) hm3 (by decide) (.inr (by decide))) l hl⟩) h2
      · exact h3
    · exact keep (fun l hl => ⟨by rw [o3.lane _ (not_aR hm3 (by decide) ha3 (by omega_using [hk]) (.inl e)) l hl, o2.lane _ (not_aR hm3 (by decide) ha3 (by omega_using [hk]) (.inl e)) l hl],
          by rw [o3.lane _ (not_aR hm3 (by decide) ha3 (by omega_using [hk]) (.inl e)) l hl, o2.lane _ (not_aR hm3 (by decide) ha3 (by omega_using [hk]) (.inl e)) l hl]⟩)
        (h1 a (by omega_using [ha, e]) k hk)

/-- The doublewords of register `r` of the sum `a` in order for the byte shuffles: the bytes `16 u` to `16 u + 15` are the
doublewords `u` of the lanes. -/
def Od (a r : Nat) (F : Nat → Nat) (s : State) : Prop := ∀ u < 4, ∀ l < 4, ∀ d < 4,
  (byte (s.zlane (rS a r) l) (4 * u + d)).toNat = F (64 * r + (16 * u + (4 * l + d)))

theorem byte_dword (x : BitVec 128) {u d : Nat} (hd : d < 4) : byte x (4 * u + d) = (dword x u).extractLsb' (8 * d) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [byte, dword, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, decide_eq_true (show 8 * d + i < 32 by omega_using [hi, hd])]
  exact congrArg _ (by omega_using [])

theorem row9 : ∀ e < 16, (dword (tl 9 (e / 4)) (e % 4)).toNat % 32 = 4 * (e % 4) + e / 4 := by decide

theorem order_ok {a r : Nat} {F : Nat → Nat} {s : State} (h9 : ∀ l < 4, s.zlane .xmm14 l = tl 9 l) 
    (h : ∀ l < 4, ∀ i < 16, (byte (s.zlane (rS a r) l) i).toNat = F (64 * r + (16 * l + i))) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Od a r F s' → ZOnly [rS a r] s s' → WP isa (.block is) s' Q) : WP isa (.block (order a r :: is)) s Q := by
  have o : ZOnly [rS a r] s ((ZOp.vpermt2d (rS a r) .xmm14 (rS a r)).exec s) := (setZ_ok s _ fun i =>
    ofDwords (s.perm2Dword (rS a r) .xmm14 (rS a r) (4 * i)) (s.perm2Dword (rS a r) .xmm14 (rS a r) (4 * i + 1))
      (s.perm2Dword (rS a r) .xmm14 (rS a r) (4 * i + 2)) (s.perm2Dword (rS a r) .xmm14 (rS a r) (4 * i + 3))).2
  refine WP.block_cons_iff.mpr ⟨_, by simp only [order, exec], k _ (fun u hu l hl d hd => ?_) o⟩
  have hv := (upd_perm s (rS a r) .xmm14 (rS a r)).val (4 * l + u) (by omega_using [hl, hu])
  rw [State.zdword, show (4 * l + u) / 4 = l by omega_using [hu], show (4 * l + u) % 4 = u by omega_using [hu],
    perm_get (k := 4 * u + l) (by rw [State.zdword, h9 _ (by omega_using [hl, hu]), row9 _ (by omega_using [hl, hu])]; omega_using [hu]),
    ifp (by omega_using [hu, hl]), State.zdword, show (4 * u + l) / 4 = u by omega_using [hl], show (4 * u + l) % 4 = l by omega_using [hl]] at hv
  rw [byte_dword _ hd, hv, ← byte_dword _ hd, h u hu _ (by omega_using [hl, hd])]

/-- The first `n` registers, of four for each sum. -/
theorem orders_ok {n : Nat} (hn : n ≤ 3) {G : Nat → Nat → Nat} {s : State} (h9 : ∀ l < 4, s.zlane .xmm14 l = tl 9 l)
    (h : ∀ a < n, ∀ r < 4, ∀ l < 4, ∀ i < 16, (byte (s.zlane (rS a r) l) i).toNat = G a (64 * r + (16 * l + i))) : ∀ m ≤ n,
    WP isa (.block ((List.range m).flatMap fun a => (List.range 4).map (order a))) s fun s' =>
      (∀ a < m, ∀ r < 4, Od a r (G a) s') ∧ (∀ r, (∀ a < m, ∀ i < 4, r ≠ rS a i) → ∀ l < 4, s'.zlane r l = s.zlane r l) ∧ ZOnly sR s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl, ZOnly.refl _ s⟩
  | m + 1, hm => by
    rw [show List.range (m + 1) = List.range m ++ [m] from List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WP.block_append_iff]
    refine WP.mono (orders_ok hn h9 h m (by omega_using [hm])) fun s1 ⟨h1, z1, o1⟩ => ?_
    have hm3 : m < 3 := by omega_using [hm, hn]
    have n14 : ∀ i < 4, rS m i ≠ .xmm14 := fun i hi e => rS_ne m hm3 i hi (by rw [e]; decide)
    have ne : ∀ {b i k : Nat}, b < 3 → i < 4 → k < 4 → (b ≠ m ∨ i ≠ k) → rS b i ∉ [rS m k] := fun hb hi hk h hr => by
      have := rS_inj hb hi hm3 hk (List.mem_singleton.mp hr); omega_using [this, h]
    have h0 : ∀ r < 4, ∀ l < 4, s1.zlane (rS m r) l = s.zlane (rS m r) l := fun r hr => z1 _ fun a ha i hi e => by
      have := rS_inj hm3 hr (by omega_using [ha, hm3]) hi e; omega_using [this, ha]
    have k14 : ∀ {t t' : State} {i : Nat}, i < 4 → ZOnly [rS m i] t t' → (∀ l < 4, t.zlane .xmm14 l = tl 9 l) → ∀ l < 4, t'.zlane .xmm14 l = tl 9 l :=
      fun hi o ht l hl => by rw [o.lane _ (by simpa using Ne.symm (n14 _ hi)) l hl, ht l hl]
    have i1 : ∀ l < 4, s1.zlane .xmm14 l = tl 9 l := fun l hl => by rw [o1.lane _ (by decide) l hl, h9 l hl]
    have H := h m (by omega_using [hm])
    show WP isa (.block [order m 0, order m 1, order m 2, order m 3]) s1 _
    refine order_ok (F := G m) i1 (fun l hl i hi => by rw [h0 0 (by decide) l hl]; exact H 0 (by decide) l hl i hi) fun s2 d2 o2 => ?_
    have i2 := k14 (by decide) o2 i1
    refine order_ok (F := G m) i2 (fun l hl i hi => by
      rw [o2.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl, h0 1 (by decide) l hl]; exact H 1 (by decide) l hl i hi) fun s3 d3 o3 => ?_
    have i3 := k14 (by decide) o3 i2
    refine order_ok (F := G m) i3 (fun l hl i hi => by
      rw [o3.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl, o2.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl,
        h0 2 (by decide) l hl]; exact H 2 (by decide) l hl i hi) fun s4 d4 o4 => ?_
    have i4 := k14 (by decide) o4 i3
    refine order_ok (F := G m) i4 (fun l hl i hi => by
      rw [o4.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl, o3.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl,
        o2.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl, h0 3 (by decide) l hl]; exact H 3 (by decide) l hl i hi) fun s5 d5 o5 => ?_
    have oo := (((o2.trans o3).trans o4).trans o5)
    have kd : ∀ {b i : Nat} {F : Nat → Nat} {t t' : State}, (∀ l < 4, t'.zlane (rS b i) l = t.zlane (rS b i) l) → Od b i F t → Od b i F t' :=
      fun e h u hu l hl d hd => by rw [e l hl]; exact h u hu l hl d hd
    refine WP.block_nil ⟨fun a ha r hr => ?_, fun r hr l hl => ?_, (o1.trans oo).mono fun r hr => ?_⟩
    · by_cases e : a = m
      · subst e
        rcases (by omega_using [hr] : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
        · exact kd (fun l hl => by rw [o5.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl, o4.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl,
            o3.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl]) d2
        · exact kd (fun l hl => by rw [o5.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl, o4.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl]) d3
        · exact kd (fun l hl => o5.lane _ (ne hm3 (by decide) (by decide) (.inr (by decide))) l hl) d4
        · exact d5
      · have ha3 : a < 3 := by omega_using [ha, hm3]
        refine kd (fun l hl => oo.lane _ (fun hr' => ?_) l hl) (h1 a (by omega_using [ha, e]) r hr)
        simp only [List.mem_append] at hr'
        rcases hr' with ((h' | h') | h') | h' <;> exact ne ha3 hr (by decide) (.inl e) h'
    · rw [oo.lane _ (fun h' => ?_) l hl, z1 r (fun a ha => hr a (by omega_using [ha])) l hl]
      simp only [List.mem_append, List.mem_singleton] at h'
      rcases h' with ((h' | h') | h') | h' <;> exact hr m (by omega_using []) _ (by decide) h'
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | ((rfl | rfl) | rfl) | rfl
      · exact hr
      · exact rS_mem m hm3 _ (by decide)
      · exact rS_mem m hm3 _ (by decide)
      · exact rS_mem m hm3 _ (by decide)
      · exact rS_mem m hm3 _ (by decide)

/-- After the sums: their halves in order, `q` in `xmm15`, and `u` of the four steps of the loop done. -/
structure Mi (η : Nat) (G : Nat → Nat → Nat) (s : State) : Prop where
  rax : s.gpr .rax = s.syms tbl
  sums : ∀ a < nS η, ∀ r < 4, Od a r (G a) s
  q : ∀ e < 16, (s.zdword .xmm15 e).toNat = q

theorem row4 : ∀ e < 16, (dword (tl 4 (e / 4)) (e % 4)).toNat = q := by decide

theorem mid_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (h : Fin (σ := σ) η s) :
    WP isa (.block (mid (nS η))) s fun s' => ∃ G : Nat → Nat → Nat, Env σ s' ∧ Mi η G s' ∧ s'.gpr .r11 = 0 ∧ (∀ a < nS η, ∀ j < 256, G a j ≤ 255) ∧
      ∀ j < 256, sumNat (fun a => G a j) (nS η) = halfSum σ.mem (wA σ) (eA σ) (tau σ) j := by
  obtain ⟨hE, L, H, hS, hL⟩ := h
  have hn : nS η ≤ 3 := by have := step_cases hη; omega_using [this]
  refine lea_ok s fun s1 g1 r1 => trow_ok (by decide) r1 fun s2 ⟨v2, o2, y2⟩ => trow_ok (by decide) (by rw [o2.gpr, r1, y2]) fun s3 ⟨v3, o3, y3⟩ => ?_
  change WP isa (.block ((List.range (nS η)).flatMap (fun a => split a 0 ++ split a 1) ++ _)) s3 _
  rw [WP.block_append_iff]
  have nx : ∀ a < nS η, ∀ i < 4, ∀ x ∈ [XReg.xmm12, .xmm13, .xmm14, .xmm15], rS a i ∉ [x] := fun a ha i hi x hx h =>
    rS_ne a (by omega_using [ha, hn]) i hi (by rw [List.mem_singleton.mp h]; exact hx)
  have S3 : Sg (nS η) L H s3 := fun a ha k hk => (hS a ha k hk).keep fun l hl =>
    ⟨by rw [o3.lane _ (nx a ha _ (by omega_using [hk]) _ (by decide)) l hl, o2.lane _ (nx a ha _ (by omega_using [hk]) _ (by decide)) l hl, g1.zlane],
      by rw [o3.lane _ (nx a ha _ (by omega_using [hk]) _ (by decide)) l hl, o2.lane _ (nx a ha _ (by omega_using [hk]) _ (by decide)) l hl, g1.zlane]⟩
  refine WP.mono_syms (splits_ok hn (fun l hl => by rw [o3.lane _ (by decide) l hl, v2 l hl]) v3 (fun j hj => (hL j hj).2) S3 _ (Nat.le_refl _)) fun s4 ⟨h4, o4⟩ e4 => ?_
  have r3 : s3.gpr .rax = s3.syms tbl := by rw [o3.gpr, o2.gpr, r1, y3, y2]
  change WP isa (.block (trow .xmm14 9 :: ((List.range (nS η)).flatMap (fun a => (List.range 4).map (order a)) ++ _))) s4 _
  refine trow_ok (by decide) (by rw [o4.gpr, e4, r3]) fun s5 ⟨v5, o5, y5⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (orders_ok hn (G := Gs L H) v5 (fun a ha r hr l hl i hi => ?_) _ (Nat.le_refl _)) fun s6 ⟨d6, _, o6⟩ e6 => ?_
  · rw [o5.lane _ (nx a ha r hr _ (by decide)) l hl]
    obtain hr | ⟨k, hk, rfl⟩ : r < 2 ∨ ∃ k < 2, r = k + 2 := (Nat.lt_or_ge r 2).imp id fun h => ⟨r - 2, by omega_using [hr], by omega_using [h]⟩
    · rw [(h4 a ha r hr l hl i hi).1, Gs, ifp (by omega_using [hr, hl, hi])]
    · rw [(h4 a ha k hk l hl i hi).2, Gs, ifn (by omega_using [hk, hl, hi]), show 64 * (k + 2) + (16 * l + i) - 128 = 64 * k + (16 * l + i) by omega_using []]
  have r5 : s5.gpr .rax = s5.syms tbl := by rw [o5.gpr, o4.gpr, r3, y5, e4]
  refine trow_ok (by decide) (by rw [o6.gpr, e6, r5]) fun s7 ⟨v7, o7, y7⟩ => ?_
  refine WP.mono (Q := fun (s8 : State) => Gz [.r11] s7 s8 ∧ s8.gpr .r11 = 0 ∧ s8.syms = s7.syms)
    (by
      vrund
      exact ⟨⟨⟨fun r hr => by simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl⟩, rfl, fun _ _ => rfl⟩, rfl⟩) fun s8 ⟨g8, z8, y8⟩ => ?_
  refine ⟨Gs L H, ((((((hE.g g1 (by decide)).z o2).z o3).z o4).z o5).z o6).z o7 |>.g g8 (by decide), ⟨?_, fun a ha r hr u hu l hl d hd => ?_, fun e he => ?_⟩, z8,
    fun a ha j hj => ?_, fun j hj => ?_⟩
  · rw [g8.keep.gpr (by decide), o7.gpr, o6.gpr, r5, y8, y7, e6]
  · rw [g8.zlane, o7.lane _ (nx a ha r hr _ (by decide)) l hl]; exact d6 a ha r hr u hu l hl d hd
  · rw [State.zdword, g8.zlane, v7 _ (by omega_using [he])]; exact row4 e he
  · unfold Gs; split
    · exact ((hL _ (by assumption)).2 a ha).1
    · exact ((hL _ (by omega_using [hj])).2 a ha).2
  · unfold Gs halfSum
    by_cases c : j < 128
    · simp only [c, ite_true, halfByte]; exact (hL j c).1.1
    · simp only [c, ite_false, halfByte]; exact (hL (j - 128) (by omega_using [hj])).1.2

/-! ## The sums added to `f` -/

/-- What `pshufb` puts in a byte, for a byte `c` of the selector. -/
def sel (a : BitVec 128) (c : BitVec 8) : BitVec 8 := if c.msb then 0 else byte a (c.extractLsb' 0 4).toNat

/-- The unsigned minimum. -/
def minu (x y : BitVec 32) : BitVec 32 := if x.ult y then x else y

theorem minu_toNat (x y : BitVec 32) : (minu x y).toNat = min x.toNat y.toNat := by
  unfold minu
  split
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; omega_using [h]
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; omega_using [h]

/-- What the code computes of a coefficient `a`, a sum `x` and the bias `b`. -/
theorem red_toNat {x a b Q : BitVec 32} (ha : a.toNat < q) (hx : x.toNat ≤ 9000) (hb : b.toNat ≤ 4096) (hQ : Q.toNat = q) :
    (minu (minu (x + a - b) (x + a - b + Q)) (minu (x + a - b) (x + a - b + Q) - Q)).toNat =
      (a.toNat + x.toNat + q - b.toNat) % q := by
  have e : (x + a - b).toNat = (x.toNat + a.toNat + 4294967296 - b.toNat) % 4294967296 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add]; rw [q_eq] at ha; omega_using [ha, hx, hb]
  generalize x + a - b = r at e ⊢
  rw [minu_toNat, minu_toNat, BitVec.toNat_sub, minu_toNat, BitVec.toNat_add, hQ, e]
  rw [q_eq] at ha ⊢
  simp only [Nat.reducePow]
  rw [Nat.add_comm a.toNat]
  have hv : x.toNat + a.toNat < 8389417 := by omega_using [ha, hx]
  generalize x.toNat + a.toNat = v at e hv ⊢
  generalize b.toNat = c at e hb ⊢
  by_cases hc : c ≤ v
  · have h1 : (v + 4294967296 - c) % 4294967296 = v - c := by omega_using [hc, hv]
    rw [h1, Nat.mod_eq_of_lt (show v - c + 8380417 < 4294967296 by omega_using [hv]),
      Nat.min_eq_left (show v - c ≤ v - c + 8380417 by omega_using [])]
    by_cases hq : 8380417 ≤ v - c
    · rw [show (4294967296 - 8380417 + (v - c)) % 4294967296 = v - c - 8380417 by omega_using [hq, hv],
        Nat.min_eq_right (show v - c - 8380417 ≤ v - c by omega_using [])]
      omega_using [hq, hv, hc]
    · rw [show (4294967296 - 8380417 + (v - c)) % 4294967296 = 4294967296 - 8380417 + (v - c) by omega_using [hq, hv],
        Nat.min_eq_left (show v - c ≤ 4294967296 - 8380417 + (v - c) by omega_using [])]
      omega_using [hq, hv, hc]
  · have h1 : (v + 4294967296 - c) % 4294967296 = 4294967296 - (c - v) := by omega_using [hc, hb]
    rw [h1, show (4294967296 - (c - v) + 8380417) % 4294967296 = 8380417 - (c - v) by omega_using [hc, hb],
      Nat.min_eq_right (show 8380417 - (c - v) ≤ 4294967296 - (c - v) by omega_using [hc, hb]),
      show (4294967296 - 8380417 + (8380417 - (c - v))) % 4294967296 = 4294967296 - (c - v) by omega_using [hc, hb],
      Nat.min_eq_left (show 8380417 - (c - v) ≤ 4294967296 - (c - v) by omega_using [hc, hb])]
    omega_using [hc, hb]

theorem zlane_ext {s s' : State} {r : XReg} (h : ∀ e < 16, s'.zdword r e = s.zdword r e) : ∀ l < 4, s'.zlane r l = s.zlane r l := by
  intro l hl
  have e : ∀ i < 4, dword (s'.zlane r l) i = dword (s.zlane r l) i := fun i hi => by
    have := h (4 * l + i) (by omega_using [hl, hi])
    rwa [State.zdword, State.zdword, show (4 * l + i) / 4 = l by omega_using [hi], show (4 * l + i) % 4 = i by omega_using [hi]] at this
  rw [← ofDwords_dword (s'.zlane r l), ← ofDwords_dword (s.zlane r l), e 0 (by decide), e 1 (by decide), e 2 (by decide),
    e 3 (by decide)]

theorem zOnly_zd {rs : List XReg} {s s' : State} (o : ZOnly rs s s') {r : XReg} (hr : r ∉ rs) : ∀ e < 16, s'.zdword r e = s.zdword r e :=
  fun e he => by rw [State.zdword, State.zdword, o.lane r hr _ (by omega_using [he])]

/-- A byte zero-extended. -/
theorem dword_byte {x : BitVec 128} {d : Nat} (h : ∀ i ∈ [1, 2, 3], byte x (4 * d + i) = 0) :
    (dword x d).toNat = (byte x (4 * d)).toNat := by
  have e : dword x d = (byte x (4 * d)).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    have hd : ∀ k < 4, ∀ r < 8, (dword x d).getLsbD (8 * k + r) = (byte x (4 * d + k)).getLsbD r := fun k hk r hr => by
      simp only [byte, dword, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and,
        decide_eq_true (show 8 * k + r < 32 by omega_using [hk, hr])]
      exact congrArg _ (by omega_using [])
    have := hd (i / 8) (by omega_using [hi]) (i % 8) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this
    rw [this]
    by_cases c : i < 8
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, Nat.add_zero]
    · rw [h (i / 8) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega_using [hi, c]), BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt c)]
      exact BitVec.getLsbD_zero
  rw [e, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (byte x (4 * d)).isLt (by decide))

theorem rows03 : ∀ u < 4, ∀ l < 4, ∀ d < 4, byte (tl u l) (4 * d) = BitVec.ofNat 8 (4 * u + d) ∧ byte (tl u l) (4 * d + 1) = 0x80 ∧
    byte (tl u l) (4 * d + 2) = 0x80 ∧ byte (tl u l) (4 * d + 3) = 0x80 := by decide

theorem sel80 (a : BitVec 128) : sel a 0x80 = 0 := by simp only [sel, show (0x80 : BitVec 8).msb = true by decide, ite_true]

theorem sel_lt (a : BitVec 128) : ∀ i < 16, sel a (BitVec.ofNat 8 i) = byte a i := by
  have h : ∀ i < 16, (BitVec.ofNat 8 i).msb = false ∧ ((BitVec.ofNat 8 i).extractLsb' 0 4).toNat = i := by decide
  exact fun i hi => by rw [sel, (h i hi).1, (h i hi).2]; rfl

/-- The bytes `4 u` to `4 u + 3` of a lane as doublewords. -/
theorem dword_sel (a : BitVec 128) {u l d : Nat} (hu : u < 4) (hl : l < 4) (hd : d < 4) :
    (dword (XBinOp.eval .pshufb a (tl u l)) d).toNat = (byte a (4 * u + d)).toNat := by
  obtain ⟨h0, h1, h2, h3⟩ := rows03 u hu l hl d hd
  have e : ∀ i < 16, byte (XBinOp.eval .pshufb a (tl u l)) i = sel a (byte (tl u l) i) := fun i hi => by
    rw [show XBinOp.eval .pshufb a (tl u l) = ofBytes (fun i => sel a (byte (tl u l) i)) from rfl, byte_ofBytes _ hi]
  rw [dword_byte fun i hi => ?_, e _ (by omega_using [hd]), h0, sel_lt _ _ (by omega_using [hu, hd])]
  rw [e _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega_using [hi, hd])]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · rw [h1, sel80]
  · rw [h2, sel80]
  · rw [h3, sel80]

/-- What the code computes of a coefficient `a`, a sum `x` and `e`, which makes up for the table. -/
theorem redE {x a e Q : BitVec 32} (ha : a.toNat < q) (hx : x.toNat ≤ 765) (he : -4096 ≤ e.toInt ∧ e.toInt ≤ 4096) (hQ : Q.toNat = q) :
    ((minu (minu (x + e + a) (x + e + a + Q)) (minu (x + e + a) (x + e + a + Q) - Q)).toNat : Int) =
      ((a.toNat + x.toNat : Nat) + e.toInt) % (q : Int) := by
  have h1 : x + e + a = (x + e + 4096#32) + a - 4096#32 := by
    rw [BitVec.add_assoc (x + e), BitVec.add_comm 4096#32, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have h2 : ((x + e + 4096#32).toNat : Int) = x.toNat + e.toInt + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (4096#32).toNat = 4096 from rfl]
    have := e.isLt
    rw [BitVec.toInt_eq_toNat_cond] at he ⊢
    split at he <;> rename_i c <;> simp only [c, ite_true, ite_false] <;> omega
  rw [h1, red_toNat ha (by omega) (by decide) hQ, show (4096#32).toNat = 4096 from rfl]
  rw [q_eq] at ha ⊢
  omega

/-- The new coefficients, as integers. -/
def Rs (σ : State) (X : Nat → Nat) (j : Nat) : Int :=
  ((coeffAt σ.mem (fA σ) j).toNat + X j + (coeffAt σ.mem (extA (wA σ) (grp σ)) j).toInt) % (q : Int)

/-- What the end needs: the parameters, and where it may read. -/
structure Ok (σ : State) (n : Nat) (G : Nat → Nat → Nat) : Prop where
  n3 : 0 < n ∧ n ≤ 3
  le : ∀ a < n, ∀ j < 256, G a j ≤ 255
  red : ∀ j < 256, (coeffAt σ.mem (fA σ) j).toNat < q
  ext : ∀ j < 256, -4096 ≤ (coeffAt σ.mem (extA (wA σ) (grp σ)) j).toInt ∧ (coeffAt σ.mem (extA (wA σ) (grp σ)) j).toInt ≤ 4096
  same : ∀ m, Frame [pR (fA σ)] σ.mem m → ∀ j < 256, coeffAt m (extA (wA σ) (grp σ)) j = coeffAt σ.mem (extA (wA σ) (grp σ)) j
  rds : ∀ k < 16, InRegions (σ.rd ++ σ.wr) (coeffAddr (extA (wA σ) (grp σ)) (16 * k)) 64
  wr : pR (fA σ) ∈ σ.wr

/-- The coefficients done after `u` steps, and `m` parts of the next. -/
def Dn (u m i : Nat) : Prop := i % 64 / 16 < u ∨ (i % 64 / 16 = u ∧ i / 64 < m)

instance (u m i : Nat) : Decidable (Dn u m i) := inferInstanceAs (Decidable (_ ∨ _))

/-- After `u` steps, and `m` parts of the next. -/
structure Lo (σ : State) (n : Nat) (G : Nat → Nat → Nat) (u m : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = fA σ
  r8 : s.gpr .r8 = extA (wA σ) (grp σ)
  r11 : s.gpr .r11 = BitVec.ofNat 64 (64 * u)
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sums : ∀ a < n, ∀ r < 4, Od a r (G a) s
  q : ∀ e < 16, (s.zdword .xmm15 e).toNat = q
  fr : Frame [pR (fA σ)] σ.mem s.mem
  co : ∀ i < 256, ((coeffAt s.mem (fA σ) i).toNat : Int) = if Dn u m i then Rs σ (fun j => sumNat (fun a => G a j) n) i else (coeffAt σ.mem (fA σ) i).toNat

theorem ea_ix (s : State) (b : Reg) {r u : Nat} (h : s.gpr .r11 = BitVec.ofNat 64 (64 * u)) : s.ea (ix b (256 * r)) = coeffAddr (s.gpr b) (16 * (4 * r + u)) := by
  simp only [ix, State.ea, h, coeffAddr]
  rw [show BitVec.ofInt 64 ((256 * r : Nat) : Int) = BitVec.ofNat 64 (256 * r) from BitVec.ofInt_natCast .., show (BitVec.ofNat 64 1) = 1#64 from rfl, BitVec.mul_one,
    Offset.add_add]
  exact congrArg (fun x => s.gpr b + BitVec.ofNat 64 x) (by omega_using [])

/-- A block that writes to the registers `rs` alone. -/
structure Rg (rs : List XReg) (s s' : State) : Prop where
  other : ∀ r ∉ rs, ∀ e < 16, s'.zdword r e = s.zdword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Rg.trans {rs rs' : List XReg} {s s' s'' : State} (h : Rg rs s s') (h' : Rg rs' s' s'') : Rg (rs ++ rs') s s'' :=
  ⟨fun r hr e he => by rw [List.mem_append, not_or] at hr; rw [h'.other r hr.2 e he, h.other r hr.1 e he], h'.gpr.trans h.gpr, h'.mem.trans h.mem,
    h'.rd.trans h.rd, h'.wr.trans h.wr⟩

theorem Rg.mono {rs rs' : List XReg} {s s' : State} (h : Rg rs s s') (hs : ∀ r ∈ rs, r ∈ rs') : Rg rs' s s' :=
  { h with other := fun r hr => h.other r fun h' => hr (hs r h') }

theorem Rg.z {rs : List XReg} {s s' : State} (o : ZOnly rs s s') : Rg rs s s' := ⟨fun _ hr => zOnly_zd o hr, o.gpr, o.mem, o.rd, o.wr⟩

theorem Rg.d {d : XReg} {v : Nat → BitVec 32} {s s' : State} (o : DUpd s s' d v) : Rg [d] s s' :=
  ⟨fun r hr => o.other r (by simpa using hr), o.gpr, o.mem, o.rd, o.wr⟩

theorem Rg.od {rs : List XReg} {s s' : State} (o : Rg rs s s') {a r : Nat} {F : Nat → Nat} (hr : rS a r ∉ rs) (h : Od a r F s) : Od a r F s' :=
  fun u hu l hl d hd => by rw [zlane_ext (o.other _ hr) l hl]; exact h u hu l hl d hd

theorem rS_n {a i : Nat} (ha : a < 3) (hi : i < 4) : rS a i ∉ [XReg.xmm12, .xmm13] := fun hr => rS_ne a ha i hi (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr.elim .inl fun h => .inr (.inl h))

/-- Doublewords `16 (4 r + u)` on of the sum `a`. -/
theorem shuf_ok {a r u : Nat} (hu : u < 4) {G : Nat → Nat} {d : XReg} {s : State} (h : Od a r G s) (h14 : ∀ l < 4, s.zlane .xmm14 l = tl u l)
    {is : List Instr} {Q : State → Prop} (k : ∀ s', (∀ e < 16, (s'.zdword d e).toNat = G (16 * (4 * r + u) + e)) ∧ Rg [d] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (zb .vpshufb d (rS a r) .xmm14 :: is)) s Q :=
  zb_ok .vpshufb _ _ _ fun s1 ⟨v1, o1⟩ => k s1 ⟨fun e he => by
    rw [State.zdword, v1 _ (by omega_using [he]), h14 _ (by omega_using [he]), show ZBinOp.vpshufb.sse = .pshufb from rfl,
      dword_sel _ hu (by omega_using [he]) (Nat.mod_lt _ (by decide)), h u hu _ (by omega_using [he]) _ (Nat.mod_lt _ (by decide))]
    exact congrArg G (by omega_using []), Rg.z o1⟩

/-- The sums of sixteen coefficients. -/
theorem sumsZ_ok {n r u : Nat} (hr : r < 4) (hu : u < 4) {G : Nat → Nat → Nat} (hG : ∀ a < n, ∀ j < 256, G a j ≤ 255) (hn : n ≤ 3) {s : State}
    (h : ∀ a < n, Od a r (G a) s) (h14 : ∀ l < 4, s.zlane .xmm14 l = tl u l)
    (h12 : ∀ e < 16, (s.zdword .xmm12 e).toNat = G 0 (16 * (4 * r + u) + e)) : ∀ m < n,
    WP isa (.block ((List.range m).flatMap fun a => [zb .vpshufb .xmm13 (rS (a + 1) r) .xmm14, zb .vpaddd .xmm12 .xmm12 .xmm13])) s fun s' =>
      (∀ e < 16, (s'.zdword .xmm12 e).toNat = sumNat (fun a => G a (16 * (4 * r + u) + e)) (m + 1)) ∧ Rg [.xmm12, .xmm13] s s'
  | 0, _ => WP.block_nil ⟨fun e he => by rw [h12 e he]; simp only [sumNat, Nat.zero_add], fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (sumsZ_ok hr hu hG hn h h14 h12 m (by omega_using [hm])) fun s1 ⟨v1, o1⟩ => ?_
    have ha : m + 1 < 3 := by omega_using [hm, hn]
    refine shuf_ok (d := .xmm13) (G := G (m + 1)) hu (o1.od (rS_n ha hr) (h _ hm)) (fun l hl => by
      rw [zlane_ext (o1.other _ (by decide)) l hl, h14 l hl]) fun s2 ⟨v2, o2⟩ => ?_
    refine wp_zop (upd_addd s2 .xmm12 .xmm12 .xmm13) fun s3 u3 => WP.block_nil ⟨fun e he => ?_, ((o1.trans o2).trans (Rg.d u3)).mono (by decide)⟩
    have b : ∀ k ≤ m + 1, sumNat (fun a => G a (16 * (4 * r + u) + e)) k ≤ 255 * k := by
      intro k hk
      induction k with
      | zero => exact Nat.le_refl 0
      | succ k ih => have := ih (by omega_using [hk]); have := hG k (by omega_using [hk, hm]) (16 * (4 * r + u) + e) (by omega_using [hr, hu, he]); simp only [sumNat]; omega
    have b1 := b _ (Nat.le_refl _)
    have b2 := hG _ hm (16 * (4 * r + u) + e) (by omega_using [hr, hu, he])
    rw [u3.val e he, BitVec.toNat_add, o2.other _ (by decide) e he, v1 e he, v2 e he]
    exact Nat.mod_eq_of_lt (by omega_using [b1, b2, ha])

theorem out_eq (n r : Nat) : out n r = zb .vpshufb .xmm12 (rS 0 r) .xmm14 ::
    ((List.range (n - 1)).flatMap (fun a => [zb .vpshufb .xmm13 (rS (a + 1) r) .xmm14, zb .vpaddd .xmm12 .xmm12 .xmm13]) ++
      (([.vmovdqu32Load .xmm13 (ix .r8 (256 * r))] : List Instr) ++ (zb .vpaddd .xmm12 .xmm12 .xmm13 ::
        (([.vmovdqu32Load .xmm13 (ix .rdi (256 * r))] : List Instr) ++ (zb .vpaddd .xmm12 .xmm12 .xmm13 ::
        zb .vpaddd .xmm13 .xmm12 .xmm15 :: zb .vpminud .xmm12 .xmm12 .xmm13 :: zb .vpsubd .xmm13 .xmm12 .xmm15 ::
        zb .vpminud .xmm12 .xmm12 .xmm13 :: ([.vmovdqu32Store (ix .rdi (256 * r)) .xmm12] : List Instr)))))) := rfl

theorem out_ok {n : Nat} {G : Nat → Nat → Nat} (hO : Ok σ n G) {u r : Nat} (hu : u < 4) (hr : r < 4) {s : State} (h : Lo σ n G u r s)
    (h14 : ∀ l < 4, s.zlane .xmm14 l = tl u l) : WP isa (.block (out n r)) s fun s' => Lo σ n G u (r + 1) s' ∧ (∀ l < 4, s'.zlane .xmm14 l = tl u l) ∧ s'.gpr = s.gpr := by
  obtain ⟨n0, n3⟩ := hO.n3
  have hj : 4 * r + u < 16 := by omega_using [hu, hr]
  rw [out_eq]
  refine shuf_ok (d := .xmm12) hu (h.sums 0 n0 r hr) h14 fun s1 ⟨v1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sumsZ_ok hr hu hO.le n3 (fun a ha => o1.od (fun h' => rS_n (Nat.lt_of_lt_of_le ha n3) hr (by simp only [List.mem_singleton] at h'; rw [h']; decide)) (h.sums a ha r hr))
    (fun l hl => by rw [zlane_ext (o1.other _ (by decide)) l hl, h14 l hl]) v1 (n - 1) (by omega_using [n0])) fun s2 ⟨v2, o2⟩ => ?_
  rw [Nat.sub_add_cancel n0] at v2
  have o12 := o1.trans o2
  rw [WP.block_append_iff]
  refine WP.mono (zloadR_ok (d := .xmm13) (p := extA (wA σ) (grp σ)) (j := 4 * r + u) (by rw [ea_ix s2 .r8 (by rw [o12.gpr, h.r11]), o12.gpr, h.r8])
    (by rw [o12.rd, o12.wr, h.rd, h.wr]; exact hO.rds _ hj)) fun s3 u3 => ?_
  refine wp_zop (upd_addd s3 .xmm12 .xmm12 .xmm13) fun s4 u4 => ?_
  have o4 := (o12.trans (Rg.d u3)).trans (Rg.d u4)
  rw [WP.block_append_iff]
  refine WP.mono (zload_ok (d := .xmm13) (p := fA σ) hj (by rw [ea_ix s4 .rdi (by rw [o4.gpr, h.r11]), o4.gpr, h.rdi])
    (by rw [o4.rd, o4.wr, h.rd, h.wr]; exact List.mem_append_right _ hO.wr)) fun s5 u5 => ?_
  refine wp_zop (upd_addd s5 .xmm12 .xmm12 .xmm13) fun s6 u6 => wp_zop (upd_addd s6 .xmm13 .xmm12 .xmm15) fun s7 u7 =>
    wp_zop (upd_minud s7 .xmm12 .xmm12 .xmm13) fun s8 u8 => wp_zop (upd_subd s8 .xmm13 .xmm12 .xmm15) fun s9 u9 =>
    wp_zop (upd_minud s9 .xmm12 .xmm12 .xmm13) fun s10 u10 => ?_
  have oA : Rg [.xmm12, .xmm13] s s10 := (((((((o4.trans (Rg.d u5)).trans (Rg.d u6)).trans (Rg.d u7)).trans (Rg.d u8)).trans (Rg.d u9)).trans (Rg.d u10))).mono (by decide)
  have m2 : s2.mem = s.mem := o12.mem
  have m4 : s4.mem = s.mem := o4.mem
  have q6 : ∀ e < 16, s6.zdword .xmm15 e = s.zdword .xmm15 e := ((o4.trans (Rg.d u5)).trans (Rg.d u6)).other _ (by decide)
  have v6 : ∀ e < 16, s6.zdword .xmm12 e = s2.zdword .xmm12 e + coeffAt s.mem (extA (wA σ) (grp σ)) (16 * (4 * r + u) + e) + coeffAt s.mem (fA σ) (16 * (4 * r + u) + e) := fun e he => by
    rw [u6.val e he, u5.other _ (by decide) e he, u5.val e he, u4.val e he, u3.other _ (by decide) e he, u3.val e he, m2, m4]
  have vA : ∀ e < 16, s10.zdword .xmm12 e = minu (minu (s6.zdword .xmm12 e) (s6.zdword .xmm12 e + s.zdword .xmm15 e))
      (minu (s6.zdword .xmm12 e) (s6.zdword .xmm12 e + s.zdword .xmm15 e) - s.zdword .xmm15 e) := fun e he => by
    rw [u10.val e he, u9.other _ (by decide) e he, u9.val e he, u8.val e he, u8.other .xmm15 (by decide) e he, u7.other _ (by decide) e he, u7.val e he,
      u7.other .xmm15 (by decide) e he, q6 e he]
    rfl
  refine WP.mono (zstore_ok (p := fA σ) (j := 4 * r + u) hj (by rw [ea_ix s10 .rdi (by rw [oA.gpr, h.r11]), oA.gpr, h.rdi]) (by rw [oA.wr, h.wr]; exact hO.wr))
    fun t ⟨kt, _, zt, ft, ct⟩ => ?_
  have gt : t.gpr = s.gpr := by funext x; rw [kt.gpr List.not_mem_nil, oA.gpr]
  have zz : ∀ x ∉ [XReg.xmm12, .xmm13], ∀ e < 16, t.zdword x e = s.zdword x e := fun x hx e he => by rw [zt, oA.other x hx e he]
  refine ⟨⟨by rw [gt, h.rdi], by rw [gt, h.r8], by rw [gt, h.r11], by rw [kt.2.1, oA.rd, h.rd], by rw [kt.2.2, oA.wr, h.wr], fun a ha k hk x hx l hl d hd => ?_,
    fun e he => by rw [zz _ (by decide) e he]; exact h.q e he, ?_, fun i hi => ?_⟩, fun l hl => by rw [zlane_ext (zz _ (by decide)) l hl, h14 l hl], gt⟩
  · rw [zlane_ext (zz _ (rS_n (Nat.lt_of_lt_of_le ha n3) hk)) l hl]; exact h.sums a ha k hk x hx l hl d hd
  · rw [oA.mem] at ft; exact h.fr.trans ft
  · rw [ct i hi, oA.mem]
    by_cases e : i / 16 = 4 * r + u
    · have e1 : 16 * (4 * r + u) + i % 16 = i := by omega_using [e]
      have hm := Nat.mod_lt i (show 0 < 16 by decide)
      have nd : ¬ Dn u r i := by unfold Dn; omega_using [e, hu]
      have yd : Dn u (r + 1) i := by unfold Dn; omega_using [e, hu]
      have ci := h.co i hi
      rw [ifn nd] at ci
      have ci' : (coeffAt s.mem (fA σ) i).toNat = (coeffAt σ.mem (fA σ) i).toNat := Int.ofNat.inj ci
      have sx := v2 _ hm
      rw [e1] at sx
      have b : sumNat (fun a => G a i) n ≤ 765 := by
        have b0 := hO.le
        obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega_using [n0, n3]
        · have x := b0 0 (by decide) i hi; simp only [sumNat]; omega_using [x]
        · have x := b0 0 (by decide) i hi; have y := b0 1 (by decide) i hi; simp only [sumNat]; omega_using [x, y]
        · have x := b0 0 (by decide) i hi; have y := b0 1 (by decide) i hi; have z := b0 2 (by decide) i hi; simp only [sumNat]; omega_using [x, y, z]
      rw [ifp e, ifp yd, vA _ hm, v6 _ hm, e1, hO.same _ h.fr i hi, redE (by rw [ci']; exact hO.red i hi) (by rw [sx]; exact b) (hO.ext i hi) (h.q _ hm), sx, ci', Rs, Int.natCast_add]
    · rw [ifn e, h.co i hi]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      unfold Dn; omega_using [e, hu]

/-! ## The end's loop -/

theorem Lo.next {n : Nat} {G : Nat → Nat → Nat} {u : Nat} {s s' : State} (h : Lo σ n G u 4 s) (o : Gz [.r11] s s') (h11 : s'.gpr .r11 = BitVec.ofNat 64 (64 * (u + 1))) :
    Lo σ n G (u + 1) 0 s' :=
  ⟨by rw [o.keep.gpr (by decide), h.rdi], by rw [o.keep.gpr (by decide), h.r8], h11, by rw [o.keep.2.1, h.rd], by rw [o.keep.2.2, h.wr],
    fun a ha r hr u hu l hl d hd => by rw [o.zlane]; exact h.sums a ha r hr u hu l hl d hd, fun e he => by rw [State.zdword, o.zlane]; exact h.q e he,
    by rw [o.mem]; exact h.fr, fun i hi => by
      rw [o.mem, h.co i hi]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      unfold Dn; omega_using [hi]⟩

theorem outs4_ok {n : Nat} {G : Nat → Nat → Nat} (hO : Ok σ n G) {u : Nat} (hu : u < 4) {s : State} (h : Lo σ n G u 0 s) (h14 : ∀ l < 4, s.zlane .xmm14 l = tl u l) :
    ∀ r ≤ 4, WP isa (.block ((List.range r).flatMap (out n))) s fun s' => Lo σ n G u r s' ∧ (∀ l < 4, s'.zlane .xmm14 l = tl u l) ∧ s'.gpr = s.gpr
  | 0, _ => WP.block_nil ⟨h, h14, rfl⟩
  | r + 1, hr => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    exact WP.mono (outs4_ok hO hu h h14 r (by omega_using [hr])) fun s1 ⟨h1, c1, g1⟩ =>
      WP.mono (out_ok hO hu (by omega_using [hr]) h1 c1) fun s2 ⟨h2, c2, g2⟩ => ⟨h2, c2, g2.trans g1⟩

/-- After `u` steps. -/
structure LoS (σ : State) (n : Nat) (G : Nat → Nat → Nat) (u : Nat) (s : State) : Prop where
  lo : Lo σ n G u 0 s
  rax : s.gpr .rax = s.syms tbl

theorem outs_ok {n : Nat} {G : Nat → Nat → Nat} (hO : Ok σ n G) {u : Nat} (hu : u < 4) {s : State} (h : LoS σ n G u s) :
    WP isa (.block (outs n)) s fun s' => LoS σ n G (u + 1) s' ∧ s'.zf = some (decide (u + 1 = 4)) := by
  refine WP.mono_syms (Q := fun (s' : State) => Lo σ n G (u + 1) 0 s' ∧ s'.gpr .rax = s.gpr .rax ∧ s'.zf = some (decide (u + 1 = 4))) ?_
    fun s' ⟨h1, h2, h3⟩ y => ⟨⟨h1, by rw [h2, y, h.rax]⟩, h3⟩
  refine trowO_ok (d := .xmm14) (m := { base := .rax, index := some .r11 }) (k := u) (by omega_using [hu]) h.rax ?_ fun s1 ⟨v1, o1, y1⟩ => ?_
  · simp only [State.ea, h.lo.r11]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.mul_one]
  have hL : Lo σ n G u 0 s1 := ⟨by rw [o1.gpr, h.lo.rdi], by rw [o1.gpr, h.lo.r8], by rw [o1.gpr, h.lo.r11], by rw [o1.rd, h.lo.rd], by rw [o1.wr, h.lo.wr],
    fun a ha r hr => (Rg.z o1).od (fun h' => rS_ne a (Nat.lt_of_lt_of_le ha hO.n3.2) r hr (by rw [List.mem_singleton.mp h']; decide)) (h.lo.sums a ha r hr),
    fun e he => by rw [zOnly_zd o1 (by decide) e he]; exact h.lo.q e he, by rw [o1.mem]; exact h.lo.fr, by rw [o1.mem]; exact h.lo.co⟩
  rw [WP.block_append_iff]
  refine WP.mono (outs4_ok hO hu hL v1 4 (Nat.le_refl 4)) fun s2 ⟨h2, _, g2⟩ => ?_
  have hz : ∀ u < 4, (BitVec.ofNat 64 (64 * u) + 64#64 - 256#64 == 0#64) = decide (u + 1 = 4) := by decide
  refine WP.mono (Q := fun (s3 : State) => Gz [.r11] s2 s3 ∧ s3.gpr .r11 = s2.gpr .r11 + 64#64 ∧ s3.zf = some (s2.gpr .r11 + 64#64 - 256#64 == 0#64))
    (by
      vrund
      refine ⟨⟨⟨fun r hr => ?_, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, ?_⟩
      · simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]
      · rw [show BitVec.signExtend 64 (64 : BitVec 32) = 64#64 by decide, show BitVec.signExtend 64 (256 : BitVec 32) = 256#64 by decide]; exact ⟨rfl, rfl⟩) fun s3 ⟨g3, r3, z3⟩ => ⟨h2.next g3 ?_, ?_, ?_⟩
  · rw [r3, h2.r11, Nat.mul_succ]; exact (BitVec.ofNat_add ..).symm
  · rw [g3.keep.gpr (by decide), g2, o1.gpr]
  · rw [z3, h2.r11, hz u hu]

theorem outsLoop_ok {n : Nat} {G : Nat → Nat → Nat} (hO : Ok σ n G) {s : State} (h : LoS σ n G 0 s) : WP isa (.loop (.block (outs n)) .ne) s (LoS σ n G 4) := by
  refine WP.loop (M := isa) (fun k s => ∃ u, k = 4 - u ∧ u < 4 ∧ LoS σ n G u s) ?_ 4 s ⟨0, rfl, by decide, h⟩
  rintro k s ⟨u, rfl, hu, hs⟩
  refine WP.mono (outs_ok hO hu hs) fun s' ⟨h', hz⟩ => ?_
  have hev : isa.eval .ne s' = some (!decide (u + 1 = 4)) := by simp only [eval, hz, Option.map_some]
  by_cases e : u + 1 = 4
  · exact .inl ⟨by rw [hev, decide_eq_true e]; rfl, e ▸ h'⟩
  · exact .inr ⟨by rw [hev, decide_eq_false e]; rfl, 4 - (u + 1), by omega_using [hu], u + 1, rfl, by omega_using [hu, e], h'⟩

/-! ## Correctness -/

/-- `vg_mldsa_add_windows_avx512(f = rdi, w = rsi, e = rdx, tau = rcx, group = r8, bias = r9)`. -/
def adHK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 3424⟩, ⟨s.gpr .rdx, 768⟩] ∧ s.wr = [pR (s.gpr .rdi)] ∧
    (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rsi, 3424⟩ ∧ (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rdx, 768⟩ ∧ (retR s).Disjoint (pR (s.gpr .rdi)) ∧
    HalfPre s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx).toNat (s.gpr .r8).toNat
  post s s' := ∀ j < 256, ((coeffAt s'.mem (s.gpr .rdi) j).toNat : Int) =
    ((coeffAt s.mem (s.gpr .rdi) j).toNat + halfSum s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx).toNat j +
      (coeffAt s.mem (extA (s.gpr .rsi) (s.gpr .r8).toNat) j).toInt) % (q : Int)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .rsi) (4 * (s₁.gpr .rcx).toNat)) =
      Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .rsi) (4 * (s₂.gpr .rcx).toNat))

/-- The `η` that `group` means. -/
def etaOf (g : Nat) : Nat := if g < 16 then 4 else 2

theorem etaOf_or (g : Nat) : etaOf g = 2 ∨ etaOf g = 4 := by unfold etaOf; split <;> simp

theorem preOf (h : adHK.pre σ) : Pre σ (etaOf (grp σ)) := by
  obtain ⟨hr, hw, _, _, _, hp⟩ := h
  rcases hp.fits with ⟨h16, h4, h60, hm, hn⟩ | ⟨h16, h3, h49, hm⟩
  · rw [etaOf, ifn (Nat.not_lt.mpr h16)]
    refine ⟨hr, hw, h4, ?_, hm, hp.off, fun _ => hn⟩
    show (σ.gpr .rcx).toNat / 4 ≤ 16
    omega_using [h60]
  · rw [etaOf, ifp h16]
    refine ⟨hr, hw, h3, ?_, ?_, hp.off, fun h => absurd h (by decide)⟩
    · show (σ.gpr .rcx).toNat / 3 ≤ 16
      omega_using [h49]
    · show (σ.gpr .rcx).toNat % 3 = 0 ∨ (σ.gpr .rcx).toNat % 3 = 1
      omega_using [hm]

theorem ext_in (g : Nat) : ∃ o, extA (wA σ) g = wA σ + BitVec.ofNat 64 o ∧ o ≤ 2400 := by
  unfold extA; split
  · exact ⟨_, rfl, by decide⟩
  · exact ⟨_, rfl, by decide⟩

theorem okOf (h : adHK.pre σ) {n : Nat} (hn : 0 < n ∧ n ≤ 3) {G : Nat → Nat → Nat} (hG : ∀ a < n, ∀ j < 256, G a j ≤ 255) : Ok σ n G := by
  obtain ⟨hr, hw, hd, _, _, hp⟩ := h
  obtain ⟨o, eo, ho⟩ := ext_in (σ := σ) (grp σ)
  refine ⟨hn, hG, hp.red, hp.ext, fun m hm j hj => ?_, fun k hk => ⟨⟨wA σ, 3424⟩, by rw [hr]; simp, ?_⟩, by rw [hw]; exact List.mem_singleton_self _⟩
  · rw [coeffAt_eq, coeffAt_eq, eo, coeffAddr, Offset.add_add]
    exact hm.readW (Offset.contains_base (wA σ) (n := 4) (k := 3424) (by omega_using [hj, ho]) (by omega_using [hj, ho]))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.symm) (by decide)
  · rw [eo, coeffAddr, Offset.add_add]
    exact Offset.contains_base (wA σ) (n := 64) (k := 3424) (by omega_using [hk, ho]) (by omega_using [hk, ho])

/-- The post-condition, with the frame. -/
def Post (s s' : State) : Prop := adHK.post s s' ∧ Frame [pR (s.gpr .rdi)] s.mem s'.mem

theorem endOk (hs : adHK.pre σ) {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (h : Fin (σ := σ) η s) :
    WP isa (.seq (.block (mid (nS η))) (.loop (.block (outs (nS η))) .ne)) s (Post σ) := by
  refine WP.seq (WP.mono (mid_ok hη h) fun s1 ⟨G, hE, hM, h11, hG, hS⟩ => ?_)
  have hO : Ok σ (nS η) G := okOf hs (by rcases hη with rfl | rfl <;> decide) hG
  have hL : Lo σ (nS η) G 0 0 s1 := ⟨hE.rdi, hE.r8, h11, hE.rd, hE.wr, hM.sums, hM.q, by rw [hE.mem]; exact Frame.refl _ _,
    fun i _ => by rw [ifn (by unfold Dn; omega_using []), hE.mem]⟩
  refine WP.mono (outsLoop_ok hO ⟨hL, hM.rax⟩) fun s2 h2 => ⟨fun j hj => ?_, h2.lo.fr⟩
  rw [h2.lo.co j hj, ifp (by unfold Dn; omega_using []), Rs, hS j hj]

theorem body_ok (hs : adHK.pre σ) : WP isa (body (etaOf (grp σ)) (nS (etaOf (grp σ)))) σ (Post σ) :=
  WP.seq (WP.mono (init_ok (etaOf_or _) σ) fun _ h => WP.seq (WP.mono (windowsSum_ok (etaOf_or _) (preOf hs) h) fun _ h' => endOk hs (etaOf_or _) h'))

/-- After the comparison. -/
structure Cmp (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  cf : s'.cf = some (decide (grp s < 16))

theorem cmp_ok (s : State) : WP isa (.block [.alu .cmp .r8 (.imm 16)]) s (Cmp s) := by
  vrund
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Cmp.pre {s s' : State} (h : Cmp s s') (hs : adHK.pre s) : adHK.pre s' := by
  simp only [adHK, retR] at hs ⊢
  rw [h.gpr, h.mem, h.rd, h.wr]; exact hs

theorem Cmp.post {s s' t : State} (h : Cmp s s') (hs : Post s' t) : Post s t := by
  simp only [Post, adHK] at hs ⊢
  rw [h.gpr, h.mem] at hs; exact hs

theorem vz_ok (s : State) : WP isa (.block [.vop .vzeroupper]) s fun s' => s'.mem = s.mem := by
  vrund; rfl

theorem correct (hk : Code.allInstrs (writesIn [.rax, .rcx, .rsi, .r8, .r9, .r10, .r11]) addWindows = true) (hctl : ctlOk addWindows = true)
    (s : State) (hs : adHK.pre s) : ∃ t s', Exec isa addWindows s t s' ∧ abiPreserved s s' ∧ adHK.post s s' := by
  have hW : WP isa addWindows s (Post s) := by
    refine WP.seq (WP.mono (cmp_ok s) fun s1 h1 => WP.seq (WP.mono (Q := Post s1) ?_ fun s2 h2 => WP.mono (vz_ok s2) fun s3 h3 => ?_))
    · have hb := body_ok (h1.pre hs)
      have eg : grp s1 = grp s := by rw [grp, h1.gpr]
      refine WP.ite (M := isa) (decide (grp s < 16)) (by simp only [eval, h1.cf]) (fun hz => ?_) fun hz => ?_
      · rw [eg, etaOf, ifp (of_decide_eq_true hz)] at hb; exact hb
      · rw [eg, etaOf, ifn (of_decide_eq_false hz)] at hb; exact hb
    · refine h1.post ?_
      simp only [Post, adHK] at h2 ⊢
      rw [h3]; exact h2
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rcx, .rsi, .r8, .r9, .r10, .r11] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using hs.2.2.2.2.1)), hP⟩


/-! ## Constant time -/

theorem off_pub {σ₁ σ₂ : State} (h : adHK.pub σ₁ σ₂) {i : Nat} (hi : i < tau σ₁) : off σ₁ i = off σ₂ i := by
  have hi : i < (σ₁.gpr .rcx).toNat := hi
  obtain ⟨_, h2, _, h4, _, _, _, hb⟩ := h
  rw [← h4, ← h2, Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  have hb := List.map_inj_left.mp hb
  refine congrArg BitVec.toNat ?_
  rw [coeffAt_eq, coeffAt_eq, ← show wA σ₁ = wA σ₂ from h2]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

/-- The initial states, for one number of windows and one `η`. -/
def PreN (τ η : Nat) (σ : State) : Prop := adHK.pre σ ∧ tau σ = τ ∧ etaOf (grp σ) = η

theorem PreN.pre {τ η : Nat} (h : PreN τ η σ) : Pre σ η := by have := preOf h.1; rwa [h.2.2] at this

section
variable {τ η : Nat} (hη : η = 2 ∨ η = 4)
include hη

/-- The addresses of `N` windows, and code that reads at them. -/
theorem win_ct {m N : Nat} (hN : N = step η ∨ N = left η) (hm : m + N ≤ τ) {is : List Instr}
    (h0 : ∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rsi]) (.block (ptrs N)) hc).isSome = true)
    (h1 : ∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs ((List.range N).map wR)) (.block is) hc).isSome = true) :
    RelCT isa (Rel2 (PreN τ η) adHK.pub fun σ s => Env σ s ∧ s.gpr .rsi = coeffAddr (wA σ) m) (.seq (.block (ptrs N)) (.block is)) fun _ _ => True := by
  have hc := step_cases hη
  refine RelCT.seq (relInv (I' := fun σ s => ∀ i < N, s.gpr (wR i) = eA σ + BitVec.ofNat 64 (off σ (m + i)))
    (fun σ s hp h => WP.mono (ptrs_ok hp.pre (N := N) (m := m) (by omega_using [hc, hN]) (by rw [hp.2.1]; exact hm) (Pre.le67 hη hp.pre) h.1 h.2 N (Nat.le_refl _)) fun _ h' => h'.1)
    (taintEx [.rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) h0)) (taintEx _ (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) h1)
  · rw [List.mem_singleton.mp hr, h₁.2, h₂.2, wA, wA, q.2.1]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hi := List.mem_range.mp hi
    rw [h₁ i hi, h₂ i hi, off_pub q (by rw [p₁.2.1]; omega_using [hi, hm]), eA, eA, q.2.2.1]

end

theorem trs : ∀ η, η = 2 ∨ η = 4 →
    ((∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rsi]) (.block (ptrs (step η))) hc).isSome = true) ∧
     (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs ((List.range (step η)).map wR)) (.block (adds η ++ next (step η))) hc).isSome = true)) ∧
    ((∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rsi]) (.block (ptrs (left η))) hc).isSome = true) ∧
     (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs ((List.range (left η)).map wR)) (.block (addsLeft η)) hc).isSome = true)) ∧
    ((∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block (args ++ init (nS η))) hc).isSome = true) ∧
     (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rdi, .r8]) (.seq (.block (mid (nS η))) (.loop (.block (outs (nS η))) .ne)) hc).isSome = true)) := by
  rintro η (rfl | rfl)
  · exact ⟨⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩, ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩
  · exact ⟨⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩, ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem small_tr : (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block []) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block [.alu .test .r10 (.reg .r10)]) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block [.alu .cmp .r8 (.imm 16)]) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block [.vop .vzeroupper]) hc).isSome = true) :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

section
variable {τ η : Nat} (hη : η = 2 ∨ η = 4)
include hη

theorem loop_ct (h0 : 0 < τ / step η) : RelCT isa (Rel2 (PreN τ η) adHK.pub fun σ s => Gr σ η 0 s) (.loop (.seq (.block (ptrs (step η))) (.block (adds η ++ next (step η)))) .ae)
    (Rel2 (PreN τ η) adHK.pub fun σ s => Gr σ η (τ / step η) s) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ t, (k = τ / step η - t ∧ t < τ / step η) ∧ Rel2 (PreN τ η) adHK.pub (fun σ s => Gr σ η t s) s₁ s₂)
    (fun k => RelCT.exists_ fun t => ?_) (τ / step η)) (fun s₁ s₂ h => ⟨0, ⟨rfl, h0⟩, h⟩) fun _ _ h => h
  by_cases ht : k = τ / step η - t ∧ t < τ / step η
  swap
  · exact RelCT.of_false fun _ _ h => ht h.1
  obtain ⟨rfl, ht⟩ := ht
  have hs : 0 < step η := by have := step_cases hη; omega_using [this]
  have hdm := Nat.div_add_mod τ (step η)
  have hml := Nat.mod_lt τ hs
  have hm : step η * t + step η ≤ τ := by
    have := Nat.mul_le_of_le_div _ _ _ (Nat.succ_le_of_lt ht)
    rwa [Nat.succ_mul, Nat.mul_comm] at this
  refine RelCT.mono (relInv (Pre := PreN τ η) (Pub := adHK.pub) (I := fun σ s => Gr σ η t s)
    (I' := fun σ s => Gr σ η (t + 1) s ∧ s.cf = some (decide (τ - step η * (t + 1) < step η)))
    (fun σ s hp h => by have := step_ok hη hp.pre (by rw [hp.2.1]; exact ht) h; rwa [hp.2.1] at this)
    (RelCT.mono (win_ct hη (.inl rfl) hm (trs η hη).1.1 (trs η hη).1.2) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁.env, h₁.rsi⟩, h₂.env, h₂.rsi⟩) fun _ _ h => h)) (fun _ _ h => h.2) fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, z₁⟩, h₂, z₂⟩ => ?_
  have ev : ∀ s : State, s.cf = some (decide (τ - step η * (t + 1) < step η)) → isa.eval .ae s = some (!decide (τ - step η * (t + 1) < step η)) :=
    fun s h => by simp only [eval, h, Option.map_some]
  refine ⟨by rw [ev _ z₁, ev _ z₂], fun hc => ?_, fun hc => ?_⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : t + 1 = τ / step η := by
      refine Nat.le_antisymm ht (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr ?_))
      rw [Nat.succ_mul, Nat.mul_comm]; omega_using [hc]
    rw [this] at h₁ h₂
    exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    refine ⟨τ / step η - (t + 1), by omega_using [ht], t + 1, ⟨rfl, ?_⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
    refine (Nat.le_div_iff_mul_le hs).mpr ?_
    rw [Nat.succ_mul, Nat.mul_comm]; omega_using [hc, hs]

theorem windowsSum_ct : RelCT isa (Rel2 (PreN τ η) adHK.pub fun σ s => Gr σ η 0 s) (windowsSum η) fun _ _ => True := by
  by_cases hτ : step η ≤ τ ∧ τ ≤ 67 ∧ (τ % step η = 0 ∨ τ % step η = left η)
  swap
  · refine RelCT.of_false fun _ _ ⟨σ₁, _, p₁, _⟩ => hτ ?_
    have hp := p₁.pre
    have h1 := hp.lo; have h2 := Pre.le67 hη hp; have h3 := hp.left
    rw [p₁.2.1] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨hlo, h67, hl⟩ := hτ
  have hc := step_cases hη
  have hs : 0 < step η := by omega_using [hc]
  have hdm := Nat.div_add_mod τ (step η)
  have hml := Nat.mod_lt τ hs
  have hr : τ - step η * (τ / step η) = τ % step η := by omega_using [hdm]
  refine RelCT.seq (loop_ct hη (Nat.div_pos hlo hs)) (RelCT.seq (relInv
    (I' := fun σ s => (Env σ s ∧ s.gpr .rsi = coeffAddr (wA σ) (step η * (τ / step η))) ∧ s.zf = some (decide (τ % step η = 0))) (fun σ s hp h => ?_)
    (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) small_tr.2.1)) (RelCT.ite (fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ?_)
      (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) small_tr.1) ?_))
  · refine WP.mono (Q := fun (s2 : State) => Gz [] s s2 ∧ s2.zf = some (s.gpr .r10 == 0))
      (by vrund; exact ⟨Gz.of (by gonlyd) rfl rfl, by rw [BitVec.and_self]⟩) fun s2 ⟨g2, z2⟩ => ⟨⟨h.env.g g2 (by decide), by rw [g2.keep.gpr (by decide), h.rsi]⟩, ?_⟩
    rw [z2, h.r10, hp.2.1, hr, ofNat64_beq_zero (by omega_using [hml, hc])]
  · show isa.eval .e s₁ = isa.eval .e s₂
    simp only [eval, h₁.2, h₂.2]
  · by_cases hz : τ % step η = 0
    · refine RelCT.of_false fun s₁ _ ⟨⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩, he⟩ => ?_
      rw [show isa.eval .e s₁ = s₁.zf from rfl, h₁.2, decide_eq_true hz] at he
      exact absurd he (by decide)
    · exact RelCT.mono (win_ct hη (.inr rfl) (Nat.le_of_eq (by rw [← hl.resolve_left hz]; exact hdm)) (trs η hη).2.1.1 (trs η hη).2.1.2)
        (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩) fun _ _ h => h

theorem body_ct : RelCT isa (Rel2 (PreN τ η) adHK.pub fun σ s => s = σ) (body η (nS η)) fun _ _ => True := by
  refine RelCT.seq (relInv (fun σ s _ h => by rw [h]; exact init_ok hη σ) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (trs η hη).2.2.1))
    (RelCT.seq (relInv (fun σ s hp h => windowsSum_ok hη hp.pre h) (windowsSum_ct hη)) (taintEx [.rdi, .r8] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (trs η hη).2.2.2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [h₁.1.rdi, h₂.1.rdi, fA, fA, q.1]
  · rw [h₁.1.r8, h₂.1.r8, wA, wA, grp, grp, q.2.1, q.2.2.2.2.1]

end

theorem ct : ConstantTime isa adHK.pre adHK.pub addWindows := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (fun σ s _ h => by rw [h]; exact cmp_ok σ)
    (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) small_tr.2.2.1)) (RelCT.seq (R := fun _ _ => True) (RelCT.ite (fun s₁ s₂ hR => ?_) ?_ ?_)
      (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) small_tr.2.2.2)))
  · obtain ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ := hR
    show s₁.cf = s₂.cf
    simp only [h₁.cf, h₂.cf, grp, q.2.2.2.2.1]
  all_goals
    refine RelCT.mono (P := fun s₁ s₂ => ∃ τ, Rel2 (PreN τ _) adHK.pub (fun σ s => s = σ) s₁ s₂) (RelCT.exists_ fun τ => body_ct (by decide))
      (fun s₁ s₂ ⟨⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩, he⟩ => ?_) fun _ _ h => h
    have q8 : s₂.gpr .r8 = s₁.gpr .r8 := by rw [h₁.gpr, h₂.gpr, q.2.2.2.2.1]
    have q1 : s₂.gpr .rcx = s₁.gpr .rcx := by rw [h₁.gpr, h₂.gpr, q.2.2.2.1]
    rw [show isa.eval .b s₁ = s₁.cf from rfl, h₁.cf, Option.some.injEq] at he
    have hg : grp s₁ = grp σ₁ := by rw [grp, h₁.gpr]
    refine ⟨tau s₁, s₁, s₂, ⟨h₁.pre p₁, rfl, ?_⟩, ⟨h₂.pre p₂, by rw [tau, q1], ?_⟩, ?_, rfl, rfl⟩
    · rw [hg]; simp only [etaOf, decide_eq_true_eq, decide_eq_false_iff_not] at he ⊢; simp only [he, ite_true, ite_false]
    · rw [grp, q8, show (s₁.gpr .r8).toNat = grp σ₁ from hg]; simp only [etaOf, decide_eq_true_eq, decide_eq_false_iff_not] at he ⊢; simp only [he, ite_true, ite_false]
    · simp only [adHK] at q ⊢
      rw [h₁.gpr, h₂.gpr, h₁.mem, h₂.mem]; exact q

theorem checks : Code.allInstrs (writesIn [.rax, .rcx, .rsi, .r8, .r9, .r10, .r11]) addWindows = true ∧ ctlOk addWindows = true := by
  decide +kernel

/-- Bytes that meet the precondition. -/
def satH : State where
  gpr r := match r with | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 3 | .r8 => 1 | .r9 => 0 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun _ => 0
  rd := [⟨0x2000, 3424⟩, ⟨0x3000, 768⟩]
  wr := [⟨0x1000, 1024⟩]

theorem coeff0 (p : Addr) (i : Nat) : coeffAt (fun _ => 0) p i = 0 := by simp only [coeffAt, Mem.readW, read_zero]; decide

theorem verified : Verified X86_64.target addWindows (Half.addHalfContract X86_64.abi) :=
  Verified.of_correct (correct checks.1 checks.2) ct {
    pre := by sig_implies_pre [Half.addHalfContract, Half.addHalfSig, adHK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [Half.addHalfContract, Half.addHalfSig, adHK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [Half.addHalfContract, Half.addHalfSig, adHK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨satH, ?_⟩
      sig_pre [Half.addHalfContract, Half.addHalfSig, adHK, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨reduced_zero _, fun _ _ => by rw [coeff0]; decide,
            fun _ _ => by rw [coeff0]; decide, .inr ⟨by decide, by decide, by decide, by decide⟩⟩ }

end VG.Proof.MlDsa.X86_64.Arith.WindowsZ
