module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Avx512
public import VerifiedGarbage.Proof.MlKem.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlDsa.Pack.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx512
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Avx512

/-!
# ML-DSA on x86-64: `vg_mldsa_bit_unpack_avx512`

Sixteen fields of 18 or 20 bits are a group of the loop that every width
shares (`ugroups_ok`): `vpermw` gives doubleword `j` the 32 bits from the word
that field `j` starts in (`words_ok`), and the product and the shift leave the
field (`field_top`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.UnpackZ

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack.Avx512
open VG.Impl.MlDsa.X86_64.Pack hiding qImm
open VG.Proof.MlDsa.X86_64.Pack hiding Same
open VG.Impl.MlDsa.X86_64.Round.Avx512 (zst zconst zsh)
open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zb zadd)
open VG.Impl.MlDsa.X86_64.Arith (qImm yepi)
open VG.Impl.MlKem.X86_64 (rcxLoop)
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Pack
open VG.Proof.MlDsa.X86_64.Pack.UnpackY (grp grp_byte)
open VG.Proof.MlDsa.X86_64.Arith (caddL)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (Same DUpd One one_of zadd_ok)
open VG.Proof.MlDsa.X86_64.Round.Avx512 (eval eval_ok ops dsts minD minD_cadd zconst_ok)
open VG.Proof.MlKem.X86_64 (nosp_of Keep ifp ifn add_ofNat_zero sx_ofNat WP.keep writesOnly_of gprPreserved_of regsLo agree_regsLo)
open VG.Proof.MlKem.X86_64.Z (WUpd zdword_toNat zdword_word)

/-! ## Words of the group -/

/-- Word `w` of the group's bytes. -/
abbrev gw (G w : Nat) : Nat := G / 2 ^ (16 * w) % 2 ^ 16

theorem bytes_word {G t : Nat} : G / 2 ^ (8 * (2 * t)) % 2 ^ 8 + 256 * (G / 2 ^ (8 * (2 * t + 1)) % 2 ^ 8) = gw G t := by
  rw [show 8 * (2 * t + 1) = 16 * t + 8 by omega_using [], show 8 * (2 * t) = 16 * t by omega_using [], Nat.pow_add, ← Nat.div_div_eq_div_mul, gw]
  generalize G / 2 ^ (16 * t) = X
  omega_using []

theorem same_of {s s' : State} {d : XReg} {v : Nat → BitVec 16} (u : WUpd s s' d v) (h : HKeep s s') : Same [d] s s' :=
  ⟨fun r hr e he => by
    have hr : r ≠ d := by simpa using hr
    apply BitVec.eq_of_toNat_eq
    rw [zdword_toNat, zdword_toNat, u.other r hr _ (by omega_using [he]), u.other r hr _ (by omega_using [he])],
    u.gpr, u.mem, u.rd, u.wr, u.syms, h⟩

/-- An instruction on words, which leaves `zmm16`–`zmm31`. -/
theorem wp_word {o : ZOp} {d : XReg} {v : Nat → BitVec 16} {is : List Instr} {s : State} {Q : State → Prop} (h : WUpd s (o.exec s) d v)
    (k : ∀ s', WUpd s s' d v → Same [d] s s' → WP isa (.block is) s' Q) : WP isa (.block (.zop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h (same_of h (HKeep.zop o s))⟩

theorem zword_congr {s s' : State} {ds : List XReg} (h : Same ds s s') {r : XReg} (hr : r ∉ ds) {w : Nat} (hw : w < 32) :
    s'.zword r w = s.zword r w := by
  rw [zdword_word, zdword_word, h.other r hr _ (by omega_using [hw])]

/-- A load of 32 bytes, as words. -/
theorem yldw_ok {s : State} {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 32) :
    WP isa (.block [.vmovdquLoad .l256 d m]) s fun s' => (∀ w < 16, (s'.zword d w).toNat =
      (s.mem (a + BitVec.ofNat 64 (2 * w))).toNat + 256 * (s.mem (a + BitVec.ofNat 64 (2 * w + 1))).toNat) ∧ Same [d] s s' := by
  refine WP.block_cons_iff.mpr ⟨s.setV .l256 d ((s.mem.readW a 256).extractLsb' 0 128) ((s.mem.readW a 256).extractLsb' 128 128),
    by simp only [exec, State.load256, ha, hin, ite_true, Option.map_some], WP.block_nil
    ⟨fun w hw => ?_, fun r hr e he => ?_, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩⟩
  · have h : (s.setV .l256 d ((s.mem.readW a 256).extractLsb' 0 128) ((s.mem.readW a 256).extractLsb' 128 128)).zlane d (w / 8) =
        s.mem.readW (a + BitVec.ofNat 64 (16 * (w / 8))) 128 := by
      rw [VG.Proof.MlKem.X86_64.S4.State.zlane_setV256 _ _ _ _ _ (by omega_using [hw]), ifp rfl]
      rcases (by omega_using [hw] : w / 8 = 0 ∨ w / 8 = 1) with h | h <;> rw [h]
      · exact readW_extract s.mem a (k := 0) (n := 16) (by decide)
      · exact readW_extract s.mem a (k := 16) (n := 16) (by decide)
    rw [State.zword, h, VG.Proof.MlDsa.X86_64.Arith.AddWindows.word_mem _ _ (Nat.mod_lt _ (by decide)), off_add, off_add,
      show 16 * (w / 8) + 2 * (w % 8) = 2 * w by omega_using [], show 16 * (w / 8) + (2 * (w % 8) + 1) = 2 * w + 1 by omega_using []]
  · rw [State.zdword, VG.Proof.MlKem.X86_64.S4.State.zlane_setV256 _ _ _ _ _ (by omega_using [he]), ifn (by simpa using hr)]; rfl

/-- The two loads, one after the other. -/
theorem upd_join (s : State) (d a b : XReg) : WUpd s ((ZOp.vshufi32x4 d a b 0x44).exec s) d fun w =>
    if w < 16 then s.zword a w else s.zword b (w - 16) :=
  (WUpd.setZ s d (shuf4Lanes (s.zlane a) (s.zlane b) 0x44)).congr fun w hw => by
    rw [shuf4Lanes_eq]; simp only [State.zword]
    rcases (by omega_using [hw] : w / 8 = 0 ∨ w / 8 = 1 ∨ w / 8 = 2 ∨ w / 8 = 3) with h | h | h | h <;> rw [h]
    · rw [ifp (by decide), ifp (by omega_using [h])]; rfl
    · rw [ifp (by decide), ifp (by omega_using [h])]; rfl
    · rw [ifn (by decide), ifn (by omega_using [h]), show (w - 16) / 8 = 0 by omega_using [h], show (w - 16) % 8 = w % 8 by omega_using [h]]; rfl
    · rw [ifn (by decide), ifn (by omega_using [h]), show (w - 16) / 8 = 1 by omega_using [h], show (w - 16) % 8 = w % 8 by omega_using [h]]; rfl

/-- The word each index names. -/
theorem ixw_ok : ∀ d ∈ [18, 20], ∀ i < 32, ixw d i < 32 ∧ d * (i / 2) / 16 + i % 2 < d ∧
    (ixw d i < 16 → ixw d i = d * (i / 2) / 16 + i % 2) ∧
    (¬ ixw d i < 16 → 2 * d - 32 + 2 * (ixw d i - 16) = 2 * (d * (i / 2) / 16 + i % 2)) := by decide

theorem fac_ok : ∀ d ∈ [18, 20], ∀ e < 16, d * e % 16 + d ≤ 32 := by decide

/-- The constants for fields of `d` bits, less from `B`. -/
structure ZC (d B : Nat) (s : State) : Prop where
  ix : ∀ i < 32, (s.zword .xmm2 i).toNat = ixw d i
  fc : ∀ e < 16, (s.zdword .xmm3 e).toNat = fac d e
  b : ∀ e < 16, s.zdword .xmm5 e = BitVec.ofNat 32 B
  q : ∀ e < 16, s.zdword .xmm6 e = qImm

theorem ZC.keep {d B : Nat} {s s' : State} (h : ZC d B s) {ds : List XReg} (hd : ∀ r ∈ ds, r = .xmm0 ∨ r = .xmm1)
    (k : ∀ r ∉ ds, ∀ e < 16, s'.zdword r e = s.zdword r e) : ZC d B s' := by
  have n : ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ∉ ds := fun r h0 h1 hr => (hd r hr).elim h0 h1
  exact ⟨fun i hi => by rw [zdword_word, k _ (n _ (by decide) (by decide)) _ (by omega_using [hi]), ← zdword_word, h.ix i hi],
    fun e he => by rw [k _ (n _ (by decide) (by decide)) e he, h.fc e he], fun e he => by rw [k _ (n _ (by decide) (by decide)) e he, h.b e he],
    fun e he => by rw [k _ (n _ (by decide) (by decide)) e he, h.q e he]⟩

/-- The 32 bits from the word each field starts in. -/
theorem words_ok {d : Nat} (hd : d ∈ [18, 20]) {B : Nat} {s : State} (hc : ZC d B s)
    (hin : ∀ t n, t + n ≤ 2 * d → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 t) n) :
    WP isa (.block [.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rdi (2 * d - 32)), .zop (.vshufi32x4 .xmm0 .xmm0 .xmm1 0x44),
      .zop (.vpermw .xmm0 .xmm2 .xmm0)]) s fun s' =>
      (∀ e < 16, (s'.zdword .xmm0 e).toNat = grp (2 * d) s.mem (s.gpr .rdi) / 2 ^ (16 * (d * e / 16)) % 2 ^ 32) ∧ Same [.xmm0, .xmm1] s s' := by
  have hd32 : 16 ≤ d := (by decide : ∀ d ∈ [18, 20], 16 ≤ d) d hd
  rw [show ∀ a b c e : Instr, [a, b, c, e] = [a] ++ ([b] ++ [c, e]) from fun _ _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (yldw_ok (a := s.gpr .rdi + BitVec.ofNat 64 0) (ea_at' ..) (hin 0 32 (by omega_using [hd32]))) fun s1 ⟨v1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (yldw_ok (a := s.gpr .rdi + BitVec.ofNat 64 (2 * d - 32)) (by rw [ea_at', k1.gpr])
    (by rw [k1.rd, k1.wr]; exact hin _ 32 (by omega_using [hd32]))) fun s2 ⟨v2, k2⟩ => ?_
  refine wp_word (upd_join s2 .xmm0 .xmm0 .xmm1) fun s3 u3 e3 =>
    wp_word (VG.Proof.MlKem.X86_64.Z.upd_permw s3 .xmm0 .xmm2 .xmm0) fun s4 u4 e4 => WP.block_nil ?_
  have k13 := (k1.trans k2).trans e3
  refine ⟨fun e he => ?_, (k13.trans e4).mono (by simp)⟩
  obtain ⟨G, hG⟩ : ∃ G, G = grp (2 * d) s.mem (s.gpr .rdi) := ⟨_, rfl⟩
  have hb : ∀ t < d, (s.mem (s.gpr .rdi + BitVec.ofNat 64 (2 * t))).toNat + 256 * (s.mem (s.gpr .rdi + BitVec.ofNat 64 (2 * t + 1))).toNat = gw G t :=
    fun t ht => by rw [← grp_byte (d := 2 * d) (by omega_using [ht]), ← grp_byte (d := 2 * d) (by omega_using [ht]), ← hG, bytes_word]
  have hw : ∀ i < 32, (s4.zword .xmm0 i).toNat = gw G (d * (i / 2) / 16 + i % 2) := fun i hi => by
    obtain ⟨a, b, c1, c2⟩ := ixw_ok d hd i hi
    rw [u4.val i hi, zword_congr k13 (by decide) hi, hc.ix i hi, Nat.mod_eq_of_lt a, u3.val _ a]
    split
    · rename_i h
      rw [zword_congr k2 (by decide) a, v1 _ h, off_add, off_add, Nat.zero_add, Nat.zero_add, hb _ (by rw [c1 h]; exact b), c1 h]
    · rename_i h
      rw [v2 _ (by omega_using [a]), k1.mem, off_add, off_add, ← Nat.add_assoc, c2 h, hb _ b]
  rw [zdword_toNat, hw _ (by omega_using [he]), hw _ (by omega_using [he]), ← hG, show 2 * e / 2 = e by omega_using [], show (2 * e + 1) / 2 = e by omega_using [],
    show 2 * e % 2 = 0 by omega_using [], show (2 * e + 1) % 2 = 1 by omega_using [], gw, gw, Nat.add_zero, Nat.mul_add, Nat.pow_add _ (16 * (d * e / 16)), ← Nat.div_div_eq_div_mul]
  generalize G / 2 ^ (16 * (d * e / 16)) = X
  omega_using []

/-- The field: its top bits, moved to the top and down again. -/
theorem field_top {x f : BitVec 32} {r d : Nat} (h : r + d ≤ 32) (hf : f.toNat = 2 ^ (32 - d - r)) :
    ((x * f) >>> (32 - d)).toNat = x.toNat / 2 ^ r % 2 ^ d := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hf, Nat.shiftRight_eq_div_pow]
  have e : (2 : Nat) ^ 32 = 2 ^ (32 - d - r) * 2 ^ (r + d) := by rw [← Nat.pow_add]; congr 1; omega_using [h]
  obtain ⟨k, hk⟩ : ∃ k, k = 32 - d - r := ⟨_, rfl⟩
  rw [← hk] at e ⊢
  rw [e, Nat.mul_comm x.toNat, Nat.mul_mod_mul_left, show 32 - d = k + r by omega_using [h, hk], Nat.pow_add 2 k r,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.pow_add, Nat.mod_mul_right_div_self]

theorem addi_ok (s : State) (r : Reg) {n : Nat} (hn : n < 2147483648) :
    WP isa (.block [.alu .add r (.imm (BitVec.ofNat 32 n))]) s (One r (s.gpr r + BitVec.ofNat 64 n) s) := by
  rw [← sx_ofNat hn]
  vrund
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl, ⟨rfl, rfl⟩⟩

/-- What is done to each doubleword. -/
def fin (d : Nat) : List Instr :=
  [zb .vpmulld .xmm0 .xmm0 .xmm3, zsh .vpsrld .xmm0 .xmm0 (32 - d),
    zb .vpsubd .xmm0 .xmm5 .xmm0, zb .vpaddd .xmm1 .xmm0 .xmm6, zb .vpminud .xmm0 .xmm0 .xmm1]

theorem fin_eval {d : Nat} (hd : d ∈ [18, 20]) (x : XReg → BitVec 32) : ops (fin d) = true ∧ dsts (fin d) = [.xmm0, .xmm0, .xmm0, .xmm1, .xmm0] ∧
    eval (fin d) x .xmm0 = minD (x .xmm5 - (x .xmm0 * x .xmm3) >>> (32 - d)) (x .xmm5 - (x .xmm0 * x .xmm3) >>> (32 - d) + x .xmm6) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact ⟨by decide, by decide, rfl⟩

theorem vec_group {d B : Nat} (hd : d ∈ [18, 20]) (hB : B ≤ 2 ^ 19) :
    UGroupOk (vec d ++ ([.alu .sub .rcx (.imm 1)] : List Instr)) (UnpackY.word B) d 16 (2 * d) (ZC d B) := by
  intro s hc hin hout _
  have hd20 : 0 < d ∧ d ≤ 20 := (by decide : ∀ d ∈ [18, 20], 0 < d ∧ d ≤ 20) d hd
  rw [show vec d ++ ([.alu .sub .rcx (.imm 1)] : List Instr) = [.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rdi (2 * d - 32)),
    .zop (.vshufi32x4 .xmm0 .xmm0 .xmm1 0x44), .zop (.vpermw .xmm0 .xmm2 .xmm0)] ++ (fin d ++ ([zst .rsi .xmm0] ++
      ([.alu .add .rdi (.imm (BitVec.ofNat 32 (2 * d)))] ++ ([zadd .rsi 1] ++ ([.alu .sub .rcx (.imm 1)] : List Instr))))) from rfl, WP.block_append_iff]
  refine WP.mono (words_ok hd hc hin) fun s1 ⟨v1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (eval_ok (fin_eval hd (fun _ => 0)).1 s1) fun s2 ⟨k2, v2⟩ => ?_
  rw [(fin_eval hd (fun _ => 0)).2.1] at k2
  have k12 := k1.trans k2
  have hv : ∀ e < 16, s2.zdword .xmm0 e = UnpackY.word B (grp (2 * d) s.mem (s.gpr .rdi) / 2 ^ (d * e) % 2 ^ d) := fun e he => by
    rw [v2 e he, (fin_eval hd _).2.2, k1.other .xmm5 (by decide) e he, k1.other .xmm3 (by decide) e he, k1.other .xmm6 (by decide) e he, hc.b e he, hc.q e he]
    have hr := fac_ok d hd e he
    have ht := field_top (x := s1.zdword .xmm0 e) hr (hc.fc e he)
    rw [v1 e he, VG.Proof.MlKem.mod_pow_div_mod _ hr, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 16 * (d * e / 16) + d * e % 16 = d * e from Nat.div_add_mod _ _] at ht
    have hlt : grp (2 * d) s.mem (s.gpr .rdi) / 2 ^ (d * e) % 2 ^ d < 2 ^ 20 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hd20.2)
    rw [← ht] at hlt ⊢
    generalize (s1.zdword .xmm0 e * s.zdword .xmm3 e) >>> (32 - d) = y at hlt
    rw [UnpackY.word, subModV, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine minD_cadd ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show q = 8380417 from rfl]
    omega_using [hlt, hB]
  rw [WP.block_append_iff]
  have hi : InRegions s2.wr (s2.ea (VG.Impl.MlKem.X86_64.at_ .rsi 0)) 64 := by rw [VG.Proof.MlKem.X86_64.ea_at, k12.wr, k12.gpr]; exact hout 0 64 (by decide)
  refine WP.mono (VG.Proof.MlKem.X86_64.Z.zstore_ok (r := .xmm0) hi) fun s3 h3 => ?_
  have g3 : s3.gpr = s.gpr := by rw [h3]; exact k12.gpr
  have z3 : ∀ r e, s3.zdword r e = s2.zdword r e := fun r e => by rw [h3]; rfl
  have m3 : s3.mem = s.mem.writeW (s.gpr .rsi) (s2.zmm .xmm0) := by
    rw [h3]; show s2.mem.writeW _ _ = _; rw [VG.Proof.MlKem.X86_64.ea_at, add_ofNat_zero, k12.gpr, k12.mem]
  have r3 : s3.rd = s.rd ∧ s3.wr = s.wr := by rw [h3]; exact ⟨k12.rd, k12.wr⟩
  rw [WP.block_append_iff]
  refine WP.mono (addi_ok s3 .rdi (n := 2 * d) (by omega_using [hd20])) fun s4 o4 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zadd_ok s4 .rsi (k := 1) (by decide)) fun s5 o5 => WP.mono (VG.Proof.MlDsa.X86_64.Arith.Avx512.zdec_ok s5 .rcx) fun s6 ⟨o6, hz⟩ => ?_
  have hm : s6.mem = s.mem.writeW (s.gpr .rsi) (s2.zmm .xmm0) := by rw [o6.mem, o5.mem, o4.mem, m3]
  have hcx : s5.gpr .rcx = s.gpr .rcx := by rw [o5.keep.gpr (by decide), o4.keep.gpr (by decide), g3]
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hm, ← hv j hj]
    refine (readW_writeW_inside s.mem (s.gpr .rsi) (s2.zmm .xmm0) (k := 4 * j) (n := 4) (by omega_using [hj]) (by decide)).trans ?_
    rw [State.zdword, ← State.zmm_extract s2 .xmm0 (l := j / 4) (q := j % 4) (by omega_using [hj]) (by omega_using []),
      show 8 * (16 * (j / 4) + 4 * (j % 4)) = 8 * (4 * j) by omega_using []]
  · rw [hm]; exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  · rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.val, g3]
  · rw [o6.keep.gpr (by decide), o5.val, o4.keep.gpr (by decide), g3]
  · rw [o6.val, hcx]
  · rw [hz, hcx]
  · have k3 : Keep [] s s3 := ⟨fun r _ => by rw [g3], r3.1, r3.2⟩
    exact (((k3.trans o4.keep).trans o5.keep).trans o6.keep).mono (by simp)
  · exact hc.keep (ds := [.xmm0, .xmm1] ++ [.xmm0, .xmm0, .xmm0, .xmm1, .xmm0]) (by simp) fun r hr e he => by
      rw [o6.zd, o5.zd, o4.zd, z3, k12.other r hr e he]

/-! ## The constants -/

/-- Quadword `2 l + i` of row `k`, of the table. -/
abbrev tl (k l : Nat) : BitVec 128 := tab.getD (8 * k + (2 * l + 1)) 0 ++ tab.getD (8 * k + 2 * l) 0

theorem trow_ok {s : State} {r : XReg} {k : Nat} (hk : k < 4) (hb : s.gpr .rax = s.syms tbl) :
    WP isa (.block [trow r k]) s fun s' => (∀ l < 4, s'.zlane r l = tl k l) ∧ Same [r] s s' := by
  have hn : (s.ea (at_ .rax (64 * k)) - s.gpr (at_ .rax (64 * k)).base).toNat = 64 * k := by
    rw [ea_at', show (at_ .rax (64 * k)).base = .rax from rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [trow, exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [show tab.length = 32 from by decide]; omega_using [hk]⟩], WP.block_nil ⟨fun l hl => ?_,
      (DUpd.setZ s r fun l => tab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ tab.getD (64 * k / 8 + 2 * l) 0).same⟩⟩
  rw [State.zlane_setZ _ _ _ _ _ _ _ hl, ifp rfl, show 64 * k / 8 = 8 * k by omega_using []]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- The rows for fields of `d` bits. -/
def rowOf (d : Nat) : Nat := if d = 18 then 0 else 2

theorem rows_ix : ∀ d ∈ [18, 20], ∀ i < 32, (VG.X86_64.word (tl (rowOf d) (i / 8)) (i % 8)).toNat = ixw d i := by decide

theorem rows_fc : ∀ d ∈ [18, 20], ∀ e < 16, (dword (tl (rowOf d + 1) (e / 4)) (e % 4)).toNat = fac d e := by decide

theorem cst_ok {d B : Nat} (hd : d ∈ [18, 20]) (s : State) :
    WP isa (.block ((([.leaSym .rax tbl, trow .xmm2 (rowOf d), trow .xmm3 (rowOf d + 1)] : List Instr) ++ zconst .xmm5 (BitVec.ofNat 32 B) ++ zconst .xmm6 qImm) ++
      ([.mov32 .rcx (.imm (BitVec.ofNat 32 16))] : List Instr))) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / 16) ∧ s'.mem = s.mem ∧ ZC d B s') ∧ Keep [.rax, .rcx] s s' := by
  have hr : rowOf d + 1 < 4 := by unfold rowOf; split <;> decide
  rw [show ([.leaSym .rax tbl, trow .xmm2 (rowOf d), trow .xmm3 (rowOf d + 1)] ++ zconst .xmm5 (BitVec.ofNat 32 B) ++ zconst .xmm6 qImm) ++
      ([.mov32 .rcx (.imm (BitVec.ofNat 32 16))] : List Instr) = .leaSym .rax tbl :: ([trow .xmm2 (rowOf d)] ++ ([trow .xmm3 (rowOf d + 1)] ++
      (zconst .xmm5 (BitVec.ofNat 32 B) ++ (zconst .xmm6 qImm ++ [.mov32 .rcx (.imm (BitVec.ofNat 32 16))])))) by
    simp only [List.append_assoc, List.cons_append, List.nil_append]]
  refine WP.block_cons_iff.mpr ⟨s.setReg .rax (s.syms tbl), rfl, ?_⟩
  have o1 := one_of s .rax (s.syms tbl)
  generalize s.setReg .rax (s.syms tbl) = s1 at o1
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok (by omega_using [hr]) (by rw [o1.val, o1.syms])) fun s2 ⟨v2, k2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (trow_ok hr (by rw [k2.gpr, k2.syms, o1.val, o1.syms])) fun s3 ⟨v3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zconst_ok .xmm5 _ s3) fun s4 ⟨v4, o4, g4, m4⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zconst_ok .xmm6 _ s4) fun s5 ⟨v5, o5, g5, m5⟩ => WP.mono (VG.Proof.MlDsa.X86_64.Arith.Avx512.zcnt_ok s5 .rcx (n := 16) (by decide))
    fun s6 o6 => ⟨⟨o6.val, by rw [o6.mem, m5, m4, k3.mem, k2.mem, o1.mem], ⟨fun i hi => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩⟩, ?_⟩
  · rw [zdword_word, o6.zd, o5 _ (by decide) _ (by omega_using [hi]), o4 _ (by decide) _ (by omega_using [hi]), k3.other _ (by decide) _ (by omega_using [hi]),
      ← zdword_word, State.zword, v2 _ (by omega_using [hi]), rows_ix d hd i hi]
  · rw [o6.zd, o5 _ (by decide) _ he, o4 _ (by decide) _ he, State.zdword, v3 _ (by omega_using [he]), rows_fc d hd e he]
  · rw [o6.zd, o5 _ (by decide) _ he, v4 e he]
  · rw [o6.zd, v5 e he]
  · have k23 : Keep [] s1 s3 := ⟨fun r _ => by rw [k3.gpr, k2.gpr], by rw [k3.rd, k2.rd], by rw [k3.wr, k2.wr]⟩
    exact ((((o1.keep.trans k23).trans g4).trans g5).trans o6.keep).mono (by simp)

theorem shape : ∀ d ∈ [18, 20], Shape d 16 (2 * d) := fun d hd => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩

/-! ## The function -/

open VG.Proof.MlKem.X86_64 (pR retR dArg wp_countdown)
open VG.Spec.Sha3 (bytesAt)

/-- The loop for fields of 18 or 20 bits, as `UnpackY.vecs_ok`. -/
theorem vecs_ok {s₀ s₁ s : State} {len a B d : Nat} (hrd : s₀.rd = [⟨s₀.gpr .rdi, len⟩]) (hwr : s₀.wr = [pR (s₀.gpr .r8)])
    (hsep : Region.Disjoint ⟨s₀.gpr .rdi, len⟩ (pR (s₀.gpr .r8))) (hlen : len = 32 * bitlen (a + dArg s₀ .rcx))
    (hdi : s₁.gpr .rdi = s₀.gpr .rdi) (hsi : s₁.gpr .rsi = s₀.gpr .r8) (hr : s₁.rd = s₀.rd) (hw : s₁.wr = s₀.wr) (hm : s₁.mem = s₀.mem)
    (hB : dArg s₀ .rcx = B) (hd : d ∈ [18, 20]) (hB19 : B ≤ 2 ^ 19) (hl : bitlen (a + B) = d) (e : Pack.Same s₁ s) :
    WP isa (vecs B d (rowOf d)) s fun s' => PolyIs s'.mem (s₀.gpr .r8)
      (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
  obtain ⟨g, m, rd, wr⟩ := e
  have hs := shape d hd
  have hlen' := hlen
  rw [hB, hl] at hlen'
  have h := ugroups_ok (vec_group hd hB19) hs (v := s₀.gpr .rdi) (p := s₀.gpr .r8) (s₀ := s₀)
    (by rw [hrd, hlen']; exact List.mem_append_left _ (List.mem_singleton_self _))
    (by rw [hwr]; exact List.mem_singleton_self _) (by rw [← hlen']; exact hsep) (cst_ok hd s)
    (by rw [g, hdi]) (by rw [g, hsi]) (by rw [rd, hr]) (by rw [wr, hw]) (by rw [m, hm])
  have h := WP.block_append_iff.mp (WP.seq_iff.mp h)
  exact WP.seq (WP.mono h fun s1 h1 => WP.seq (WP.mono h1 fun s2 h2 => WP.mono h2 fun s' ⟨hc, hf, _⟩ =>
    ⟨UnpackY.poly_of_words hB hB19 hs.d20 hl hlen hc, hf⟩))

/-- `vg_mldsa_bit_unpack_avx512`, for the `len` bytes at `rdi`, as `UnpackY.wp`. -/
theorem wp {s₀ : State} {len a : Nat} (hrd : s₀.rd = [⟨s₀.gpr .rdi, len⟩]) (hwr : s₀.wr = [pR (s₀.gpr .r8)])
    (hsep : Region.Disjoint ⟨s₀.gpr .rdi, len⟩ (pR (s₀.gpr .r8))) (hab : (a, dArg s₀ .rcx) ∈ bitPackParams)
    (hlen : len = 32 * bitlen (a + dArg s₀ .rcx)) :
    WP isa bitUnpackZ s₀ fun s' => PolyIs s'.mem (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧
      Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem := by
  refine WP.seq (WP.mono (buPro_ok s₀) fun s₁ ⟨⟨cx₁, si₁, m₁⟩, k₁⟩ => ?_)
  refine WP.seq (WP.mono (Q := fun s' : State => PolyIs s'.mem (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem) ?_
    fun s₃ ⟨hP, hF⟩ => WP.mono (VG.Proof.MlDsa.X86_64.Round.Avx512.yepi_ok s₃) fun s₄ ⟨m₄, _⟩ => ⟨?_, by rw [m₄]; exact hF⟩)
  · obtain cases := mem_bitPackParams hab
    have go : ∀ {B : Nat} (d A : Nat), dArg s₀ .rcx = B → (dArg s₀ .rcx = B → a = A) → d ∈ UnpackY.Ds ∧ B ≤ 2 ^ 19 ∧ bitlen (A + B) = d →
        ∀ {s : State}, Pack.Same s₁ s → WP isa (unpackVecs (buCst B) buFinY d) s fun s' => PolyIs s'.mem (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem :=
      fun d A hB hA ⟨hd, hB19, hl⟩ s e => UnpackY.vecs_ok hrd hwr hsep hlen (k₁.gpr (by decide)) si₁ k₁.2.1 k₁.2.2 m₁ hB hd hB19 (by rw [hA hB]; exact hl) e
    have goZ : ∀ {B : Nat} (d A : Nat), dArg s₀ .rcx = B → (dArg s₀ .rcx = B → a = A) → d ∈ [18, 20] ∧ B ≤ 2 ^ 19 ∧ bitlen (A + B) = d →
        ∀ {s : State}, Pack.Same s₁ s → WP isa (vecs B d (rowOf d)) s fun s' => PolyIs s'.mem (s₀.gpr .r8) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .rdi) len) a (dArg s₀ .rcx))) ∧ Frame [pR (s₀.gpr .r8)] s₀.mem s'.mem :=
      fun d A hB hA ⟨hd, hB19, hl⟩ s e => vecs_ok hrd hwr hsep hlen (k₁.gpr (by decide)) si₁ k₁.2.1 k₁.2.2 m₁ hB hd hB19 (by rw [hA hB]; exact hl) e
    have sm : ∀ {s s' : State}, Pack.Same s₁ s → Pack.Same s s' → Pack.Same s₁ s' := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
    have cx : ∀ {s : State}, Pack.Same s₁ s → dArg s .rcx = dArg s₀ .rcx := fun h => by unfold dArg; rw [h.1]; exact cx₁
    refine sel_ok .rcx 131072 _ _ s₁ (fun s₂ e₂ h => ?_) fun s₂ e₂ h => ?_
    · exact goZ 18 131071 (by rw [← cx₁, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) e₂
    have n1 : dArg s₀ .rcx ≠ 131072 := by rw [← cx₁]; exact lo_ne h
    refine sel_ok .rcx 524288 _ _ s₂ (fun s₃ e₃ h => ?_) fun s₃ e₃ h => ?_
    · exact goZ 20 524287 (by rw [← cx e₂, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (sm e₂ e₃)
    have n2 : dArg s₀ .rcx ≠ 524288 := by rw [← cx e₂]; exact lo_ne h
    replace e₃ := sm e₂ e₃
    refine sel_ok .rcx 4096 _ _ s₃ (fun s₄ e₄ h => ?_) fun s₄ e₄ h => ?_
    · exact go 13 4095 (by rw [← cx e₃, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (sm e₃ e₄)
    have n3 : dArg s₀ .rcx ≠ 4096 := by rw [← cx e₃]; exact lo_ne h
    replace e₄ := sm e₃ e₄
    refine sel_ok .rcx 4 _ _ s₄ (fun s₅ e₅ h => ?_) fun s₅ e₅ h => ?_
    · exact go 4 4 (by rw [← cx e₄, lo_of_eq h]) (fun e => by omega_using [cases, e]) (by decide) (sm e₄ e₅)
    · have n4 : dArg s₀ .rcx ≠ 4 := by rw [← cx e₄]; exact lo_ne h
      exact go (B := 2) 3 2 (by omega_using [cases, n1, n2, n3, n4]) (fun e => by omega_using [cases, e]) (by decide) (sm e₄ e₅)
  · rw [m₄]; exact hP

theorem exec_of {s : State} {P : State → Prop} (h : WP isa bitUnpackZ s fun s' => P s' ∧ Frame [pR (s.gpr .r8)] s.mem s'.mem)
    (hr : (retR s).Disjoint (pR (s.gpr .r8))) : ∃ t s', Exec isa bitUnpackZ s t s' ∧ abiPreserved s s' ∧ P s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rsi, .rdi, .r10, .r11] h (writesOnly_of (by decide +kernel))
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simpa using hr)), hb⟩

theorem correct (s : State) (hs : UnpackY.K.pre s) : ∃ t s', Exec isa bitUnpackZ s t s' ∧ abiPreserved s s' ∧ UnpackY.K.post s s' := by
  obtain ⟨hrd, hwr, hsep, hr, hB⟩ := hs
  refine exec_of (wp (a := dArg s .rcx - 1) hrd hwr hsep ?_ ?_) hr
  · rcases hB with h | h <;> rw [h] <;> simp only [bitPackParams] <;> decide
  · rcases hB with h | h <;> rw [UnpackY.uLen, h] <;> decide

theorem correctK (s : State) (hs : bitUnpackK.pre s) :
    ∃ t s', Exec isa bitUnpackZ s t s' ∧ abiPreserved s s' ∧ bitUnpackK.post s s' :=
  exec_of (wp hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2) hs.2.2.2.2.1

theorem ct : ConstantTime isa (fun _ => True) UnpackY.K.pub bitUnpackZ :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .r8, .rsp] [.rcx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1])
      fun r hr => by
        simp only [List.mem_singleton] at hr
        subst hr; exact hp.2.2.2)
    (by taint_decide)

theorem verified : Verified X86_64.target bitUnpackZ (Proof.MlDsa.bitUnpackContract X86_64.abi) :=
  Verified.of_correct correctK (fun _ _ _ _ _ _ _ _ h => ct _ _ _ _ _ _ trivial trivial ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩) bitUnpack_implies

theorem unpackerOk : UnpackY.UnpackerOk unpacker :=
  ⟨correct, fun _ _ _ _ _ _ _ _ h => ct _ _ _ _ _ _ trivial trivial h, nosp_of (by decide +kernel), by decide +kernel⟩


/-! ## `vg_mldsa_unpack_t1_avx512`

Thirty-two fields of 10 bits are a group of the same loop: the loads of
`vec 20`, a `vpermw` for each sixteen fields (`t1_words`), and a variable
shift to the top, a shift down and one up (`t1_field`).
-/

theorem gw_pair (G w : Nat) : gw G w + 65536 * gw G (w + 1) = G / 2 ^ (16 * w) % 2 ^ 32 := by
  rw [gw, gw, show 16 * (w + 1) = 16 * w + 16 by omega_using [], Nat.pow_add _ (16 * w), ← Nat.div_div_eq_div_mul]
  generalize G / 2 ^ (16 * w) = X
  omega_using []

/-- The word each index names. -/
theorem ixt_ok : ∀ k < 2, ∀ i < 32, ixt k i < 32 ∧ sw (16 * k + i / 2) + i % 2 < 20 ∧
    (if ixt k i < 16 then ixt k i else ixt k i - 12) = sw (16 * k + i / 2) + i % 2 := by decide

/-- Where each field starts, and that it fits in its doubleword, as far into it as field `j + 16`. -/
theorem sw_ok : ∀ j < 32, 16 * sw j + sr j = 10 * j ∧ sr j + 10 ≤ 32 ∧ sr (j % 16) = sr j := by decide

/-- The constants. -/
structure T1C (s : State) : Prop where
  ix0 : ∀ i < 32, (s.zword .xmm2 i).toNat = ixt 0 i
  ix1 : ∀ i < 32, (s.zword .xmm3 i).toNat = ixt 1 i
  cnt : ∀ e < 16, (s.zdword .xmm4 e).toNat = 22 - sr e

theorem T1C.keep {s s' : State} (h : T1C s) {ds : List XReg} (hd : ∀ r ∈ ds, r = .xmm0 ∨ r = .xmm1)
    (k : ∀ r ∉ ds, ∀ e < 16, s'.zdword r e = s.zdword r e) : T1C s' := by
  have n : ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ∉ ds := fun r h0 h1 hr => (hd r hr).elim h0 h1
  exact ⟨fun i hi => by rw [zdword_word, k _ (n _ (by decide) (by decide)) _ (by omega_using [hi]), ← zdword_word, h.ix0 i hi],
    fun i hi => by rw [zdword_word, k _ (n _ (by decide) (by decide)) _ (by omega_using [hi]), ← zdword_word, h.ix1 i hi],
    fun e he => by rw [k _ (n _ (by decide) (by decide)) e he, h.cnt e he]⟩

/-- The doublewords each field is taken from. -/
theorem t1_words {s : State} (hc : T1C s)
    (hin : ∀ t n, t + n ≤ 40 → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 t) n) :
    WP isa (.block [.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rdi 8), .zop (.vshufi32x4 .xmm0 .xmm0 .xmm1 0x44),
      .zop (.vpermw .xmm1 .xmm2 .xmm0), .zop (.vpermw .xmm0 .xmm3 .xmm0)]) s fun s' =>
      (∀ e < 16, (s'.zdword .xmm1 e).toNat = grp 40 s.mem (s.gpr .rdi) / 2 ^ (16 * sw e) % 2 ^ 32 ∧
        (s'.zdword .xmm0 e).toNat = grp 40 s.mem (s.gpr .rdi) / 2 ^ (16 * sw (16 + e)) % 2 ^ 32) ∧ Same [.xmm0, .xmm1] s s' := by
  rw [show ∀ a b c e f : Instr, [a, b, c, e, f] = [a] ++ ([b] ++ [c, e, f]) from fun _ _ _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (yldw_ok (a := s.gpr .rdi + BitVec.ofNat 64 0) (ea_at' ..) (hin 0 32 (by decide))) fun s1 ⟨v1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (yldw_ok (a := s.gpr .rdi + BitVec.ofNat 64 8) (by rw [ea_at', k1.gpr])
    (by rw [k1.rd, k1.wr]; exact hin 8 32 (by decide))) fun s2 ⟨v2, k2⟩ => ?_
  refine wp_word (upd_join s2 .xmm0 .xmm0 .xmm1) fun s3 u3 e3 =>
    wp_word (VG.Proof.MlKem.X86_64.Z.upd_permw s3 .xmm1 .xmm2 .xmm0) fun s4 u4 e4 =>
    wp_word (VG.Proof.MlKem.X86_64.Z.upd_permw s4 .xmm0 .xmm3 .xmm0) fun s5 u5 e5 => WP.block_nil ?_
  have k13 := (k1.trans k2).trans e3
  refine ⟨fun e he => ?_, ((k13.trans e4).trans e5).mono (by simp)⟩
  obtain ⟨G, hG⟩ : ∃ G, G = grp 40 s.mem (s.gpr .rdi) := ⟨_, rfl⟩
  have hb : ∀ t < 20, (s.mem (s.gpr .rdi + BitVec.ofNat 64 (2 * t))).toNat + 256 * (s.mem (s.gpr .rdi + BitVec.ofNat 64 (2 * t + 1))).toNat = gw G t :=
    fun t ht => by rw [← grp_byte (d := 40) (by omega_using [ht]), ← grp_byte (d := 40) (by omega_using [ht]), ← hG, bytes_word]
  have hj : ∀ w < 32, (s3.zword .xmm0 w).toNat = gw G (if w < 16 then w else w - 12) := fun w hw => by
    rw [u3.val w hw]
    split
    · rename_i h
      rw [zword_congr k2 (by decide) hw, v1 _ h, off_add, off_add, Nat.zero_add, Nat.zero_add, hb _ (by omega_using [h])]
    · rename_i h
      rw [v2 _ (by omega_using [hw]), k1.mem, off_add, off_add, show 8 + 2 * (w - 16) = 2 * (w - 12) by omega_using [h],
        show 8 + (2 * (w - 16) + 1) = 2 * (w - 12) + 1 by omega_using [h], hb _ (by omega_using [hw])]
  have hp : ∀ k < 2, ∀ i < 32, ∀ x : BitVec 16, x.toNat = ixt k i →
      (s3.zword .xmm0 (x.toNat % 32)).toNat = gw G (sw (16 * k + i / 2) + i % 2) := fun k hk i hi x hx => by
    obtain ⟨a, -, c⟩ := ixt_ok k hk i hi
    rw [hx, Nat.mod_eq_of_lt a, hj _ a, c]
  have h4 : ∀ i < 32, (s4.zword .xmm1 i).toNat = gw G (sw (i / 2) + i % 2) := fun i hi => by
    rw [u4.val i hi, hp 0 (by decide) i hi _ (by rw [zword_congr k13 (by decide) hi, hc.ix0 i hi]), Nat.mul_zero, Nat.zero_add]
  have h5 : ∀ i < 32, (s5.zword .xmm0 i).toNat = gw G (sw (16 + i / 2) + i % 2) := fun i hi => by
    rw [u5.val i hi, u4.other .xmm0 (by decide) _ (Nat.mod_lt _ (by decide)),
      hp 1 (by decide) i hi _ (by rw [u4.other .xmm3 (by decide) i hi, zword_congr k13 (by decide) hi, hc.ix1 i hi]), Nat.mul_one]
  constructor
  · rw [zdword_toNat, u5.other .xmm1 (by decide) _ (by omega_using [he]), u5.other .xmm1 (by decide) _ (by omega_using [he]),
      h4 _ (by omega_using [he]), h4 _ (by omega_using [he]), show 2 * e / 2 = e by omega_using [], show (2 * e + 1) / 2 = e by omega_using [],
      show 2 * e % 2 = 0 by omega_using [], show (2 * e + 1) % 2 = 1 by omega_using [], Nat.add_zero, gw_pair, ← hG]
  · rw [zdword_toNat, h5 _ (by omega_using [he]), h5 _ (by omega_using [he]), show 2 * e / 2 = e by omega_using [],
      show (2 * e + 1) / 2 = e by omega_using [], show 2 * e % 2 = 0 by omega_using [], show (2 * e + 1) % 2 = 1 by omega_using [],
      Nat.add_zero, gw_pair, ← hG]

/-- `vpsllvd` on registers below `zmm16`. -/
theorem upd_sllv (s : State) (d a b : XReg) :
    DUpd s ((E5Op.vvar .vpsllvd (.lo d) (.lo a) (.lo b)).exec s) d fun e =>
      if (s.zdword b e).toNat < 32 then s.zdword a e <<< (s.zdword b e).toNat else 0 :=
  (DUpd.setZ s d fun l => VVarOp.vpsllvd.eval (s.zlane a l) (s.zlane b l)).congr fun e he => by
    rcases (by omega_using [] : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;>
      simp only [State.zdword, VVarOp.eval, h, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem wp_e5d {o : E5Op} {d : XReg} {v : Nat → BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (h : DUpd s (o.exec s) d v) (k : ∀ s', DUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.e5op o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

/-- The shifts. -/
def t1Fin : List Instr := [zsh .vpsrld .xmm1 .xmm1 22, zsh .vpslld .xmm1 .xmm1 13, zsh .vpsrld .xmm0 .xmm0 22, zsh .vpslld .xmm0 .xmm0 13]

theorem t1Fin_eval (x : XReg → BitVec 32) : ops t1Fin = true ∧ dsts t1Fin = [.xmm1, .xmm1, .xmm0, .xmm0] ∧
    eval t1Fin x .xmm1 = (x .xmm1 >>> 22) <<< 13 ∧ eval t1Fin x .xmm0 = (x .xmm0 >>> 22) <<< 13 :=
  ⟨by decide, by decide, rfl, rfl⟩

/-- A field: moved to the top, down to its bottom and up 13. -/
theorem t1_field {G j : Nat} (hj : j < 32) {x c : BitVec 32} (hx : x.toNat = G / 2 ^ (16 * sw j) % 2 ^ 32) (hc : c.toNat = 22 - sr j) :
    (((if c.toNat < 32 then x <<< c.toNat else 0) >>> 22) <<< 13) = BitVec.ofNat 32 (G / 2 ^ (10 * j) % 2 ^ 10) <<< 13 := by
  obtain ⟨e1, e2, -⟩ := sw_ok j hj
  rw [ifp (by omega_using [hc]), BitVec.shiftLeft_eq_mul_twoPow x c.toNat]
  refine congrArg (fun y : BitVec 32 => y <<< (13 : Nat)) (BitVec.eq_of_toNat_eq ?_)
  rw [show (22 : Nat) = 32 - 10 from rfl, field_top (r := sr j) e2 (by rw [BitVec.toNat_twoPow, hc, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega_using [e2]))]),
    hx, VG.Proof.MlKem.mod_pow_div_mod _ e2, Nat.div_div_eq_div_mul, ← Nat.pow_add, e1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide))]

theorem t1_group : UGroupOk (t1Vec ++ ([.alu .sub .rcx (.imm 1)] : List Instr)) (fun y => BitVec.ofNat 32 y <<< 13) 10 32 40 T1C := by
  intro s hc hin hout _
  rw [show t1Vec ++ ([.alu .sub .rcx (.imm 1)] : List Instr) = [.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rdi 8),
    .zop (.vshufi32x4 .xmm0 .xmm0 .xmm1 0x44), .zop (.vpermw .xmm1 .xmm2 .xmm0), .zop (.vpermw .xmm0 .xmm3 .xmm0)] ++
      (.e5op (.vvar .vpsllvd (.lo .xmm1) (.lo .xmm1) (.lo .xmm4)) :: .e5op (.vvar .vpsllvd (.lo .xmm0) (.lo .xmm0) (.lo .xmm4)) ::
      (t1Fin ++ ([zst .rsi .xmm1] ++ ([.vmovdqu32Store (at_ .rsi 64) .xmm0] ++ ([.alu .add .rdi (.imm (BitVec.ofNat 32 40))] ++
      ([zadd .rsi 2] ++ ([.alu .sub .rcx (.imm 1)] : List Instr))))))) from rfl, WP.block_append_iff]
  refine WP.mono (t1_words hc hin) fun s1 ⟨v1, k1⟩ => ?_
  refine wp_e5d (upd_sllv s1 .xmm1 .xmm1 .xmm4) fun s2 u2 => wp_e5d (upd_sllv s2 .xmm0 .xmm0 .xmm4) fun s3 u3 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (eval_ok (t1Fin_eval (fun _ => 0)).1 s3) fun s4 ⟨k4, v4⟩ => ?_
  rw [(t1Fin_eval (fun _ => 0)).2.1] at k4
  have k14 := ((k1.trans u2.same).trans u3.same).trans k4
  have c4 : ∀ e < 16, (s2.zdword .xmm4 e).toNat = 22 - sr e ∧ (s1.zdword .xmm4 e).toNat = 22 - sr e := fun e he => by
    rw [u2.other .xmm4 (by decide) e he, k1.other .xmm4 (by decide) e he]
    exact ⟨hc.cnt e he, hc.cnt e he⟩
  have hv1 : ∀ e < 16, s4.zdword .xmm1 e = BitVec.ofNat 32 (grp 40 s.mem (s.gpr .rdi) / 2 ^ (10 * e) % 2 ^ 10) <<< 13 := fun e he => by
    rw [v4 e he, (t1Fin_eval _).2.2.1, u3.other .xmm1 (by decide) e he, u2.val e he]
    exact t1_field (by omega_using [he]) (v1 e he).1 (c4 e he).2
  have hv0 : ∀ e < 16, s4.zdword .xmm0 e = BitVec.ofNat 32 (grp 40 s.mem (s.gpr .rdi) / 2 ^ (10 * (16 + e)) % 2 ^ 10) <<< 13 := fun e he => by
    rw [v4 e he, (t1Fin_eval _).2.2.2, u3.val e he, u2.other .xmm0 (by decide) e he]
    refine t1_field (by omega_using [he]) (v1 e he).2 ?_
    rw [(c4 e he).1, ← (sw_ok (16 + e) (by omega_using [he])).2.2, show (16 + e) % 16 = e by omega_using [he]]
  -- The stores.
  rw [WP.block_append_iff]
  have hi1 : InRegions s4.wr (s4.ea (VG.Impl.MlKem.X86_64.at_ .rsi 0)) 64 := by
    rw [VG.Proof.MlKem.X86_64.ea_at, k14.wr, k14.gpr]; exact hout 0 64 (by decide)
  refine WP.mono (VG.Proof.MlKem.X86_64.Z.zstore_ok (r := .xmm1) hi1) fun s5 h5 => ?_
  obtain ⟨m5, g5, rd5, wr5, z5⟩ : s5.mem = s4.mem.writeW (s4.ea (VG.Impl.MlKem.X86_64.at_ .rsi 0)) (s4.zmm .xmm1) ∧ s5.gpr = s4.gpr ∧
      s5.rd = s4.rd ∧ s5.wr = s4.wr ∧ s5.zmm .xmm0 = s4.zmm .xmm0 := by
    rw [h5]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have zd5 : ∀ r e, s5.zdword r e = s4.zdword r e := fun r e => by rw [h5]; rfl
  rw [WP.block_append_iff]
  have hi2 : InRegions s5.wr (s5.ea (VG.Impl.MlKem.X86_64.at_ .rsi 64)) 64 := by
    rw [VG.Proof.MlKem.X86_64.ea_at, wr5, g5, k14.wr, k14.gpr]; exact hout 16 64 (by decide)
  refine WP.mono (VG.Proof.MlKem.X86_64.Z.zstore_ok (r := .xmm0) hi2) fun s6 h6 => ?_
  obtain ⟨m6', g6', rd6, wr6⟩ : s6.mem = s5.mem.writeW (s5.ea (VG.Impl.MlKem.X86_64.at_ .rsi 64)) (s5.zmm .xmm0) ∧ s6.gpr = s5.gpr ∧
      s6.rd = s5.rd ∧ s6.wr = s5.wr := by
    rw [h6]; exact ⟨rfl, rfl, rfl, rfl⟩
  have g6 : s6.gpr = s.gpr := by rw [g6', g5]; exact k14.gpr
  have z6 : ∀ r e, s6.zdword r e = s4.zdword r e := fun r e => by rw [← zd5]; rw [h6]; rfl
  have m6 : s6.mem = (s.mem.writeW (s.gpr .rsi) (s4.zmm .xmm1)).writeW (s.gpr .rsi + BitVec.ofNat 64 64) (s4.zmm .xmm0) := by
    rw [m6', m5, z5, VG.Proof.MlKem.X86_64.ea_at, VG.Proof.MlKem.X86_64.ea_at, add_ofNat_zero, g5, k14.gpr, k14.mem]
  have r6 : s6.rd = s.rd ∧ s6.wr = s.wr := ⟨by rw [rd6, rd5, k14.rd], by rw [wr6, wr5, k14.wr]⟩
  rw [WP.block_append_iff]
  refine WP.mono (addi_ok s6 .rdi (n := 40) (by decide)) fun s7 o7 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zadd_ok s7 .rsi (k := 2) (by decide)) fun s8 o8 => WP.mono (VG.Proof.MlDsa.X86_64.Arith.Avx512.zdec_ok s8 .rcx) fun s9 ⟨o9, hz⟩ => ?_
  have hm : s9.mem = (s.mem.writeW (s.gpr .rsi) (s4.zmm .xmm1)).writeW (s.gpr .rsi + BitVec.ofNat 64 64) (s4.zmm .xmm0) := by
    rw [o9.mem, o8.mem, o7.mem, m6]
  have hcx : s8.gpr .rcx = s.gpr .rcx := by rw [o8.keep.gpr (by decide), o7.keep.gpr (by decide), g6]
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hm]
    show _ = BitVec.ofNat 32 (grp 40 s.mem (s.gpr .rdi) / 2 ^ (10 * j) % 2 ^ 10) <<< 13
    by_cases hj16 : j < 16
    · rw [Mem.readW_writeW_sep (Offset.sep _ (d := 4 * j) (n := 4) (e := 64) (k := 64) (by omega_using [hj16]) (by omega_using [hj16]) (by decide)) (by decide),
        ← hv1 j hj16]
      refine (readW_writeW_inside s.mem (s.gpr .rsi) (s4.zmm .xmm1) (k := 4 * j) (n := 4) (by omega_using [hj16]) (by decide)).trans ?_
      rw [State.zdword, ← State.zmm_extract s4 .xmm1 (l := j / 4) (q := j % 4) (by omega_using [hj16]) (by omega_using []),
        show 8 * (16 * (j / 4) + 4 * (j % 4)) = 8 * (4 * j) by omega_using []]
    · obtain ⟨j, rfl⟩ : ∃ j', j = 16 + j' := ⟨j - 16, by omega_using [hj16]⟩
      have hj' : j < 16 := by omega_using [hj]
      rw [show s.gpr .rsi + BitVec.ofNat 64 (4 * (16 + j)) = s.gpr .rsi + BitVec.ofNat 64 64 + BitVec.ofNat 64 (4 * j) by
        rw [off_add]; congr 2; omega_using [], ← hv0 _ hj']
      refine (readW_writeW_inside _ (s.gpr .rsi + BitVec.ofNat 64 64) (s4.zmm .xmm0) (k := 4 * j) (n := 4) (by omega_using [hj']) (by decide)).trans ?_
      rw [State.zdword, ← State.zmm_extract s4 .xmm0 (l := j / 4) (q := j % 4) (by omega_using [hj']) (by omega_using []),
        show 8 * (16 * (j / 4) + 4 * (j % 4)) = 8 * (4 * j) by omega_using []]
  · rw [hm]
    exact Frame.writeW (Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Offset.contains_base _ (d := 0) (by decide) (by decide) |> fun h => by
      rwa [add_ofNat_zero] at h)) (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
  · rw [o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.val, g6]
  · rw [o9.keep.gpr (by decide), o8.val, o7.keep.gpr (by decide), g6]
  · rw [o9.val, hcx]
  · rw [hz, hcx]
  · have k6 : Keep [] s s6 := ⟨fun r _ => by rw [g6], r6.1, r6.2⟩
    exact (((k6.trans o7.keep).trans o8.keep).trans o9.keep).mono (by simp)
  · exact hc.keep (ds := [.xmm0, .xmm1] ++ [.xmm1] ++ [.xmm0] ++ [.xmm1, .xmm1, .xmm0, .xmm0]) (by simp) fun r hr e he => by
      rw [o9.zd, o8.zd, o7.zd, z6, k14.other r hr e he]

/-- Quadword `2 l + i` of row `k`, of the table. -/
abbrev t1l (k l : Nat) : BitVec 128 := t1Tab.getD (8 * k + (2 * l + 1)) 0 ++ t1Tab.getD (8 * k + 2 * l) 0

theorem t1row_ok {s : State} {r : XReg} {k : Nat} (hk : k < 3) (hb : s.gpr .rax = s.syms t1Tbl) :
    WP isa (.block [t1row r k]) s fun s' => (∀ l < 4, s'.zlane r l = t1l k l) ∧ Same [r] s s' := by
  have hn : (s.ea (at_ .rax (64 * k)) - s.gpr (at_ .rax (64 * k)).base).toNat = 64 * k := by
    rw [ea_at', show (at_ .rax (64 * k)).base = .rax from rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [t1row, exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [show t1Tab.length = 24 from by decide]; omega_using [hk]⟩], WP.block_nil ⟨fun l hl => ?_,
      (DUpd.setZ s r fun l => t1Tab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ t1Tab.getD (64 * k / 8 + 2 * l) 0).same⟩⟩
  rw [State.zlane_setZ _ _ _ _ _ _ _ hl, ifp rfl, show 64 * k / 8 = 8 * k by omega_using []]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem t1rows_ix : ∀ k < 2, ∀ i < 32, (VG.X86_64.word (t1l k (i / 8)) (i % 8)).toNat = ixt k i := by decide

theorem t1rows_c : ∀ e < 16, (dword (t1l 2 (e / 4)) (e % 4)).toNat = 22 - sr e := by decide

theorem t1cst_ok (s : State) :
    WP isa (.block (([.leaSym .rax t1Tbl, t1row .xmm2 0, t1row .xmm3 1, t1row .xmm4 2] : List Instr) ++ ([.mov32 .rcx (.imm (BitVec.ofNat 32 8))] : List Instr))) s
      fun s' => (s'.gpr .rcx = BitVec.ofNat 64 (256 / 32) ∧ s'.mem = s.mem ∧ T1C s') ∧ Keep [.rax, .rcx] s s' := by
  rw [show (([.leaSym .rax t1Tbl, t1row .xmm2 0, t1row .xmm3 1, t1row .xmm4 2] : List Instr) ++ ([.mov32 .rcx (.imm (BitVec.ofNat 32 8))] : List Instr)) =
      .leaSym .rax t1Tbl :: ([t1row .xmm2 0] ++ ([t1row .xmm3 1] ++ ([t1row .xmm4 2] ++ [.mov32 .rcx (.imm (BitVec.ofNat 32 8))]))) from rfl]
  refine WP.block_cons_iff.mpr ⟨s.setReg .rax (s.syms t1Tbl), rfl, ?_⟩
  have o1 := one_of s .rax (s.syms t1Tbl)
  generalize s.setReg .rax (s.syms t1Tbl) = s1 at o1
  rw [WP.block_append_iff]
  refine WP.mono (t1row_ok (k := 0) (by decide) (by rw [o1.val, o1.syms])) fun s2 ⟨v2, k2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (t1row_ok (k := 1) (by decide) (by rw [k2.gpr, k2.syms, o1.val, o1.syms])) fun s3 ⟨v3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (t1row_ok (k := 2) (by decide) (by rw [k3.gpr, k3.syms, k2.gpr, k2.syms, o1.val, o1.syms])) fun s4 ⟨v4, k4⟩ =>
    WP.mono (VG.Proof.MlDsa.X86_64.Arith.Avx512.zcnt_ok s4 .rcx (n := 8) (by decide))
    fun s5 o5 => ⟨⟨o5.val, by rw [o5.mem, k4.mem, k3.mem, k2.mem, o1.mem], ⟨fun i hi => ?_, fun i hi => ?_, fun e he => ?_⟩⟩, ?_⟩
  · rw [zdword_word, o5.zd, k4.other _ (by decide) _ (by omega_using [hi]), k3.other _ (by decide) _ (by omega_using [hi]),
      ← zdword_word, State.zword, v2 _ (by omega_using [hi]), t1rows_ix 0 (by decide) i hi]
  · rw [zdword_word, o5.zd, k4.other _ (by decide) _ (by omega_using [hi]), ← zdword_word, State.zword, v3 _ (by omega_using [hi]),
      t1rows_ix 1 (by decide) i hi]
  · rw [o5.zd, State.zdword, v4 _ (by omega_using [he]), t1rows_c e he]
  · have k24 : Keep [] s1 s4 := ⟨fun r _ => by rw [k4.gpr, k3.gpr, k2.gpr], by rw [k4.rd, k3.rd, k2.rd], by rw [k4.wr, k3.wr, k2.wr]⟩
    exact ((o1.keep.trans k24).trans o5.keep).mono (by simp)

theorem t1_wp {s₀ : State} (hp : unpackT1K.pre s₀) :
    WP isa unpackT1Z s₀ fun s' => unpackT1K.post s₀ s' ∧ Frame [pR (s₀.gpr .rsi)] s₀.mem s'.mem := by
  obtain ⟨hrd, hwr, hsep, -, -⟩ := hp
  have hs : Shape 10 32 40 := ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩
  refine WP.seq (WP.mono (Q := fun s' => unpackT1K.post s₀ s' ∧ Frame [pR (s₀.gpr .rsi)] s₀.mem s'.mem) (WP.mono
    (ugroups_ok t1_group hs (v := s₀.gpr .rdi) (p := s₀.gpr .rsi) (s₀ := s₀)
    (by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _)) (by rw [hwr]; exact List.mem_singleton_self _) hsep
    (t1cst_ok s₀) rfl rfl rfl rfl rfl)
    fun s' ⟨hc, hf, _⟩ => ⟨?_, hf⟩) fun s₃ ⟨hP, hF⟩ => WP.mono (VG.Proof.MlDsa.X86_64.Round.Avx512.yepi_ok s₃) fun s₄ ⟨m₄, _⟩ =>
      ⟨by simp only [unpackT1K, m₄]; exact hP, by rw [m₄]; exact hF⟩)
  refine polyIs_of_toNat fun i hi => ?_
  obtain hy : inNum s₀.mem (s₀.gpr .rdi) 10 / 2 ^ (10 * i) % 2 ^ 10 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  rw [hc i hi, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega_using []), Nat.shiftLeft_eq, Vector.getElem_map,
    simpleBitUnpack_get _ _ hi, show bitlen t1Max = 10 by decide, ofInt_t1 hy, Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide))]

theorem t1_correct (s : State) (hs : unpackT1K.pre s) :
    ∃ t s', Exec isa unpackT1Z s t s' ∧ abiPreserved s s' ∧ unpackT1K.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := unpackT1Z) [.rax, .rcx, .rsi, .rdi, .r10, .r11] (t1_wp hs) (writesOnly_of (by decide +kernel))
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.2)), hb⟩

theorem t1_ct : ConstantTime isa unpackT1K.pre unpackT1K.pub unpackT1Z :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rsi, .rsp] [])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2])
      fun r hr => absurd hr List.not_mem_nil)
    (by taint_decide)

theorem t1_verified : Verified X86_64.target unpackT1Z (unpackT1Contract X86_64.abi) :=
  Verified.of_correct t1_correct t1_ct unpackT1_implies

end VG.Proof.MlDsa.X86_64.UnpackZ
