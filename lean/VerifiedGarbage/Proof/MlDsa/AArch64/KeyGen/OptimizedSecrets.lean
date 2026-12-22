module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedSecrets
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.EtaPack
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.EtaParse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MaskThree
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RowPack
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMaskBytes
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.W1
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.EtaPack
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public meta import VerifiedGarbage.Proof.Framework.AArch64.Taint

/-!
# ML-DSA on AArch64: packing the secrets, verified

`code` writes the encodings of the three polynomials whose coefficients are those of
the half-bytes in its buffer (`Post`), and leaks nothing but its pointers. The proof
follows single bits, as that of `RowPack` does.
-/

@[expose] public section
namespace VG.Proof.MlDsa.AArch64.Optimized.EtaPack

open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.AesGcm.AArch64 (rel_taint ct_of)
open VG.Impl.MlDsa.AArch64.Optimized.EtaParse (bound)
open VG.Impl.MlDsa.AArch64.Optimized.EtaPack (field etas consts name words load join pack body code)
open VG.Proof.MlKem.AArch64 (VUpd VChg wp_vop wp_ldrq wp_strq)
open VG.Proof.MlDsa.AArch64.Optimized.EtaParse (coeffI)
open VG.Proof.MlDsa.AArch64.Optimized.RowPack (fbit word_bit byte_bit sli_bit sli32_bit Ch wp_adv wp_back write_at write_off pack_bit bytes_eq)

/-! ## Bits of vectors -/

/-- The bits of a coefficient. -/
abbrev wd (η : Nat) : Nat := if η = 2 then 3 else 4

theorem sli8_bit (x y : BitVec 128) {sh e j : Nat} (he : e < 16) (hj : j < 8) :
    (VArr.b16.map2 (fun w a b => VShiftOp.eval .sli sh w a b) x y).getLsbD (8 * e + j) = if j < sh then (vbyte x e).getLsbD j else (vbyte y e).getLsbD (j - sh) := by
  rw [← byte_bit _ _ hj, VArr.map2, vbyte_ofVBytes _ he, sli_bit _ _ hj]

theorem half_bit (x : BitVec 128) {i : Nat} : x.getLsbD i = (vhalf x (i / 16)).getLsbD (i % 16) := by
  rw [VG.Proof.MlKem.AArch64.Ntt16.getLsbD_vhalf _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

theorem join16_bit (x y z : BitVec 128) {i : Nat} (hi : i < 128) (h : i % 16 < 12) :
    (VArr.h8.map2 (fun w a b => VShiftOp.eval .sli 6 w a b) x (VArr.h8.map2 (fun w a b => VShiftOp.eval .ushr 8 w a b) y z)).getLsbD i =
      if i % 16 < 6 then x.getLsbD i else z.getLsbD (i + 2) := by
  have hs : i % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [half_bit, VG.Proof.MlKem.AArch64.Ntt16.vhalf_map2 _ _ _ (by omega), sli_bit _ _ hs]
  split
  · rw [← half_bit]
  · rw [VG.Proof.MlKem.AArch64.Ntt16.vhalf_map2 _ _ _ (by omega)]
    simp only [VShiftOp.eval]
    rw [BitVec.getLsbD_ushiftRight, half_bit z, show (i + 2) / 16 = i / 16 by omega, show (i + 2) % 16 = 8 + (i % 16 - 6) by omega]

theorem join32_bit (x y z : BitVec 128) {i : Nat} (hi : i < 128) (h : i % 32 < 24) :
    (VArr.s4.map2 (fun w a b => VShiftOp.eval .sli 12 w a b) x (VArr.s4.map2 (fun w a b => VShiftOp.eval .ushr 16 w a b) y z)).getLsbD i =
      if i % 32 < 12 then x.getLsbD i else z.getLsbD (i + 4) := by
  rw [sli32_bit _ _ hi]
  split
  · rfl
  · rw [word_bit, VG.Proof.MlKem.AArch64.vword_map2 _ _ _ (by omega)]
    simp only [VShiftOp.eval]
    rw [BitVec.getLsbD_ushiftRight, word_bit z, show (i + 4) / 32 = (i - 12) / 32 by omega, show (i + 4) % 32 = 16 + (i - 12) % 32 by omega]

/-! ## The constants -/

structure Cst (η : Nat) (v : VReg → BitVec 128) : Prop where
  f : ∀ i < 16, (vbyte (v .v16) i).toNat = field η i ^^^ η
  e : ∀ i < 128, i % 32 < 8 * wd η → (v .v17).getLsbD i = η.testBit (i % 32 % wd η)
  t : η = 2 → ∀ i < 12, (vbyte (v .v18) i).toNat = i + i / 3

variable {s : State} {is : List Instr} {Q : State → Prop}

theorem Cst.chg {η : Nat} {vs : List VReg} {t : State} (h : Cst η s.v) (hc : VChg vs s t) (hv : ∀ r ∈ [VReg.v16, .v17, .v18], r ∉ vs := by decide) : Cst η t.v :=
  ⟨by rw [hc.get _ (hv _ (by simp))]; exact h.f, by rw [hc.get _ (hv _ (by simp))]; exact h.e, by rw [hc.get _ (hv _ (by simp))]; exact h.t⟩

theorem tbl_field {η : Nat} {T x : BitVec 128} (hT : ∀ i < 16, (vbyte T i).toNat = field η i ^^^ η) {i : Nat} (hi : i < 16) :
    (vbyte (ofVBytes fun i => let idx := (vbyte x i).toNat; if idx < 16 then vbyte T idx else 0) i).toNat = field η (vbyte x i).toNat ^^^ η := by
  rw [vbyte_ofVBytes _ hi]
  by_cases h : (vbyte x i).toNat < 16
  · exact (congrArg _ (ite_eq_left h)).trans (hT _ h)
  · refine (congrArg _ (ite_eq_right h)).trans ?_
    rw [field, ite_eq_right (by unfold bound; split <;> omega), Nat.xor_self]; rfl

/-! ## Thirty-two coefficients -/

/-- The bytes of the fields `F`. -/
abbrev Bytes (η : Nat) (x : BitVec 128) (F : Nat → Nat) : Prop := ∀ i < 4 * wd η, ∀ j < 8, (vbyte x i).getLsbD j = fbit (wd η) F (8 * i + j)

/-- The fields of the half-bytes `B`, joined by twos. -/
theorem twos_bit {d : Nat} {x y : BitVec 128} {P : Nat → Nat} (h : ∀ i < 16, (vbyte x i).toNat = P i) (h' : ∀ i < 16, (vbyte y i).toNat = P (16 + i))
    {e j : Nat} (he : e < 16) (hj : j < 8) (hd : j < 2 * d) :
    (VArr.b16.map2 (fun w a b => VShiftOp.eval .sli d w a b) (VPermOp.eval .uzp1 .b16 x y) (VPermOp.eval .uzp2 .b16 x y)).getLsbD (8 * e + j) =
      (P (2 * e + j / d)).testBit (j % d) := by
  have hx {i j : Nat} (hi : i < 16) : (vbyte x i).getLsbD j = (P i).testBit j := by rw [← h i hi]; rfl
  have hy {i j : Nat} (hi : i < 16) : (vbyte y i).getLsbD j = (P (16 + i)).testBit j := by rw [← h' i hi]; rfl
  rw [sli8_bit _ _ he hj, W1.uzp1_byte _ _ he, W1.uzp2_byte _ _ he]
  by_cases c : j < d
  · rw [ite_eq_left c, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
    split
    · rw [hx (by omega)]; rfl
    · rw [hy (by omega)]; exact congrArg (fun a => (P a).testBit j) (by omega)
  · rw [ite_eq_right c, show j / d = 1 from Nat.div_eq_of_lt_le (by omega) (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    split
    · rw [hx (by omega)]
    · rw [hy (by omega)]; exact congrArg (fun a => (P a).testBit (j - d)) (by omega)

theorem bit_xor (a b : Nat) (k : Nat) : ((a ^^^ b).testBit k ^^ b.testBit k) = a.testBit k := by
  rw [Nat.testBit_xor]; cases a.testBit k <;> cases b.testBit k <;> rfl

/-- `join`, for the fields of three bits. -/
theorem join_bit {x y z : BitVec 128} {P : Nat → Nat} (h : ∀ e < 16, ∀ j < 6, x.getLsbD (8 * e + j) = (P (2 * e + j / 3)).testBit (j % 3)) {w q : Nat} (hw : w < 4) (hq : q < 24) :
    (VArr.s4.map2 (fun w a b => VShiftOp.eval .sli 12 w a b) (VArr.h8.map2 (fun w a b => VShiftOp.eval .sli 6 w a b) x (VArr.h8.map2 (fun w a b => VShiftOp.eval .ushr 8 w a b) y x))
      (VArr.s4.map2 (fun w a b => VShiftOp.eval .ushr 16 w a b) z (VArr.h8.map2 (fun w a b => VShiftOp.eval .sli 6 w a b) x (VArr.h8.map2 (fun w a b => VShiftOp.eval .ushr 8 w a b) y x)))).getLsbD
        (32 * w + q) = (P (8 * w + q / 3)).testBit (q % 3) := by
  have e : (P (8 * w + q / 3)).testBit (q % 3) = x.getLsbD (8 * (4 * w + q / 6) + q % 6) := by
    rw [h _ (by omega) _ (by omega)]
    exact congr (congrArg _ (congrArg _ (by omega))) (by omega)
  rw [join32_bit _ _ _ (by omega) (by omega), e]
  split <;> rw [join16_bit _ _ _ (by omega) (by omega)] <;> split <;> exact congrArg _ (by omega)

theorem pack_ok {η : Nat} (hη : η = 2 ∨ η = 4) (hc : Cst η s.v) {p : Addr} {B : Nat → Nat} (hp : s.gpr .x0 = p) (hr : InRegions (s.rd ++ s.wr) p 32)
    (hB : ∀ i < 32, (s.mem (p + BitVec.ofNat 64 i)).toNat = B i)
    (k : ∀ t, VChg [.v0, .v1, .v2] s t → Bytes η (t.v .v0) (fun i => field η (B i)) → WP isa (.block is) t Q) :
    WP isa (.block (pack η ++ is)) s Q := by
  have rd {q : Addr} {i : Nat} (hi : i < 16) : vbyte (s.mem.read q 16) i = s.mem (q + BitVec.ofNat 64 i) := Mem.extractLsb'_read _ _ hi
  have hr0 : InRegions (s.rd ++ s.wr) p 16 := by
    have h := CallLay.inRegions_sub (off := 0) (l := 16) hr (by decide) (by decide)
    rwa [BitVec.add_zero] at h
  unfold pack
  simp only [List.cons_append, List.nil_append]
  refine Small.wp_ldpq (a := p) (by decide) (by rw [hp]; exact BitVec.add_zero _) hr0 (CallLay.inRegions_sub hr (by omega) (by omega)) fun a ha a0 a1 =>
    wp_vop rfl fun b hb => wp_vop rfl fun c hc' => wp_vop rfl fun d hd => wp_vop rfl fun e he => ?_
  have ce : VChg [.v0, .v1, .v2] s e := ((((ha.trans hb.chg).trans hc'.chg).trans hd.chg).trans he.chg).mono
  have cb := (hc.chg ha).f
  have cc := (hc.chg (ha.trans hb.chg)).f
  have f0 : ∀ i < 16, (vbyte (c.v .v0) i).toNat = field η (B i) ^^^ η := fun i hi => by
    rw [hc'.get .v0, hb.v]
    refine (tbl_field cb hi).trans ?_
    rw [a0, rd hi, hB i (by omega)]
  have f1 : ∀ i < 16, (vbyte (c.v .v1) i).toNat = field η (B (16 + i)) ^^^ η := fun i hi => by
    rw [hc'.v]
    refine (tbl_field cc hi).trans ?_
    rw [hb.get .v1, a1, rd hi, Offset.add_add, hB _ (by omega)]
  have e0 : e.v .v0 = VPermOp.eval .uzp1 .b16 (c.v .v0) (c.v .v1) := by rw [he.v, hd.get .v0, hd.get .v1]
  have e2 : e.v .v2 = VPermOp.eval .uzp2 .b16 (c.v .v0) (c.v .v1) := by rw [he.get .v2, hd.v]
  have x17 (u : State) (hu : VChg [.v0, .v1, .v2] s u) := (hc.chg hu).e
  rcases hη with rfl | rfl
  · simp only [↓ite_true, join, List.cons_append, List.nil_append]
    refine wp_vop rfl fun f hf => wp_vop rfl fun g hg => wp_vop rfl fun h hh => wp_vop rfl fun i hi => wp_vop rfl fun l hl => wp_vop rfl fun m hm => wp_vop rfl fun n hn => k n ?_ ?_
    · exact ((((((ce.trans hf.chg).trans hg.chg).trans hh.chg).trans hi.chg).trans hl.chg).trans hm.chg |>.trans hn.chg).mono
    have hx : ∀ e < 16, ∀ j < 6, (f.v .v0).getLsbD (8 * e + j) = (field 2 (B (2 * e + j / 3)) ^^^ 2).testBit (j % 3) := fun i hi j hj => by
      rw [hf.v, e0, e2]
      exact twos_bit (P := fun i => field 2 (B i) ^^^ 2) f0 f1 hi (by omega) hj
    have hl' : ∀ w < 4, ∀ q < 24, (l.v .v0).getLsbD (32 * w + q) = (field 2 (B (8 * w + q / 3)) ^^^ 2).testBit (q % 3) := fun w hw q hq => by
      rw [hl.v, hi.v, hi.get .v0, hh.v, hh.get .v1, hg.v, hg.get .v0]
      exact join_bit (P := fun i => field 2 (B i) ^^^ 2) hx hw hq
    have cl : VChg [.v0, .v1, .v2] s l := (((((ce.trans hf.chg).trans hg.chg).trans hh.chg).trans hi.chg).trans hl.chg).mono
    intro i hi j hj
    rw [hn.v]
    have hi : i < 12 := hi
    have h18 := (hc.chg (cl.trans hm.chg)).t rfl i hi
    refine (congrArg (BitVec.getLsbD · j) (EtaParse.tbl_byte (by omega) h18 (by omega))).trans ?_
    rw [byte_bit _ _ hj, hm.v, show 8 * (i + i / 3) + j = 32 * (i / 3) + (8 * (i % 3) + j) by omega]
    show (l.v .v0 ^^^ l.v .v17).getLsbD _ = _
    rw [BitVec.getLsbD_xor, hl' _ (by omega) _ (by omega), x17 l cl _ (by omega) (show _ < 24 by omega), fbit]
    show ((field 2 (B (8 * (i / 3) + (8 * (i % 3) + j) / 3)) ^^^ 2).testBit ((8 * (i % 3) + j) % 3) ^^ Nat.testBit 2 ((32 * (i / 3) + (8 * (i % 3) + j)) % 32 % 3)) =
      (field 2 (B ((8 * i + j) / 3))).testBit ((8 * i + j) % 3)
    rw [show (32 * (i / 3) + (8 * (i % 3) + j)) % 32 = 8 * (i % 3) + j by omega, bit_xor]
    exact congr (congrArg _ (congrArg _ (congrArg _ (by omega)))) (by omega)
  · simp only [show ((4 : Nat) = 2) = False by decide, ↓ite_false, List.cons_append, List.nil_append]
    refine wp_vop rfl fun f hf => wp_vop rfl fun g hg => k g ?_ ?_
    · exact ((ce.trans hf.chg).trans hg.chg).mono
    intro i hi j hj
    have hi : i < 16 := hi
    rw [byte_bit _ _ hj, hg.v]
    show (f.v .v0 ^^^ f.v .v17).getLsbD _ = _
    rw [BitVec.getLsbD_xor, hf.v, e0, e2, x17 f ((ce.trans hf.chg).mono) _ (by omega) (show _ < 32 by omega)]
    rw [twos_bit (P := fun i => field 4 (B i) ^^^ 4) f0 f1 hi hj (by omega)]
    show ((field 4 (B (2 * i + j / 4)) ^^^ 4).testBit (j % 4) ^^ Nat.testBit 4 ((8 * i + j) % 32 % 4)) = (field 4 (B ((8 * i + j) / 4))).testBit ((8 * i + j) % 4)
    rw [show (8 * i + j) % 32 % 4 = j % 4 by omega, bit_xor]
    exact congr (congrArg _ (congrArg _ (congrArg _ (by omega)))) (by omega)

/-! ## The loop -/

theorem fbit_shift {d : Nat} (hd : 0 < d) (c : Nat) (F : Nat → Nat) (p : Nat) : fbit d (fun e => F (c + e)) p = fbit d F (c * d + p) := by
  rw [fbit, fbit, Nat.mul_comm, Nat.mul_add_mod, Nat.mul_add_div hd]

/-- The bytes written. -/
abbrev size (η : Nat) : Nat := 92 * wd η + 16

/-- The half-bytes at `b`, and the output at `o`. -/
structure Env (η : Nat) (b o : Addr) (r : State) : Prop where
  rb : InRegions (r.rd ++ r.wr) b 768
  wo : InRegions r.wr o (size η)
  dj : (Region.mk b 768).Disjoint ⟨o, size η⟩

/-- The fields of the half-bytes at `b`. -/
abbrev fields (η : Nat) (m : Mem) (b : Addr) (c : Nat) : Nat := field η (m (b + BitVec.ofNat 64 c)).toNat

structure Inv (η : Nat) (b o : Addr) (r : State) (k : Nat) (s : State) : Prop where
  cst : Cst η s.v
  x0 : s.gpr .x0 = b + BitVec.ofNat 64 (32 * k)
  x1 : s.gpr .x1 = o + BitVec.ofNat 64 (4 * wd η * k)
  rd : s.rd = r.rd
  wr : s.wr = r.wr
  frame : Frame [⟨o, size η⟩] r.mem s.mem
  out : ∀ i < 4 * wd η * k, ∀ j < 8, (s.mem (o + BitVec.ofNat 64 i)).getLsbD j = fbit (wd η) (fields η r.mem b) (8 * i + j)

theorem wd_cases {η : Nat} (hη : η = 2 ∨ η = 4) : wd η = 3 ∨ wd η = 4 := by
  rcases hη with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem body_ok {η : Nat} (hη : η = 2 ∨ η = 4) {b o : Addr} {r : State} (hE : Env η b o r) {k : Nat} (hk : k < 24) (hi : Inv η b o r k s) :
    WP isa (.block (body η)) s fun t => Inv η b o r (k + 1) t ∧ t.gpr .x3 = s.gpr .x3 - BitVec.ofNat 64 1 := by
  have hw := wd_cases hη
  have e12 : (if η = 2 then 12 else 16) = 4 * wd η := by rcases hη with rfl | rfl <;> rfl
  have hB : ∀ i < 32, (s.mem (b + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 i)).toNat = (r.mem (b + BitVec.ofNat 64 (32 * k + i))).toNat := fun i h => by
    rw [Offset.add_add, RowPack.kept hi.frame hE.dj (by omega) (by decide)]
  unfold body
  rw [e12]
  refine pack_ok hη hi.cst hi.x0 (by rw [hi.rd, hi.wr]; exact CallLay.inRegions_sub hE.rb (by omega) (by omega)) hB fun a ha a0 => ?_
  have io : InRegions s.wr (o + BitVec.ofNat 64 (4 * wd η * k)) 16 := by
    rw [hi.wr]; refine CallLay.inRegions_sub hE.wo ?_ ?_ <;> rcases hw with h | h <;> simp only [size, h] <;> omega
  refine wp_strq (a := o + BitVec.ofNat 64 (4 * wd η * k)) (by decide) (by rw [ha.gpr, hi.x1]; exact BitVec.add_zero _) (by rw [ha.wr]; exact io)
    fun c hc => wp_adv (by decide) fun d hd d0 dm => wp_adv (by omega) fun e he e1 em => wp_back (by decide) fun f hf f3 fm => VG.Proof.MlKem.AArch64.wp_nil ?_
  have cf := ((((Ch.ofV ha).trans (Ch.ofM hc)).trans hd).trans he).trans hf |>.mono (gs' := [.x0, .x1, .x3]) (vs' := [.v0, .v1, .v2])
  have mf : f.mem = s.mem.write (o + BitVec.ofNat 64 (4 * wd η * k)) 16 (a.v .v0) := by rw [fm, em, dm, hc.mem, ha.mem]
  refine ⟨⟨hi.cst.chg (t := { s with v := f.v }) (vs := [.v0, .v1, .v2]) ⟨cf.v, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, cf.rd.trans hi.rd, cf.wr.trans hi.wr, ?_, fun i h j hj => ?_⟩, ?_⟩
  · rw [hf.gpr _ (by decide), he.gpr _ (by decide), d0, hc.gpr, ha.gpr, hi.x0, Offset.add_add]; rfl
  · rw [hf.gpr _ (by decide), e1, hd.gpr _ (by decide), hc.gpr, ha.gpr, hi.x1, Offset.add_add]; rfl
  · rw [mf]
    refine hi.frame.trans ((Frame.refl _ _).write (List.mem_singleton_self _) _ (Offset.contains_base o ?_ ?_)) <;> rcases hw with h | h <;> simp only [size, h] <;> omega
  · rw [mf]
    by_cases h' : i < 4 * wd η * k
    · rw [write_off _ _ _ h' (by rcases hw with h | h <;> rw [h] <;> omega)]; exact hi.out i h' j hj
    · rw [write_at _ _ _ (i := i - 4 * wd η * k) (by rw [Offset.add_add]; exact congrArg (o + BitVec.ofNat 64 ·) (by omega)) (by rw [Nat.mul_succ] at h; omega),
        a0 _ (by rw [Nat.mul_succ] at h; omega) j hj, fbit_shift (by omega) (32 * k) (fields η r.mem b)]
      refine congrArg _ ?_
      rcases hw with w | w <;> rw [w] at h' ⊢ <;> omega
  · rw [f3, he.gpr _ (by decide), hd.gpr _ (by decide), hc.gpr, ha.gpr]

/-! ## The function -/

/-- The register of constant `i`, and its value. -/
def creg (η i : Nat) : VReg := ((consts η).getD i (.v0, fun _ => 0)).1
def cval (η i : Nat) : BitVec 128 := (words η).getD (2 * i + 1) 0 ++ (words η).getD (2 * i) 0

theorem cvals : ∀ η ∈ [2, 4], (∀ i < 16, (vbyte (cval η 0) i).toNat = field η i ^^^ η) ∧ (∀ i < 128, i % 32 < 8 * wd η → (cval η 1).getLsbD i = η.testBit (i % 32 % wd η)) ∧
    (η = 2 → ∀ i < 12, (vbyte (cval η 2) i).toNat = i + i / 3) := by decide +kernel

theorem wp_const {η i : Nat} (hi : i < (consts η).length) (h2 : s.gpr .x2 = s.syms (name η)) (k : ∀ t, VUpd s t (creg η i) (cval η i) → t.syms = s.syms → WP isa (.block is) t Q) :
    WP isa (.block (.ldrqTbl (creg η i) .x2 (16 * i) (name η) (words η) :: is)) s Q := by
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := s.setV (creg η i) (cval η i)) ?_ (k _ (VG.Proof.MlKem.AArch64.vupd_setV ..) rfl)
  have hl : (consts η).length ≤ 3 ∧ (words η).length = 2 * (consts η).length := by
    unfold words consts
    split
    · exact ⟨Nat.le_refl 3, rfl⟩
    · exact ⟨Nat.le_succ 2, rfl⟩
  simp only [exec]
  rw [ite_eq_left ⟨h2, by omega, by omega, by omega⟩, cval, show 16 * i / 8 = 2 * i by omega]

/-- The half-bytes at `x0`, and the output at `x1`. -/
structure Pre (η : Nat) (σ : State) : Prop where
  rd : σ.rd = [⟨σ.gpr .x0, 768⟩]
  wr : σ.wr = [⟨σ.gpr .x1, size η⟩]
  dj : (Region.mk (σ.gpr .x0) 768).Disjoint ⟨σ.gpr .x1, size η⟩

/-- The polynomials of the half-bytes are packed. -/
def Packed (η : Nat) (m m' : Mem) (b o : Addr) : Prop := ∀ j < 3, ∀ x : IPoly, (∀ i : Fin 256, x[i] = coeffI η (m (b + BitVec.ofNat 64 (256 * j) + BitVec.ofNat 64 i)).toNat) →
  Spec.Sha3.bytesAt m' (o + BitVec.ofNat 64 (32 * wd η * j)) (32 * wd η) = bitPack x η η

variable {σ : State}

theorem start_ok {η : Nat} (hη : η = 2 ∨ η = 4) : WP isa (.block (([.adrSym .x2 (name η)] : List Instr) ++ load η ++ ([.movz .x .x3 24 0] : List Instr))) σ fun t =>
    Cst η t.v ∧ t.mem = σ.mem ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧ (∀ r ∈ [Reg.x0, .x1], t.gpr r = σ.gpr r) ∧ t.gpr .x3 = 24#64 := by
  simp only [List.cons_append, List.nil_append]
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := σ.write .x .x2 (σ.syms (name η))) rfl ?_
  have k1 : (σ.write .x .x2 (σ.syms (name η))).gpr .x2 = (σ.write .x .x2 (σ.syms (name η))).syms (name η) := VG.Proof.MlKem.AArch64.write_x_gpr ..
  have k2 : ∀ r ∈ [Reg.x0, .x1], (σ.write .x .x2 (σ.syms (name η))).gpr r = σ.gpr r := fun r hr =>
    RegUpd.gpr_write_of_ne (s := σ) .x _ (by rintro rfl; revert hr; decide)
  have k3 : (σ.write .x .x2 (σ.syms (name η))).mem = σ.mem := rfl
  have k4 : (σ.write .x .x2 (σ.syms (name η))).rd = σ.rd := rfl
  have k5 : (σ.write .x .x2 (σ.syms (name η))).wr = σ.wr := rfl
  generalize σ.write .x .x2 (σ.syms (name η)) = s at *
  have fin {g : State} {vs : List VReg} (hg : VChg vs s g) (v0 : g.v .v16 = cval η 0) (v1 : g.v .v17 = cval η 1) (v2 : η = 2 → g.v .v18 = cval η 2) :
      WP isa (.block [.movz .x .x3 24 0]) g fun t =>
        Cst η t.v ∧ t.mem = σ.mem ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧ (∀ r ∈ [Reg.x0, .x1], t.gpr r = σ.gpr r) ∧ t.gpr .x3 = 24#64 := by
    obtain ⟨c0, c1, c2⟩ := cvals η (by simpa using hη)
    refine VG.Proof.MlKem.AArch64.WP.cons (s' := g.write .x .x3 24#64) (by simp [exec]; rfl) (VG.Proof.MlKem.AArch64.wp_nil ⟨⟨by rw [← v0] at c0; exact c0, by rw [← v1] at c1; exact c1,
      fun h => by rw [← v2 h] at c2; exact c2 h⟩, hg.mem.trans k3, hg.rd.trans k4, hg.wr.trans k5, fun r hr => ?_, VG.Proof.MlKem.AArch64.write_x_gpr ..⟩)
    exact (RegUpd.gpr_write_of_ne (s := g) .x _ (fun h => by subst h; revert hr; decide)).trans ((congrFun hg.gpr r).trans (k2 r hr))
  rcases hη with rfl | rfl
  · rw [show load 2 = [.ldrqTbl (creg 2 0) .x2 (16 * 0) (name 2) (words 2), .ldrqTbl (creg 2 1) .x2 (16 * 1) (name 2) (words 2), .ldrqTbl (creg 2 2) .x2 (16 * 2) (name 2) (words 2)] from rfl]
    simp only [List.cons_append, List.nil_append]
    refine wp_const (by decide) k1 fun a ha ya => wp_const (by decide) (by rw [ha.gpr, ya]; exact k1) fun b hb yb => wp_const (by decide) (by rw [hb.gpr, ha.gpr, yb, ya]; exact k1) fun c hc yc =>
      fin ((ha.chg.trans hb.chg).trans hc.chg) ?_ ?_ fun _ => hc.v
    · rw [hc.get .v16 (by decide), hb.get .v16 (by decide)]; exact ha.v
    · rw [hc.get .v17 (by decide)]; exact hb.v
  · rw [show load 4 = [.ldrqTbl (creg 4 0) .x2 (16 * 0) (name 4) (words 4), .ldrqTbl (creg 4 1) .x2 (16 * 1) (name 4) (words 4)] from rfl]
    simp only [List.cons_append, List.nil_append]
    refine wp_const (by decide) k1 fun a ha ya => wp_const (by decide) (by rw [ha.gpr, ya]; exact k1) fun b hb yb =>
      fin (ha.chg.trans hb.chg) ?_ hb.v fun h => absurd h (by decide)
    rw [hb.get .v16 (by decide)]; exact ha.v

theorem field_eq {η : Nat} (hη : η = 2 ∨ η = 4) (x : Nat) : ((η : Int) - coeffI η x).toNat = field η x ∧ field η x < 2 ^ wd η := by
  rw [coeffI, field]
  rcases hη with rfl | rfl
  · rw [show 2 ^ wd 2 = 8 from rfl]
    simp only [bound, ↓ite_true]
    by_cases h : x < 15
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]; decide
  · rw [show 2 ^ wd 4 = 16 from rfl]
    simp only [bound, show ((4 : Nat) = 2) = False by decide, ↓ite_false]
    by_cases h : x < 9
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]; decide

theorem packed_ok {η : Nat} (hη : η = 2 ∨ η = 4) {m m' : Mem} {b o : Addr}
    (h : ∀ i < 4 * wd η * 24, ∀ j < 8, (m' (o + BitVec.ofNat 64 i)).getLsbD j = fbit (wd η) (fields η m b) (8 * i + j)) : Packed η m m' b o := by
  intro k hk x hx
  have hw := wd_cases hη
  have eb : bitlen (η + η) = wd η := by rcases hη with rfl | rfl <;> decide
  have hg {c : Nat} (hc : c < 256) : (x.toList.map fun wi => ((η : Int) - wi).toNat).getD c 0 = fields η m b (256 * k + c) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa [n] using hc), Option.map_some, Option.getD_some, Vector.getElem_toList,
      show x[c] = _ from hx ⟨c, hc⟩, (field_eq hη _).1, Offset.add_add]
  have hF : ∀ a ∈ x.toList.map fun wi => ((η : Int) - wi).toNat, a < 2 ^ wd η := fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
    have hc' : c < 256 := by simpa [n] using hc
    have := hg hc'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at this
    rw [this]; exact (field_eq hη _).2
  rw [Pack.bitPack_eq, eb]
  refine bytes_eq ?_ fun i hi => BitVec.eq_of_getLsbD_eq fun j hj => ?_
  · rw [Pack.pack_length _ _ (by simp [n])]
  · rw [pack_bit (by omega) (by simp [n]) hF hi hj, Offset.add_add, h _ (by rcases hw with w | w <;> rw [w] at hi ⊢ <;> omega) j hj]
    have e : (8 * i + j) / wd η < 256 := by rcases hw with w | w <;> rw [w] at hi ⊢ <;> omega
    rw [fbit, fbit, hg e]
    refine congr (congrArg _ (congrArg _ ?_)) ?_ <;> rcases hw with w | w <;> rw [w] <;> omega

theorem code_ok {η : Nat} (hη : η = 2 ∨ η = 4) (hp : Pre η σ) : WP isa (code η) σ fun t => Packed η σ.mem t.mem (σ.gpr .x0) (σ.gpr .x1) := by
  refine WP.seq (WP.mono (start_ok hη) fun s ⟨kc, hm, hr, hw, hx, h3⟩ => ?_)
  have hE : Env η (σ.gpr .x0) (σ.gpr .x1) s :=
    ⟨by rw [hr, hw, hp.rd]; exact ⟨_, by simp, Region.contains_self _ _⟩, by rw [hw, hp.wr]; exact ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩, hp.dj⟩
  have z (x : Addr) : x = x + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  refine WP.mono (Arith.wp_countdown (N := 24) (by decide) (by decide) (Inv η _ _ s) (fun k hk u hi _ => body_ok hη hE hk hi)
    ⟨kc, (hx _ (by simp)).trans (z _), (hx _ (by simp)).trans (z _), rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩ h3) fun t ht => packed_ok hη ?_
  rw [← hm]; exact ht.out

/-- Only the pointers are public. -/
def Pub (σ τ : State) : Prop := (∀ r ∈ [Reg.x0, .x1], σ.gpr r = τ.gpr r) ∧ σ.sp = τ.sp

theorem code_ct {η : Nat} (hη : η = 2 ∨ η = 4) : ConstantTime isa (Pre η) Pub (code η) := ct_of fun σ τ _ _ ⟨pr, psp⟩ => by
  rcases hη with rfl | rfl
  · exact rel_taint [.x0, .x1] psp pr ⟨_, by taint_decide⟩
  · exact rel_taint [.x0, .x1] psp pr ⟨_, by taint_decide⟩

/-- Its contract. -/
def K (η : Nat) : Contract isa where
  pre := Pre η
  post := fun σ t => Packed η σ.mem t.mem (σ.gpr .x0) (σ.gpr .x1)
  pub := Pub

theorem callee {η : Nat} (hη : η = 2 ∨ η = 4) (S : Nat) : CalleeOk S (code η) (K η) :=
  CalleeOk.of_ct (fun _ h => by
      obtain ⟨t, s', he, hr⟩ := code_ok hη h
      refine ⟨t, s', he, ?_, hr⟩
      rcases hη with rfl | rfl <;> exact VG.Proof.MlKem.AArch64.abi_of (by lit_decide) (by lit_decide) he (by lit_decide)) (code_ct hη)
    (by rcases hη with rfl | rfl <;> lit_decide)
    (fun _ _ h => ⟨h.rd, h.wr, h.dj⟩)
    (by rw [show (code η).aarch64Depth = 0 by rcases hη with rfl | rfl <;> lit_decide]; omega)

/-! ## Calls -/

section
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Proof.MlDsa.AArch64.KeyGen (LayOk SameB)

/-- The half-bytes at `b`, and the output at `o`. -/
def callChk (rbs wbs : List (Reg × Nat)) (η : Nat) (b o : Ptr) : Bool :=
  sepB rbs wbs b 768 o (size η) && inB (rbs ++ wbs) b 768 && inB (rbs ++ wbs) o (size η) && inB wbs o (size η)

abbrev callArgs (b o : Ptr) : List (Reg × Arg) := [(.x0, .ptr b), (.x1, .ptr o)]

variable {N η : Nat} {rbs wbs : List (Reg × Nat)} {s s1 : State} {b o : Ptr}

theorem callArgs_ok {B : List Reg} {bs : List (Reg × Nat)} (L : LayIn B bs) (hb : inB bs b 768 = true) (ho : inB bs o (size η) = true) :
    ∀ x ∈ callArgs b o, x.2.Ok ∧ x.1 ∈ argRegs := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨ptr_ok (ptr_kept L hb), by decide⟩, ptr_ok (ptr_kept L ho), by decide⟩

theorem call_pre (L : Lay N rbs wbs s) (hc : callChk rbs wbs η b o = true) (h : Args (callArgs b o) s s1) :
    Pre η (s1.callEntry.withRegions [⟨pa s b, 768⟩] [⟨pa s o, size η⟩]) := by
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc
  have e0 : (s1.callEntry.withRegions [⟨pa s b, 768⟩] [⟨pa s o, size η⟩]).gpr .x0 = pa s b := Args.r0 h
  have e1 : (s1.callEntry.withRegions [⟨pa s b, 768⟩] [⟨pa s o, size η⟩]).gpr .x1 = pa s o := Args.r1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]; rfl
  · rw [e1]; rfl
  · rw [e0, e1]; exact L.disj hc.1

theorem call_cov (L : Lay N rbs wbs s) (hc : callChk rbs wbs η b o = true) :
    Covers ([⟨pa s b, 768⟩] ++ [⟨pa s o, size η⟩]) (s.rd ++ s.wr) ∧ Covers [⟨pa s o, size η⟩] s.wr := by
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc
  obtain ⟨_, i, _, w⟩ := hc
  exact ⟨Covers.append_left (L.cR i) (Covers.right (L.cW w)), L.cW w⟩

theorem call_ok (L : Lay N rbs wbs s) (hη : η = 2 ∨ η = 4) (hc : callChk rbs wbs η b o = true) (nm : String) :
    WP isa (callAt nm (code η) (callArgs b o)) s fun u => PPostB N s u [(o, size η)] ∧ u.gpr .x24 = s.gpr .x24 ∧
      Packed η s.mem u.mem (pa s b) (pa s o) := by
  have cv := call_cov L hc
  have hc' := hc
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc'
  refine WP.mono (callAt_ok L.s64 (callee hη N) (callArgs_ok L.ok hc'.2.1 hc'.2.2.1) (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => call_pre L hc h1) cv.1 cv.2) fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, hP.cs .x24 (by decide) (by decide), ?_⟩
  have e0 : (s1.callEntry.withRegions [⟨pa s b, 768⟩] [⟨pa s o, size η⟩]).gpr .x0 = pa s b := Args.r0 h1
  have e1 : (s1.callEntry.withRegions [⟨pa s b, 768⟩] [⟨pa s o, size η⟩]).gpr .x1 = pa s o := Args.r1 h1
  have em : (s1.callEntry.withRegions [⟨pa s b, 768⟩] [⟨pa s o, size η⟩]).mem = s.mem := show s1.mem = s.mem from Args.mem h1
  change Packed η _ _ _ _ at hq
  rw [e0, e1, em] at hq
  exact hq

theorem call_tr (hB : LayOk (rbs ++ wbs)) (hη : η = 2 ∨ η = 4) (hc : callChk rbs wbs η b o = true) (nm : String) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Lay N rbs wbs x ∧ Lay N rbs wbs y ∧ SameB x y) : RelCT isa Q (callAt nm (code η) (callArgs b o)) fun _ _ => True := by
  have hc' := hc
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc'
  obtain ⟨_, i1, i2, _⟩ := hc'
  refine callAt_tr (callee hη N) (callArgs_ok hB i1 i2) (by simp only [List.map_cons, List.map_nil]; decide) fun x y x1 y1 q h1 h2 => ?_
  obtain ⟨Lx, Ly, e⟩ := hQ x y q
  have kb := e.pa (ptr_bs hB i1)
  have ko := e.pa (ptr_bs hB i2)
  refine ⟨[⟨pa x b, 768⟩], [⟨pa x o, size η⟩], call_pre Lx hc h1, by rw [kb, ko]; exact call_pre Ly hc h2, ⟨fun r hr => ?_, (Args.sp h1).trans (e.2.trans (Args.sp h2).symm)⟩,
    (call_cov Lx hc).1, (call_cov Lx hc).2, by rw [kb, ko]; exact (call_cov Ly hc).1, by rw [ko]; exact (call_cov Ly hc).2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (Args.r0 h1).trans (kb.trans (Args.r0 h2).symm)
  · exact (Args.r1 h1).trans (ko.trans (Args.r1 h2).symm)

end

end VG.Proof.MlDsa.AArch64.Optimized.EtaPack

end

/-! # ML-DSA key generation on AArch64: the secrets, three polynomials at a time, are correct and constant time -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG.Proof.MlDsa.KeyGen (Small seedS seedS_eq bmax)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.Sha3 (bytesAt)

/-! ## The seeds -/

/-- What follows the polynomial's number in seed `j`. -/
def tailLen (j : Nat) : Nat := if j<2 then 1 else 615
def tail (j : Nat) : List Byte :=
  if j<2 then [0] else 0 :: (Spec.Sha3.padding 136 Spec.Sha3.shakeSuffix 66++List.replicate 544 0)

/-- The seeds but for the polynomials' numbers. -/
structure Seeded (p : Params) (σ s : State) : Prop where
  rho : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j))) 64=rho'Of p σ
  tail : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j+65))) (tailLen j)=tail j

/-- After the numbers are set, from `r`. -/
structure Fed (p : Params) (σ : State) (r : Nat) (s : State) : Prop where
  ks : KSamp p σ (p.k*p.ℓ) r s
  sd : Seeded p σ s
  nr : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j+64))) 1=[BitVec.ofNat 8 (r+j)]

def tailChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 3).all fun j => keepB kgR (kgW p) ws (sc (secretSlot j+65)) (tailLen j)
def rhoChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 3).all fun j => keepB kgR (kgW p) ws (sc (secretSlot j)) 64

theorem all3 {f : Nat → Bool} (h : (List.range 3).all f=true) {j : Nat} (hj : j<3) : f j=true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

section
variable {p : Params} {S : Nat} {s s' : State} {ws : List (Ptr × Nat)} (L : Lay S kgR (kgW p) s) (hP : PPostB S s s' ws) {σ : State}
include L hP

theorem tail_keep (hc : tailChk p ws=true) (h : ∀j<3,bytesAt s.mem (pa s (sc (secretSlot j+65))) (tailLen j)=tail j) :
    ∀j<3,bytesAt s'.mem (pa s' (sc (secretSlot j+65))) (tailLen j)=tail j :=
  fun j hj => (L.keepBytes hP (all3 hc hj)).trans (h j hj)

theorem Seeded.keep (h : Seeded p σ s) (hc : tailChk p ws=true) (hr : rhoChk p ws=true) : Seeded p σ s' :=
  ⟨fun j hj => (L.keepBytes hP (all3 hr hj)).trans (h.rho j hj),tail_keep L hP hc h.tail⟩
end

theorem Fed.seed {p : Params} {σ s : State} {r : Nat} (h : Fed p σ r s) {j : Nat} (hj : j<3) :
    bytesAt s.mem (pa s (sc (secretSlot j))) (65+tailLen j)=rho'Of p σ++[BitVec.ofNat 8 (r+j)]++tail j := by
  rw [VG.Proof.MlKem.bytesAt_add _ _ 65,VG.Proof.MlKem.bytesAt_add _ _ 64 1,sc_add,sc_add,h.sd.rho j hj,h.nr j hj,h.sd.tail j hj]

theorem Fed.pair {p : Params} {σ s : State} {r : Nat} (h : Fed p σ r s) {j : Nat} (hj : j<2) (hr : r+j<256) :
    bytesAt s.mem (pa s (sc (1408+66*j))) 66=seedS (rho'Of p σ) (r+j) := by
  have e := h.seed (j := j) (by omega_using [hj])
  simp only [secretSlot,tailLen,tail,ite_eq_left hj] at e
  rw [e,seedS_eq _ hr,List.append_assoc]; rfl

theorem Fed.msg {p : Params} {σ s : State} {r : Nat} (h : Fed p σ r s) (hr : r+2<256) :
    bytesAt s.mem (pa s (sc 2048)) 680=MaskThree.seedMessage (seedS (rho'Of p σ) (r+2)) := by
  have e := h.seed (j := 2) (by decide)
  have hl : (rho'Of p σ).length=64 := by rw [← h.sd.rho 0 (by decide)]; exact VG.Proof.Sha3.bytesAt_length _ _ _
  simp only [secretSlot,tailLen,tail] at e
  refine e.trans ?_
  rw [MaskThree.seedMessage,Spec.Sha3.pad,seedS_eq _ hr,List.length_append,hl]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

/-- One half of `ρ′`. The destination register was set before the two copies. -/
theorem secretCopyPart_ok {S : Nat} {p : Params} (hF : PFacts p) {s : State}
    (L : Lay S kgR (kgW p) s) {j b : Nat} (hj : j<3) (hb : b=0∨b=32)
    (hd : s.gpr .x10=pa s (sc (secretSlot j))) :
    WP isa (.block (VG.Impl.MlKem.AArch64.copy32 .x26 (oSB+b) .x10 b)) s fun t=>
      PPostB S s t [(sc (secretSlot j+b),32)] ∧ Keep [.x9] s t ∧
      bytesAt t.mem (pa s (sc (secretSlot j+b))) 32=bytesAt s.mem (pa s (sc (oSB+b))) 32 := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have hb8 : b%8=0 := by rcases hb with rfl|rfl <;> decide
  have hb32 : b≤32 := by omega_using [hb]
  have he : pa s (sc (secretSlot j))+BitVec.ofNat 64 b=pa s (sc (secretSlot j+b)) := sc_add _ _ _
  have hsep : sepB kgR (kgW p) (sc (oSB+b)) 32 (sc (secretSlot j+b)) 32=true := by layd
  have hread : inB (kgR++kgW p) (sc (oSB+b)) 32=true := by layd
  have hwrite : inB (kgW p) (sc (secretSlot j+b)) 32=true := by layd
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := s.gpr .x26)
    (D := pa s (sc (secretSlot j))) (sb := .x26) (db := .x10) (so := oSB+b) (dO := b)
    (by decide) (by decide) (by dsimp only [oSB]; omega_using [hb]) ⟨hb8,by omega_using [hb]⟩
    (by rw [he]; change (⟨pa s (sc (oSB+b)),32⟩ : Region).Disjoint ⟨pa s (sc (secretSlot j+b)),32⟩; exact L.disj hsep) rfl hd
    (by change Covers [⟨pa s (sc (oSB+b)),32⟩] (s.rd++s.wr); exact L.cR hread) (by rw [he]; exact L.cW hwrite)) fun t ⟨ht,hf,hv⟩=>?_
  rw [he] at hf hv
  exact ⟨postB_of_keep ht (by decide) hf,ht,hv⟩

theorem secretCopy_ok {S : Nat} {p : Params} (hF : PFacts p) {s : State} (L : Lay S kgR (kgW p) s) {j : Nat} (hj : j<3) :
    WP isa (.block (secretCopy j)) s fun t=>
      PPostB S s t [(sc (secretSlot j),32),(sc (secretSlot j+32),32)] ∧ Keep [.x9,.x10] s t ∧
      bytesAt t.mem (pa t (sc (secretSlot j))) 64=bytesAt s.mem (pa s (sc oSB)) 64 := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  unfold secretCopy
  rw [List.append_assoc]
  refine lea_ok (by decide) _ fun s1 h1 e1=>?_
  have hP1 : PPostB S s s1 [] := postB_of_keep h1.keep (by decide)
    (by rw [h1.mem]; exact Frame.refl _ _)
  have L1:=L.post hP1
  rw [WP.block_append_iff]
  refine WP.mono (secretCopyPart_ok hF L1 hj (b := 0) (Or.inl rfl)
    (by rw [sc_pa hP1]; exact e1)) fun s2 ⟨hP2,hk2,hb2⟩=>?_
  have L2:=L1.post hP2
  refine WP.mono (secretCopyPart_ok hF L2 hj (b := 32) (Or.inr rfl)
    (by rw [hk2.get .x10,sc_pa hP2,sc_pa hP1]; exact e1)) fun t ⟨hP3,hk3,hb3⟩=>?_
  have hP23:=PPostB.trans hP2 hP3 (by simp) (ws := [(sc (secretSlot j),32),(sc (secretSlot j+32),32)])
    (by simp) (by simp)
  refine ⟨PPostB.trans hP1 hP23 (by simp) (by simp) (fun _ h=>h),
    ((h1.keep.trans hk2).trans hk3).mono (by simp),?_⟩
  rw [VG.Proof.MlKem.bytesAt_add t.mem _ 32 32,VG.Proof.MlKem.bytesAt_add s.mem _ 32 32,sc_add,sc_add]
  have hkeep : keepB kgR (kgW p) [(sc (secretSlot j+32),32)] (sc (secretSlot j)) 32=true := by layd
  have hsrc : keepB kgR (kgW p) [(sc (secretSlot j),32)] (sc (oSB+32)) 32=true := by layd
  have hlo:=L2.keepBytes hP3 hkeep
  have hhi:=L1.keepBytes hP2 hsrc
  simp only [sc_pa hP3,sc_pa hP2,sc_pa hP1,Nat.add_zero] at hlo hhi hb2 hb3 ⊢
  rw [hlo,hb2,hb3,hhi,h1.mem]

theorem secretInit_ok {p : Params} (hF : PFacts p) {S : Nat} {σ : State} (hp : kgPre p S σ) {r : Nat} (hr : r≤p.ℓ+p.k)
    {s : State} (h : KSamp p σ (p.k*p.ℓ) r s) :
    WP isa (.block secretInit) s fun t => KSamp p σ (p.k*p.ℓ) r t ∧ Seeded p σ t := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have L:=h.k1.kc.lay hF hp
  have cw : inB (kgW p) (sc 2048) 680=true := by layd
  unfold secretInit
  rw [WP.block_append_iff]
  refine WP.mono (MaskThree.zeroMessage_ok L (by decide) cw) fun s1 ⟨P1,z1,k1⟩ => ?_
  have h1:=h.keep hF hp P1 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k1.gpr _ (by decide))
  have L1:=L.post P1
  rw [WP.block_append_iff]
  refine WP.mono (MaskThree.padSeed_ok L1 (by decide) cw) fun s2 ⟨P2,m2,k2⟩ => ?_
  have h2:=h1.keep hF hp P2 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k2.gpr _ (by decide))
  have L2:=L1.post P2
  have t2 : bytesAt s2.mem (pa s2 (sc 2113)) 615=tail 2 := by
    rw [m2,sc_add,sc_add,sc_pa P2,← sc_add _ 2113 1,← sc_add _ 2113 70,VG.Proof.MlKem.bytesAt_writeW8 _ _ (by decide) (by decide),
      VG.Proof.MlKem.bytesAt_writeW8 _ _ (by decide) (by decide),sc_pa P1,← sc_add _ 2048 65,z1.bytes (by decide)]
    decide +kernel
  rw [WP.block_append_iff]
  refine WP.mono (setB_ok L2 (p := sc 1473) (v := 0) (by decide) (by layd) (by decide)) fun s3 ⟨P3,k3,m3⟩ => ?_
  have h3:=h2.keep hF hp P3 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k3.gpr _ (by decide))
  have L3:=L2.post P3
  rw [WP.block_append_iff]
  refine WP.mono (setB_ok L3 (p := sc 1539) (v := 0) (by decide) (by layd) (by decide)) fun s4 ⟨P4,k4,m4⟩ => ?_
  have h4:=h3.keep hF hp P4 (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (k4.gpr _ (by decide))
  have b1 (m : Mem) (a : Addr) (v : Byte) : bytesAt (m.writeW a v) a 1=[v] := by
    have e := VG.Proof.MlKem.bytesAt_writeW8 m a (i := 0) (len := 1) (by decide) (by decide) v
    rw [BitVec.add_zero] at e
    exact e
  have t4 : ∀j<3,bytesAt s4.mem (pa s4 (sc (secretSlot j+65))) (tailLen j)=tail j := fun j hj => by
    rcases (by omega_using [hj] : j=0∨j=1∨j=2) with rfl|rfl|rfl
    · refine (L3.keepBytes P4 (by layd)).trans ?_
      show bytesAt s3.mem (pa s3 (sc 1473)) 1=[0]
      rw [sc_pa P3,m3,b1]; rfl
    · show bytesAt s4.mem (pa s4 (sc 1539)) 1=[0]
      rw [sc_pa P4,m4,b1]; rfl
    · exact (L3.keepBytes P4 (by layd)).trans ((L2.keepBytes P3 (by layd)).trans t2)
  refine WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => KSamp p σ (p.k*p.ℓ) r t ∧
      (∀j<3,bytesAt t.mem (pa t (sc (secretSlot j+65))) (tailLen j)=tail j) ∧
      ∀i<j,bytesAt t.mem (pa t (sc (secretSlot i))) 64=rho'Of p σ) (fun j a hj ⟨ha,ta,ra⟩ => ?_) 3 (Nat.le_refl _) s4
      ⟨h4,t4,fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨ht,tt,rt⟩ => ⟨ht,rt,tt⟩
  have La:=ha.k1.kc.lay hF hp
  refine WP.mono (secretCopy_ok hF La hj) fun b ⟨Pb,kb,eb⟩ => ⟨ha.keep hF hp Pb (by unfold k1Chk kcChk; layd)
    (fun k hk=>by layd) (fun k hk=>by layd) (kb.gpr _ (by decide)),tail_keep La Pb (by unfold tailChk; layd) ta,fun i hi => ?_⟩
  by_cases e : i=j
  · rw [e,eb]; exact ha.k1.sb
  · exact (La.keepBytes Pb (by layd)).trans (ra i (by omega_using [hi, e]))

theorem secretNumbers_ok {p : Params} (hF : PFacts p) {S : Nat} {σ : State} (hp : kgPre p S σ) {r : Nat} (hr : r+3≤p.ℓ+p.k)
    {s : State} (h : KSamp p σ (p.k*p.ℓ) r s) (hs : Seeded p σ s) :
    WP isa (.block (secretNumbers r)) s (Fed p σ r) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  refine WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => KSamp p σ (p.k*p.ℓ) r t ∧ Seeded p σ t ∧
      ∀i<j,bytesAt t.mem (pa t (sc (secretSlot i+64))) 1=[BitVec.ofNat 8 (r+i)]) (fun j a hj ⟨ha,sa,na⟩ => ?_) 3 (Nat.le_refl _) s
      ⟨h,hs,fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨ht,st,nt⟩ => ⟨ht,st,nt⟩
  have La:=ha.k1.kc.lay hF hp
  refine WP.mono (setB_ok La (p := sc (secretSlot j+64)) (v := r+j) (by layd) (by layd) (show Reg.x26∈keptRegs by decide)) fun b ⟨Pb,kb,mb⟩ =>
    ⟨ha.keep hF hp Pb (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) (kb.gpr _ (by decide)),
      sa.keep La Pb (by unfold tailChk; layd) (by unfold rhoChk; layd),fun i hi => ?_⟩
  by_cases e : i=j
  · have b1 := VG.Proof.MlKem.bytesAt_writeW8 a.mem (pa a (sc (secretSlot j+64))) (i := 0) (len := 1) (by decide) (by decide) (BitVec.ofNat 8 (r+j))
    rw [BitVec.add_zero] at b1
    rw [e,sc_pa Pb,mb,b1]; rfl
  · exact (La.keepBytes Pb (by layd)).trans (na i (by omega_using [hi, e]))

/-! ## The streams -/

/-- The bytes of `b` blocks of each stream. -/
structure Streams (p : Params) (σ : State) (r b : Nat) (s : State) : Prop where
  fed : Fed p σ r s
  raw : ∀j<3,bytesAt s.mem (pa s (sc (oR4 p+680*j))) (136*b)=H (seedS (rho'Of p σ) (r+j)) (136*b)

theorem streams_piece {p : Params} (hF : PFacts p) {S r b : Nat} (hstk : 64 ≤ S) (hr : r+3≤p.ℓ+p.k) (hb : b=2∨b=4) (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) :
    Piece p S (Fed p · r) (Streams p · r b) (callAt (Impl.MlDsa.AArch64.Optimized.MaskThree.name sha3) (Impl.MlDsa.AArch64.Optimized.MaskThree.code sha3 fr)
      (MaskThree.callArgs 1408 2048 (oR4 p) 2736 b)) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have b1 : 1≤b := by omega_using [hb]
  have b5 : b≤5 := by omega_using [hb]
  have hc : MaskThree.callChk kgR (kgW p) 1408 2048 (oR4 p) 2736=true := by layd
  refine ⟨fun σ s hp h => ?_,rel_of (MaskThree.call_tr (Q := fun x y => Lay S kgR (kgW p) x ∧ Lay S kgR (kgW p) y ∧ x.gpr .x26=y.gpr .x26 ∧ x.sp=y.sp) hc sha3 fr (by omega) b1 b5 fun _ _ h => h)
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ?_⟩
  · have L:=h.ks.k1.kc.lay hF hp
    refine WP.mono (MaskThree.call_ok L hc sha3 fr (by omega) b1 b5) fun u ⟨P,h2,h3,_,h24⟩ =>
      ⟨⟨h.ks.keep hF hp P (by unfold k1Chk kcChk; layd) (fun k hk=>by layd) (fun k hk=>by layd) h24,
        h.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd),fun j hj => (L.keepBytes P (by layd)).trans (h.nr j hj)⟩,
        fun j hj => ?_⟩
    have e66 : ∀j<3,(seedS (rho'Of p σ) (r+j)).length=66 := fun j hj => by
      rw [seedS_eq _ (by omega_using [hr,hl,hk,hj]),List.length_append,← h.sd.rho 0 (by decide),VG.Proof.Sha3.bytesAt_length]; rfl
    rcases (by omega_using [hj] : j<2∨j=2) with hj|rfl
    · have g := h2 j hj
      rw [h.pair hj (by omega_using [hr,hl,hk,hj])] at g
      exact ResidentMask.stream_bytes (by rcases hb with rfl|rfl <;> rfl) (e66 j (by omega_using [hj])) g
    · rw [h.msg (by omega_using [hr,hl,hk])] at h3
      exact MaskThree.third_bytes (by rcases hb with rfl|rfl <;> rfl) (by omega_using [hb]) (e66 2 (by decide)) h3
  · have T:=kc_two hF p₁ p₂ pub h₁.ks.k1.kc h₂.ks.k1.kc
    exact ⟨T.lx,T.ly,T.x26.2 _ (by simp),T.same.2⟩

/-! ## The polynomials -/

/-- The half-bytes that `x` is of, polynomial `i` of a group. -/
def Halves (p : Params) (s : State) (i : Nat) (x : IPoly) : Prop :=
  ∀k : Fin 256,x[k]=EtaParse.coeffI p.η (s.mem (pa s (sc (2736+256*i))+BitVec.ofNat 64 k)).toNat

/-- Polynomial `r + i` is small, and is that of the standard if `b` blocks are enough for it; if not,
`RejBoundedPoly` fails within them. -/
structure Fresh (p : Params) (σ : State) (r b : Nat) (s : State) (i : Nat) (x : IPoly) : Prop where
  buf : Halves p s i x
  is : PolyIs s.mem (pa s (sP p (r+i))) (toRq x)
  small : Small p.η x
  some : EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b))=true →
    rejBoundedPoly p.η (136*b) (seedS (rho'Of p σ) (r+i))=some x
  none : EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b))=false →
    ∀B≤136*b,rejBoundedPoly p.η B (seedS (rho'Of p σ) (r+i))=none

/-- The polynomials from `r` on; `x0` is 1 if `b` blocks were enough for all three, and 0 if not. -/
structure Parsed (p : Params) (σ : State) (r b : Nat) (s : State) : Prop where
  fed : Fed p σ r s
  ex : ∃fresh : Nat → IPoly,∀i<3,Fresh p σ r b s i (fresh i)
  x0 : s.gpr .x0=if (List.range 3).all fun i => EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b)) then 1#64 else 0#64

theorem all3_congr {f g : Nat → Bool} (h : ∀i<3,f i=g i) : (List.range 3).all f=(List.range 3).all g := by
  show (f 0 && (f 1 && (f 2 && true)))=(g 0 && (g 1 && (g 2 && true)))
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide)]

theorem choose3 {α : Type} [Inhabited α] {P : Nat → α → Prop} (h : ∀i<3,∃x,P i x) : ∃f : Nat → α,∀i<3,P i (f i) := by
  classical
  refine ⟨fun i => if hi : i<3 then (h i hi).choose else default,fun i hi => ?_⟩
  show P i (dite _ _ _)
  rw [dite_eq_left hi]
  exact (h i hi).choose_spec

theorem eta24 {p : Params} (hF : PFacts p) : p.η=2∨p.η=4 := by
  rcases hF.eta with h|h; exact Or.inl h.1; exact Or.inr h.1

theorem secretPoly_add (p : Params) (r i : Nat) : oP (p.k*p.ℓ+r)+1024*i=oP (p.k*p.ℓ+(r+i)) := by
  unfold oP; omega_using []

theorem parsed_piece {p : Params} (hF : PFacts p) {S r b : Nat} (hr : r+3≤p.ℓ+p.k) (hb : b=2∨b=4) :
    Piece p S (Streams p · r b) (Parsed p · r b) (callAt secretParse Impl.MlDsa.AArch64.Optimized.EtaParse.code
      (EtaParse.callArgs (oR4 p) (oP (p.k*p.ℓ+r)) 2736 (b*136/16) p.η)) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have hc : EtaParse.callChk kgR (kgW p) (oR4 p) (oP (p.k*p.ℓ+r)) 2736=true := by layd
  have b1 : 1≤b*136/16 := by omega_using [hb]
  have b5 : b*136/16≤42 := by omega_using [hb]
  have e16 : 16*(b*136/16)=136*b := by rcases hb with rfl|rfl <;> rfl
  refine ⟨fun σ s hp h => ?_,rel_of (EtaParse.call_tr (Q := fun x y => Lay S kgR (kgW p) x ∧ Lay S kgR (kgW p) y ∧ x.gpr .x26=y.gpr .x26 ∧ x.sp=y.sp ∧
      ∀i<3,EtaParse.Same p.η x.mem y.mem (pa x (sc (oR4 p+680*i))) (16*(b*136/16))) hc secretParse b1 b5 (eta24 hF) fun _ _ h => h)
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ?_⟩
  · have L:=h.fed.ks.k1.kc.lay hF hp
    refine WP.mono (EtaParse.call_ok L hc secretParse b1 b5 (eta24 hF)) fun u ⟨P,ho,h0,h24⟩ =>
      ⟨⟨h.fed.ks.keep hF hp P (by unfold k1Chk kcChk; layd) (fun k hk=>by lay) (fun k hk=>Bool.and_eq_true_iff.mpr ⟨by lay,by layd⟩) h24,
        h.fed.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd),fun j hj => (L.keepBytes P (by layd)).trans (h.fed.nr j hj)⟩,
        ?_,?_⟩
    · refine choose3 (α := IPoly) fun i hi => ?_
      have g := ho i hi
      rw [EtaParse.inBytes,e16,h.raw i hi,secretPoly_add] at g
      obtain ⟨x,h1,h2,h0,h3,h4⟩ := g.poly (eta24 hF)
      exact ⟨x,h0,h1,h2,h3,h4⟩
    · rw [h0]
      have e : ∀i<3,EtaParse.enough p.η (EtaParse.inBytes s (oR4 p) (b*136/16) i)=
          EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b)) := fun i hi => by
        rw [EtaParse.inBytes,e16,h.raw i hi]
      rw [all3_congr e]
  · have T:=kc_two hF p₁ p₂ pub h₁.fed.ks.k1.kc h₂.fed.ks.k1.kc
    have e28 := T.x26.2 _ (List.mem_singleton_self _)
    refine ⟨T.lx,T.ly,e28,T.same.2,fun i hi => ?_⟩
    rw [e16]
    refine EtaParse.same_of_leak (eta24 hF) (rej_pub pub (r := r+i) (by omega_using [hr,hi])) (by omega_using [hb]) (h₁.raw i hi) ?_
    exact (congrArg (fun x => bytesAt _ (x+_) _) e28).trans (h₂.raw i hi)

/-! ## A group -/

/-- The result says whether the polynomials from `r` on are those of the standard. -/
structure Grouped (p : Params) (σ : State) (r : Nat) (s : State) : Prop where
  fed : Fed p σ r s
  ex : ∃fresh : Nat → IPoly,(∀i<3,PolyIs s.mem (pa s (sP p (r+i))) (toRq (fresh i)) ∧ Small p.η (fresh i) ∧ Halves p s i (fresh i)) ∧
    ((s.gpr .x0=1 ∧ ∃B : Bounds,∀i<3,rejBoundedPoly p.η B.rejBounded (seedS (rho'Of p σ) (r+i))=some (fresh i)) ∨
     (s.gpr .x0=0 ∧ ∃i<3,rejBoundedPoly p.η minBounds.rejBounded (seedS (rho'Of p σ) (r+i))=none))

theorem Parsed.ok {p : Params} {σ s : State} {r b : Nat} (h : Parsed p σ r b s) (hb : b=4 ∨ s.gpr .x0≠0) : Grouped p σ r s := by
  obtain ⟨fresh,hs⟩ := h.ex
  refine ⟨h.fed,fresh,fun i hi => ⟨(hs i hi).is,(hs i hi).small,(hs i hi).buf⟩,?_⟩
  have e0 := h.x0
  by_cases ha : ((List.range 3).all fun i => EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*b)))=true
  · rw [ite_eq_left ha] at e0
    exact .inl ⟨e0,⟨0,136*b,0,0⟩,fun i hi => (hs i hi).some (all3 ha hi)⟩
  · rw [ite_eq_right ha] at e0
    have hb : b=4 := hb.resolve_right fun h => h e0
    obtain ⟨i,hi,he⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr ha)
    have hi := List.mem_range.mp hi
    exact .inr ⟨e0,i,hi,(hs i hi).none (Bool.eq_false_iff.mpr he) _ (by rw [hb]; decide)⟩

theorem try_piece {p : Params} (hF : PFacts p) {S r b : Nat} (hstk : 64 ≤ S) (hr : r+3≤p.ℓ+p.k) (hb : b=2∨b=4) (c : Impl.Sha3.AArch64.Callee) :
    Piece p S (Fed p · r) (Parsed p · r b) (secretTry c p r b) :=
  (streams_piece hF hstk hr hb c.pairedSha3 c.frames).seq (parsed_piece hF hr hb)

theorem retry_piece {p : Params} (hF : PFacts p) {S r : Nat} (hstk : 64 ≤ S) (hr : r+3≤p.ℓ+p.k) (c : Impl.Sha3.AArch64.Callee) :
    Piece p S (Parsed p · r 2) (Grouped p · r) (.ite (.zero .x .x0) (secretTry c p r 4) (.block [])) := by
  have T := try_piece (S := S) hF hstk hr (.inr rfl) c
  have ev (s : State) : isa.eval (.zero .x .x0) s=some (s.gpr .x0==0) := rfl
  refine ⟨fun σ s hp h => WP.ite (s.gpr .x0==0) (ev s) (fun _ => WP.mono (T.ok σ s hp h.fed) fun _ h => h.ok (.inl rfl))
    fun h0 => WP.block_nil (h.ok (.inr (by simpa using h0))),RelCT.ite ?_ ?_ ?_⟩
  · rintro s t ⟨σ,τ,_,_,pub,hs,ht⟩
    have e : ∀i<3,EtaParse.enough p.η (H (seedS (rho'Of p σ) (r+i)) (136*2))=
        EtaParse.enough p.η (H (seedS (rho'Of p τ) (r+i)) (136*2)) := fun i hi =>
      EtaParse.enough_of_leak (eta24 hF) (rej_pub pub (by omega_using [hr,hi])) (by decide)
    rw [ev,ev,hs.x0,ht.x0,all3_congr e]
  · exact RelCT.mono T.tr (fun _ _ ⟨⟨σ,τ,p₁,p₂,pub,hs,ht⟩,_⟩ => ⟨σ,τ,p₁,p₂,pub,hs.fed,ht.fed⟩) fun _ _ _ => trivial
  · exact block_nomem_tr fun _ hi _ => absurd hi List.not_mem_nil

/-! ## All of them -/

/-- Fewer polynomials. -/
theorem _root_.VG.Proof.MlDsa.AArch64.KeyGen.KSamp.down {p : Params} {σ s : State} {e r r' : Nat} (h : KSamp p σ e r s) (hr : r'≤r) : KSamp p σ e r' s := by
  obtain ⟨A,P,hA,hP,hg⟩ := h.ex
  refine ⟨h.k1,A,P,hA,fun i hi => hP i (Nat.lt_of_lt_of_le hi hr),?_⟩
  rcases hg with ⟨hv,B,ha,hs⟩|hg
  · exact .inl ⟨hv,B,ha,fun i hi => hs i (Nat.lt_of_lt_of_le hi hr)⟩
  · exact .inr hg

def secretUpdate (r : Nat) (old fresh : Nat → IPoly) (i : Nat) : IPoly := if r≤i then fresh (i-r) else old i

/-- What holds between the groups. -/
abbrev GI (p : Params) (r : Nat) (σ s : State) : Prop := KSamp p σ (p.k*p.ℓ) r s ∧ Seeded p σ s

/-- The group's polynomials are there, but not in `sk` yet. -/
structure Joined (p : Params) (σ : State) (r : Nat) (s : State) : Prop where
  k1 : K1 p σ s
  sd : Seeded p σ s
  ex : ∃ (A : Nat → Poly) (T : Nat → IPoly),(∀e'<p.k*p.ℓ,PolyIs s.mem (pa s (aP e')) (A e')) ∧
    (∀r'<r+3,PolyIs s.mem (pa s (sP p r')) (toRq (T r')) ∧ Small p.η (T r')) ∧
    (∀r'<r,bytesAt s.mem (pa s (.x27,128+lenS p*r')) (lenS p)=bitPack (T r') p.η p.η) ∧
    (∀i<3,Halves p s i (T (r+i))) ∧ Good p σ (p.k*p.ℓ) (r+3) A T (s.gpr .x24)

theorem Grouped.and_ok {p : Params} (hF : PFacts p) {S : Nat} {σ : State} (hp : kgPre p S σ) {r : Nat} (hr : r+3≤p.ℓ+p.k)
    {s : State} (h : Grouped p σ r s) : WP isa (.block and24) s (Joined p σ r) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have L:=h.fed.ks.k1.kc.lay hF hp
  refine WP.mono (and24_ok s) fun t ⟨ht,hv⟩ => ?_
  have P : PPostB S s t [] := postB_of_keep ht.keep (by decide) (by rw [ht.mem]; exact Frame.refl _ _)
  obtain ⟨A,old,hA,hS,hG⟩ := h.fed.ks.ex
  obtain ⟨fresh,hs,ho⟩ := h.ex
  refine ⟨h.fed.ks.k1.step hF hp P (by unfold k1Chk kcChk; layd),h.fed.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd),
    A,secretUpdate r old fresh,fun i hi=>L.keepPoly P (by layd) (hA i hi),fun i hi=>?_,fun i hi=>?_,fun i hi=>?_,?_⟩
  · unfold secretUpdate
    by_cases hir : r≤i
    · rw [ite_eq_left hir]
      have g := hs (i-r) (by omega_using [hi,hir])
      rw [show r+(i-r)=i by omega_using [hir]] at g
      exact ⟨L.keepPoly P (by lay) g.1,g.2.1⟩
    · rw [ite_eq_right hir]
      exact ⟨L.keepPoly P (by lay) (hS i (by omega_using [hir])).1,(hS i (by omega_using [hir])).2.1⟩
  · unfold secretUpdate
    rw [ite_eq_right (by omega_using [hi]),P.pa (show Reg.x27∈keptRegs by decide),ht.mem]
    exact (hS i hi).2.2
  · unfold secretUpdate
    rw [ite_eq_left (Nat.le_add_right r i),show r+i-r=i by omega_using []]
    intro k
    rw [sc_pa P,ht.mem]
    exact (hs i hi).2.2 k
  · rcases ho with ⟨e0,B,hB⟩|⟨e0,i,hi,hf⟩
    · rcases hG with ⟨hv1,C,ha,hb⟩|⟨hv0,hf⟩
      · refine .inl ⟨by rw [hv,hv1,e0]; decide,bmax C B,fun i hi => VG.Proof.MlDsa.KeyGen.rejNTTPoly_mono
          (VG.Proof.MlDsa.KeyGen.Bounds.le_max_left C B).rejNTT (ha i hi),fun i hi => ?_⟩
        unfold secretUpdate
        by_cases hir : r≤i
        · have g := VG.Proof.MlDsa.KeyGen.rejBoundedPoly_mono
            (VG.Proof.MlDsa.KeyGen.Bounds.le_max_right C B).rejBounded (hB (i-r) (by omega_using [hi,hir]))
          rw [show r+(i-r)=i by omega_using [hir]] at g
          rw [ite_eq_left hir]; exact g
        · rw [ite_eq_right hir]
          exact VG.Proof.MlDsa.KeyGen.rejBoundedPoly_mono
            (VG.Proof.MlDsa.KeyGen.Bounds.le_max_left C B).rejBounded (hb i (by omega_using [hir]))
      · exact .inr ⟨by rw [hv,hv0,e0]; decide,hf⟩
    · exact .inr ⟨by rw [hv,e0]; rcases good_01 hG with h|h <;> rw [h] <;> decide,
        VG.Proof.MlDsa.KeyGen.keyGenInternal_none_S (by omega_using [hr,hi]) hf⟩

theorem lenS_wd {p : Params} (hF : PFacts p) : lenS p=32*EtaPack.wd p.η := by
  rcases hF.eta with ⟨h,e⟩|⟨h,e⟩ <;> rw [e,h] <;> rfl

theorem packGroup_piece {p : Params} (hF : PFacts p) {S r : Nat} (hr : r+3≤p.ℓ+p.k) :
    Piece p S (Joined p · r) (GI p (r+3)) (callAt (secretPack p.η) (Impl.MlDsa.AArch64.Optimized.EtaPack.code p.η)
      (EtaPack.callArgs (sc 2736) (.x27,128+lenS p*r))) := by
  have hkl:=hF.kl; have hl:=hF.l; have hk:=hF.k; have hsc:=kg_eq p
  have hc : EtaPack.callChk kgR (kgW p) p.η (sc 2736) (.x27,128+lenS p*r)=true := by layd
  have hw : 128+lenS p*r+EtaPack.size p.η≤p.skLen := by layd
  refine ⟨fun σ s hp h => ?_,rel_of (EtaPack.call_tr (kgOk p) (eta24 hF) hc (secretPack p.η) (Q := Two p S) fun _ _ h => ⟨h.lx,h.ly,h.same⟩)
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.k1.kc h₂.k1.kc⟩
  have L:=h.k1.kc.lay hF hp
  refine WP.mono (EtaPack.call_ok L (eta24 hF) hc (secretPack p.η)) fun u ⟨P,h24,hq⟩ => ?_
  obtain ⟨A,T,hA,hT,hb,hf,hG⟩ := h.ex
  refine ⟨⟨h.k1.step hF hp P (by unfold k1Chk kcChk; layd),A,T,fun i hi => L.keepPoly P (by lay) (hA i hi),
    fun i hi => ⟨L.keepPoly P (by layd) (hT i hi).1,(hT i hi).2,?_⟩,by rw [h24]; exact hG⟩,h.sd.keep L P (by unfold tailChk; layd) (by unfold rhoChk; layd)⟩
  by_cases hir : i<r
  · exact (L.keepBytes P (by layd)).trans (hb i hir)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hir)
    have hj : j<3 := by omega_using [hi]
    have g := hq j hj (T (r+j)) fun k => by rw [sc_add]; exact hf j hj k
    rw [← lenS_wd hF] at g
    rw [P.pa (show Reg.x27∈keptRegs by decide),← g,pa,pa,BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_add,Nat.add_assoc]

theorem group_piece {p : Params} (hF : PFacts p) {S r r' : Nat} (hstk : 64 ≤ S) (hr : r+3≤p.ℓ+p.k) (h' : r≤r') (c : Impl.Sha3.AArch64.Callee) :
    Piece p S (GI p r') (GI p (r+3)) (secretGroup c p r) := by
  have hn : Piece p S (GI p r') (Fed p · r) (.block (secretNumbers r)) := by
    refine ⟨fun σ s hp h => secretNumbers_ok hF hp hr (h.1.down h') h.2,?_⟩
    have hc : ∃h,(taint.check (Taint.ofRegs [.x26]) (.block (secretNumbers r)) h).isSome=true := ⟨.block [],by with_unfolding_all rfl⟩
    obtain ⟨_,hc⟩ := hc
    exact rel_of (taintRel [.x26] (fun _ _ h=>Two.x26 h) hc) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.1.k1.kc h₂.1.k1.kc
  exact hn.seq ((try_piece hF hstk hr (.inl rfl) c).seq ((retry_piece hF hstk hr c).seq
    (Piece.seq ⟨fun σ s hp h => h.and_ok hF hp hr,block_nomem_tr fun i hi _ => by
      simp only [and24,List.mem_singleton] at hi; subst i; rfl⟩ (packGroup_piece hF hr))))

theorem init_piece {p : Params} (hF : PFacts p) {S : Nat} : Piece p S (KSamp p · (p.k*p.ℓ) 0) (GI p 0) (.block secretInit) := by
  refine ⟨fun σ s hp h => secretInit_ok hF hp (Nat.zero_le _) h,?_⟩
  have hc : ∃h,(taint.check (Taint.ofRegs [.x26]) (.block secretInit) h).isSome=true := ⟨.block [],by with_unfolding_all rfl⟩
  obtain ⟨_,hc⟩ := hc
  exact rel_of (taintRel [.x26] (fun _ _ h=>Two.x26 h) hc) fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.k1.kc h₂.k1.kc

theorem secrets_piece (c : Impl.Sha3.AArch64.Callee) {p : Params} (hF : PFacts p) (S : Nat) (hstk : 64 ≤ S) :
    Piece p S (KSamp p · (p.k*p.ℓ) 0) (KSamp p · (p.k*p.ℓ) (p.ℓ+p.k)) (secretsWith c p) := by
  have hN : 3≤p.ℓ+p.k := by rcases hF.mem with rfl|rfl|rfl <;> decide
  refine (init_piece hF).seq ((Piece.seqR (I := fun g => GI p (min (3*g) (p.ℓ+p.k))) ((p.ℓ+p.k+2)/3) 0 fun g _ hg => ?_).mono
    (fun _ _ _ h => by simpa using h) fun _ _ _ h => ?_)
  · have e : min (3*(g+1)) (p.ℓ+p.k)=secretFirst p g+3 := by unfold secretFirst; omega_using [hN]
    rw [e]
    exact group_piece hF hstk (by unfold secretFirst; omega_using [hN]) (by unfold secretFirst; omega_using [hN]) c
  · rw [show min (3*(0+(p.ℓ+p.k+2)/3)) (p.ℓ+p.k)=p.ℓ+p.k by omega_using []] at h
    exact h.1

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized
