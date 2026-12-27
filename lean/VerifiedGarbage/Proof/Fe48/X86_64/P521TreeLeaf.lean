module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521TreeComb
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# The P-521 comb of four lanes: its leaves, the table's entries with their limbs

The lookup of the signed comb (`HComb.point`) leaves an entry's `x` and `y` in lanes 0 and 1 of `ymm0`–`ymm10`, `y`
negated where the digit's top tooth is clear. `point_okL` says what limbs: those of the coordinates (`lim`), `y`'s
negated, which bounds them by `2 ^ w i`, as the trees' products need.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.HComb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (eR)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521.Comb (CR eW)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)
open VG.Impl.Fe48.X86_64.P521.Comb (EN KD KC RI E4)

attribute [local irreducible] VG.Spec.P521.p

/-- Lanes 0 and 1 of the registers 0 to 10: the limbs of `X` and of `Y`, those of `Y` negated where `b`. -/
def LimbsXY (X Y : Nat) (b : Bool) (t : State) : Prop :=
  ∀ i < 11, qv t (v i) 0 = BitVec.ofNat 64 (lim X i) ∧
    qv t (v i) 1 = (BitVec.ofNat 64 (lim Y i) ^^^ sg b) - sg b

section
variable {base : Addr}

/-- The limbs of an entry of the generator's table, as `gEnt_ok`. -/
theorem gEnt_okL {kb : Nat} (hkb : kb + 240 ≤ 8192) {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 kb)
    (hk : KAt base kb s.mem) (hx : wordsVal s.mem (s.gpr .rdx) 0 9 < 2 ^ 521) (hy : wordsVal s.mem (s.gpr .rdx) 72 9 < 2 ^ 521)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) :
    WP isa (.block gEnt) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      LimbsXY (nn (wordsVal s.mem (s.gpr .rdx) 0 9)) (nn (wordsVal s.mem (s.gpr .rdx) 72 9)) false t := by
  have rr (t : State) (hg : t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr) (o : Nat) (ho : o + 32 ≤ 240) : InRegions (t.rd ++ t.wr) (t.ea (at_ .r10 o)) 32 := by
    rw [Fe48.X86_64.ea_at, hg.1, h10, Offset.add_add, hg.2.1, hg.2.2]; exact in_rd hs (by omega) (by decide)
  unfold gEnt
  rw [WP.block_append_iff]
  refine wld (by decide) (rr s ⟨rfl, rfl, rfl⟩ _ (by decide)) fun s₁ q1 => ?_
  refine wld (by decide) (rr s₁ ⟨q1.gpr, q1.rd, q1.wr⟩ _ (by decide)) fun s₂ q2 => ?_
  have g2 := q2.gpr.trans q1.gpr
  have m2 := q2.mem.trans q1.mem
  refine wld (by decide) (rr s₂ ⟨g2, q2.rd.trans q1.rd, q2.wr.trans q1.wr⟩ _ (by decide)) fun s₃ q3 => ?_
  have g3 := q3.gpr.trans g2
  have m3 := q3.mem.trans m2
  refine wld (by decide) (rr s₃ ⟨g3, q3.rd.trans (q2.rd.trans q1.rd), q3.wr.trans (q2.wr.trans q1.wr)⟩ _ (by decide)) fun s₄ q4 => ?_
  refine wpan (by decide) fun s₅ q5 => wpan (by decide) fun s₆ q6 => WP.block_nil ?_
  have k1 {k : Nat} (hk4 : k < 4) := kq h10 hk (i := 16 + maskAt 2) (by decide) hk4
  have k2 {k : Nat} (hk4 : k < 4) := kq (s := s₁) (q1.gpr ▸ h10) (q1.mem ▸ hk) (i := 16 + maskAt 3) (by decide) hk4
  have k3 {k : Nat} (hk4 : k < 4) := kq (s := s₂) (g2 ▸ h10) (m2 ▸ hk) (i := 8) (by decide) hk4
  have k4 {k : Nat} (hk4 : k < 4) := kq (s := s₃) (g3 ▸ h10) (m3 ▸ hk) (i := 12) (by decide) hk4
  have L0 : GI 0 s s₆ := by
    refine ⟨q6.gpr.trans (q5.gpr.trans (q4.gpr.trans g3)), q6.mem.trans (q5.mem.trans (q4.mem.trans m3)),
      q6.rd.trans (q5.rd.trans (q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd)))), q6.wr.trans (q5.wr.trans (q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr)))),
      fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [q6.old 29 (by decide) (by decide), q5.old 29 (by decide) (by decide), q4.old 29 (by decide) (by decide), q3.old 29 (by decide) (by decide),
        q2.old 29 (by decide) (by decide), q1.new k hk']
      refine Eq.trans (k1 hk') ?_
      clear k1 k2 k3 k4; revert k; decide
    · rw [q6.old 27 (by decide) (by decide), q5.new k hk', q4.old 27 (by decide) (by decide), q3.new k hk', q4.old 26 (by decide) (by decide),
        q3.old 26 (by decide) (by decide), q2.new k hk']
      refine Eq.trans (congr (congrArg _ (k3 hk')) (k2 hk')) ?_
      clear k1 k2 k3 k4; revert k; decide
    · rw [q6.new k hk', q5.old 28 (by decide) (by decide), q4.new k hk', q5.old 26 (by decide) (by decide), q4.old 26 (by decide) (by decide),
        q3.old 26 (by decide) (by decide), q2.new k hk']
      refine Eq.trans (congr (congrArg _ (k4 hk')) (k2 hk')) ?_
      clear k1 k2 k3 k4; revert k; decide
  have key : ∀ n ≤ 11, WP isa (.block ((List.range n).flatMap gLimb)) s₆ (GI n s) := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil L0
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ht => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact glimb_ok (by omega) ht hx hy hr
  refine WP.mono (key 11 (by decide)) fun t h => ⟨⟨h.gpr, h.mem, h.rd, h.wr⟩, fun i hi => ⟨?_, ?_⟩⟩
  · rw [h.lim i hi 0 (by decide)]; rfl
  · rw [h.lim i hi 1 (by decide)]; simp [limG, sg]

/-- The sign of `y`, as `sign_ok`. -/
theorem sign_okL {s : State} {b : Bool} (h9 : s.gpr .r9 = sg b) {X Y : Nat} (hE : LimbsXY X Y false s) :
    WP isa (.block (([.eop (.vmovq (v 30) .r9), prm 30 30 1 0 1 1] : List Instr) ++ (List.range 11).flatMap fun i => [.eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30])) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ LimbsXY X Y b t := by
  rw [WP.block_append_iff]
  refine wmovq (by decide) fun s₁ q1 => wprm (by decide) fun s₂ q2 => WP.block_nil ?_
  have m30 : ∀ k < 4, qv s₂ (v 30) k = lsg b k := fun k hk => by
    rw [q2.new k hk]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl
    · exact q1.new 1 (by decide)
    · exact (q1.new 0 (by decide)).trans h9
    · exact q1.new 1 (by decide)
    · exact q1.new 1 (by decide)
  have key : ∀ n ≤ 11, WP isa (.block ((List.range n).flatMap fun i => [.eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30])) s₂ fun t =>
      (t.gpr = s₂.gpr ∧ t.mem = s₂.mem ∧ t.rd = s₂.rd ∧ t.wr = s₂.wr) ∧ (∀ k < 4, qv t (v 30) k = lsg b k) ∧
        (∀ i < n, ∀ k < 4, qv t (v i) k = (qv s₂ (v i) k ^^^ lsg b k) - lsg b k) ∧ ∀ i, n ≤ i → i < 11 → ∀ k < 4, qv t (v i) k = qv s₂ (v i) k := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, m30, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ _ _ => rfl⟩
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ⟨⟨tg, tm, tr, tw⟩, t30, tl, tn⟩ => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine wxor (by omega) fun u q3 => wpsb (by omega) fun u' q4 => WP.block_nil ?_
      refine ⟨⟨q4.gpr.trans (q3.gpr.trans tg), q4.mem.trans (q3.mem.trans tm), q4.rd.trans (q3.rd.trans tr), q4.wr.trans (q3.wr.trans tw)⟩,
        fun k hk => by rw [q4.old 30 (by decide) (by omega), q3.old 30 (by decide) (by omega), t30 k hk], fun i hi k hk => ?_,
        fun i hi hi' k hk => by rw [q4.old i (by omega) (by omega), q3.old i (by omega) (by omega), tn i (by omega) hi' k hk]⟩
      by_cases e : i = n
      · subst e
        rw [q4.new k hk, q3.new k hk, q3.old 30 (by decide) (by omega), t30 k hk, tn i (Nat.le_refl _) (by omega) k hk]
      · rw [q4.old i (by omega) e, q3.old i (by omega) e, tl i (by omega) k hk]
  refine WP.mono (key 11 (by decide)) fun t ⟨⟨tg, tm, tr, tw⟩, _, tl, _⟩ => ?_
  refine ⟨⟨tg.trans (q2.gpr.trans q1.gpr), tm.trans (q2.mem.trans q1.mem), tr.trans (q2.rd.trans q1.rd), tw.trans (q2.wr.trans q1.wr)⟩, fun i hi => ⟨?_, ?_⟩⟩
  · rw [tl i hi 0 (by decide), q2.old i (by omega) (by omega) 0, q1.old i (by omega) (by omega) 0, (hE i hi).1]
    simp [lsg]
  · rw [tl i hi 1 (by decide), q2.old i (by omega) (by omega) 1, q1.old i (by omega) (by omega) 1, (hE i hi).2]
    simp [lsg, sg]

end

/-- The entry's limbs and values: those of `X` and `Y`, `y` negated where `b`. -/
def EntL (xy : Nat → Nat → Fin p × Fin p) (j e : Nat) (b : Bool) (t : State) : Prop :=
  ∃ X Y, LimbsXY X Y b t ∧ X < 2 ^ 521 ∧ Y < 2 ^ 521 ∧ Fin.ofNat p X = (xy j e).1 ∧ Fin.ofNat p Y = (xy j e).2

section
variable {base : Addr}

/-- The vector of the entry at `rdx`, as `entryA_ok`. -/
theorem entryA_okL {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) {j e a : Nat} {m : Mem} {T : Addr}
    (tv : (wordsVal m T a 9 < p ∧ wordsVal m T (a + 72) 9 < p) ∧
      xy j e = (toM p (2 ^ (64 * 9)) (wordsVal m T a 9), toM p (2 ^ (64 * 9)) (wordsVal m T (a + 72) 9)))
    (hw : ∀ i < 18, word s.mem (s.gpr .rdx) (8 * i) = word m T (a + 8 * i)) {b : Bool} (h9 : s.gpr .r9 = sg b)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) : WP isa (.block (gEnt ++ signE)) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ EntL xy j e b t := by
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal s.mem (s.gpr .rdx) (8 * o) 9 = wordsVal m T (a + 8 * o) 9 :=
    words_eq 9 _ _ fun i hi => by
      have := hw (o + i) (by omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
  have w0 : wordsVal s.mem (s.gpr .rdx) 0 9 = wordsVal m T a 9 := wv 0 (Or.inl rfl)
  have w1 : wordsVal s.mem (s.gpr .rdx) 72 9 = wordsVal m T (a + 72) 9 := wv 9 (Or.inr rfl)
  rw [WP.block_append_iff]
  refine WP.mono (gEnt_okL (by decide) hc.scr hc.r10 hc.kok (by rw [w0]; exact Nat.lt_trans tv.1.1 p_lt) (by rw [w1]; exact Nat.lt_trans tv.1.2 p_lt) hr)
    fun a' ⟨⟨ag, am, ar, aw⟩, He⟩ => ?_
  rw [w0, w1] at He
  refine WP.mono (sign_okL (b := b) (by rw [ag]; exact h9) He) fun t ⟨⟨tg, tm, tr, tw⟩, H⟩ => ?_
  refine ⟨⟨tg.trans ag, tm.trans am, tr.trans ar, tw.trans aw⟩, _, _, H, nn_lt (Nat.lt_trans tv.1.1 p_lt), nn_lt (Nat.lt_trans tv.1.2 p_lt), ?_, ?_⟩
  · rw [nn_val, tv.2]
  · rw [nn_val, tv.2]

variable {T : Addr}

theorem point_okL {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {j : Nat} (hj : j < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa HComb.point.inline s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧ t.gpr .r12 = sg false ∧
      EntL xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44)) (!hTop B 6 2 (j % 44) (j / 44)) t := by
  have hs := hc.scr
  have hT := hI.tab
  have nw := hs.nowrap
  have he : hIdx B 6 2 (j % 44) (j / 44) < 32 := hIdx_lt B 6 2 _ _
  have hc44 : j % 44 < 44 := Nat.mod_lt _ (by decide)
  have e0 : HComb.point.inline = .seq (.block (HComb.digit ++ index ++ HComb.table)) (.seq HComb.select
    (.block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ (gEnt ++ signE)))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (digit_ok hs hj hb hI.dg) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  refine WP.mono_syms (index_ok (m := hIdx B 6 2 (j % 44) (j / 44) + 1) (by omega) a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  rw [ite_eq_right (by omega : ¬ hIdx B 6 2 (j % 44) (j / 44) + 1 = 0), Nat.add_sub_cancel] at b8
  rw [decide_eq_false (by omega)] at b12
  refine WP.mono (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ => ?_
  have k0 : KeepRegs eR s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  have o44 : 4608 * (j % 44) + 4608 ≤ 202752 := by omega
  refine WP.seq (WP.mono (select_ok hc' he (by rw [kc.gpr _ (by decide)]; exact b8) cd (sub_in (by rw [k0.rd, k0.wr]; rw [sb, sa, hT.sym]; exact hT.rd) o44)
    fun i hi => by rw [sb, sa, hT.sym, Offset.add_add]; exact hT.far _ (by omega)) fun d ⟨kd, ud, wd⟩ => ?_)
  rw [sb, sa, hT.sym, m0] at wd
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 2880 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 2880 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : KeepRegs eR s f := (k0.trans (kd.mono (by decide))).trans (kf.mono (by decide))
  have u1 : Unch base eW s.mem f.mem := by rw [fm, ← m0]; exact ud
  have hf := hc.next k1 (by decide) u1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 2880 := by rw [fd, hd.rdi]
  refine WP.mono (entryA_okL hf (hT.val (j % 44) hc44 _ he) (fun i hi => ?_) (b := !hTop B 6 2 (j % 44) (j / 44)) ?_ fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, H⟩ => ?_
  · have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  · rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  · exact ⟨⟨fun r hr => by rw [gg]; exact k1.gpr r hr, gr.trans k1.rd, gw.trans k1.wr⟩, by rw [gm]; exact u1,
      by rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12, H⟩

end

end VG.Proof.Fe48.X86_64.P521.HComb

/-! ## Storing an entry to a leaf -/

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG VG.X86_64 VG.Impl.Fe48.X86_64.P521Tree VG.Proof.MlKem.X86_64
open VG.Proof.Mont VG.Proof.Weierstrass
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Fe48.X86_64.Comb (xr)

private theorem ea_r (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d := by
  simp only [State.ea, at_]; congr 1

private theorem qword_srl (a : BitVec 128) : qword (a >>> (min (BitVec.toNat (8 : BitVec 8)) 16 * 8)) 0 = qword a 1 := by
  simp only [qword]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]

theorem st2_ok (s : State) (r : XReg) (d1 d2 : Nat)
    (hw1 : InRegions s.wr (s.gpr .r15 + BitVec.ofNat 64 d1) 8)
    (hw2 : InRegions s.wr (s.gpr .r15 + BitVec.ofNat 64 d2) 8) :
    WP isa (.block [.vmovqStore (at_ .r15 d1) r, .vop (.vshift .psrldq .l128 r r 8), .vmovqStore (at_ .r15 d2) r]) s
      fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ (∀ r', r' ≠ r → t.xmm r' = s.xmm r') ∧
      t.mem = (s.mem.writeW (s.gpr .r15 + BitVec.ofNat 64 d1) (qword (s.xmm r) 0)).writeW
        (s.gpr .r15 + BitVec.ofNat 64 d2) (qword (s.xmm r) 1) := by
  xrun [hw1, hw2, ea_r, VOp.exec, State.setV, State.lane, XShiftOp.eval, qword_srl]
  intro r' h; simp [h]

theorem xr_inj {i j : Nat} (hi : i < 11) (hj : j < 11) (h : xr i = xr j) : i = j := by
  revert h; revert j; revert i; decide

/-- Words of a leaf written so far: limb `i` of lane `l`, for `11 l + i < n`. -/
def Part (base : Addr) (D : Nat) (F : Nat → Nat → BitVec 64 × BitVec 64) (m m' : Mem) (n : Nat) : Prop :=
  Unch base [(D, 704)] m m' ∧ ∀ l i, i < 11 → 11 * l + i < n →
    word m' base (D + 32 * i + 8 * l) = (F l i).1 ∧ word m' base (D + 352 + 32 * i + 8 * l) = (F l i).2

theorem word_wr_ne (m : Mem) (base : Addr) {o d : Nat} (v : BitVec 64) (h : d + 8 ≤ o ∨ o + 8 ≤ d)
    (ho : o + 8 ≤ 2 ^ 64) (hd : d + 8 ≤ 2 ^ 64) : word (m.writeW (off base o) v) base d = word m base d :=
  (writeW_outside m base v ho).word (by omega) hd

theorem unch_wr {base : Addr} {D o : Nat} {m m' : Mem} (h : Unch base [(D, 704)] m m') (v : BitVec 64)
    (ho1 : D ≤ o) (ho2 : o + 8 ≤ D + 704) (hb : D + 704 ≤ 2 ^ 64) :
    Unch base [(D, 704)] m (m'.writeW (off base o) v) := fun x hx => by
  have h1 := hx _ (List.mem_singleton_self _)
  have h2 := writeW_outside m' base v (d := o) (by omega) x
  revert h1 h2; generalize ofs base x = q; intro h1 h2
  rw [h2 (by dsimp only at h1; omega)]
  exact h x hx

theorem part_step {base : Addr} {D : Nat} {F} {m m' : Mem} {l i : Nat} (hl : l < 4) (hi : i < 11)
    (hb : D + 704 ≤ 2 ^ 64) (hp : Part base D F m m' (11 * l + i)) :
    Part base D F m ((m'.writeW (off base (D + 32 * i + 8 * l)) (F l i).1).writeW
      (off base (D + 352 + 32 * i + 8 * l)) (F l i).2) (11 * l + i + 1) := by
  refine ⟨unch_wr (unch_wr hp.1 _ (by omega) (by omega) hb) _ (by omega) (by omega) hb, fun l' i' hi' hn => ?_⟩
  by_cases e : 11 * l' + i' = 11 * l + i
  · obtain rfl : l' = l := by omega
    obtain rfl : i' = i := by omega
    refine ⟨?_, word_writeW_self _ _ _ _⟩
    rw [word_wr_ne _ _ _ (by omega) (by omega) (by omega), word_writeW_self]
  · have h' : 11 * l' + i' < 11 * l + i := by omega
    obtain ⟨h1, h2⟩ := hp.2 l' i' hi' h'
    have hl' : l' < 4 := by omega
    rw [word_wr_ne _ _ _ (by omega) (by omega) (by omega), word_wr_ne _ _ _ (by omega) (by omega) (by omega),
      word_wr_ne _ _ _ (by omega) (by omega) (by omega), word_wr_ne _ _ _ (by omega) (by omega) (by omega)]
    exact ⟨h1, h2⟩

theorem off_ofNat (base : Addr) (a b : Nat) : off base a + BitVec.ofNat 64 b = off base (a + b) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

theorem storeN_ok (s : State) {base : Addr} {D l : Nat} {F} {m0 : Mem} (hl : l < 4)
    (hr : s.gpr .r15 = off base D) (hb : D + 704 ≤ 2 ^ 64)
    (hw : ∀ o, D ≤ o → o + 8 ≤ D + 704 → InRegions s.wr (off base o) 8)
    (hF : ∀ i < 11, qword (s.xmm (xr i)) 0 = (F l i).1 ∧ qword (s.xmm (xr i)) 1 = (F l i).2)
    (hp : Part base D F m0 s.mem (11 * l)) : ∀ n ≤ 11,
    WP isa (.block ((List.range n).flatMap (storeI l))) s fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ j, n ≤ j → j < 11 → t.xmm (xr j) = s.xmm (xr j)) ∧ Part base D F m0 t.mem (11 * l + n)
  | 0, _ => WP.block_nil_iff.2 ⟨rfl, rfl, rfl, fun _ _ _ => rfl, hp⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (storeN_ok s hl hr hb hw hF hp n (by omega)) fun t ⟨hg, hrd, hwr, hx, hq⟩ => ?_
    have e1 : t.gpr .r15 + BitVec.ofNat 64 (32 * n + 8 * l) = off base (D + 32 * n + 8 * l) := by
      rw [hg, hr, off_ofNat, Nat.add_assoc]
    have e2 : t.gpr .r15 + BitVec.ofNat 64 (352 + 32 * n + 8 * l) = off base (D + 352 + 32 * n + 8 * l) := by
      rw [hg, hr, off_ofNat]; congr 1; omega
    refine WP.mono (st2_ok t (xr n) _ _ (by rw [e1, hwr]; exact hw _ (by omega) (by omega))
      (by rw [e2, hwr]; exact hw _ (by omega) (by omega))) fun u ⟨ug, urd, uwr, ux, um⟩ => ?_
    refine ⟨ug.trans hg, urd.trans hrd, uwr.trans hwr, fun j hj hj' => ?_, ?_⟩
    · rw [ux _ (fun h => by have := xr_inj hj' (by omega) h; omega), hx j (by omega) hj']
    · rw [um, e1, e2, hx n (Nat.le_refl _) (by omega), (hF n (by omega)).1, (hF n (by omega)).2]
      exact part_step hl (by omega) hb hq

theorem storeL_ok (s : State) {base : Addr} {D l : Nat} {F} {m0 : Mem} (hl : l < 4)
    (hr : s.gpr .r15 = off base D) (hb : D + 704 ≤ 2 ^ 64)
    (hw : ∀ o, D ≤ o → o + 8 ≤ D + 704 → InRegions s.wr (off base o) 8)
    (hF : ∀ i < 11, qword (s.xmm (xr i)) 0 = (F l i).1 ∧ qword (s.xmm (xr i)) 1 = (F l i).2)
    (hp : Part base D F m0 s.mem (11 * l)) :
    WP isa (.block (storeL l)) s fun t => (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧
      t.gpr .rbx = s.gpr .rbx + 1 ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Part base D F m0 t.mem (11 * (l + 1)) := by
  rw [storeL, WP.block_append_iff]
  refine WP.mono (storeN_ok s hl hr hb hw hF hp 11 (Nat.le_refl _)) fun t ⟨hg, hrd, hwr, _, hq⟩ => ?_
  xrun
  refine ⟨fun r hr => ?_, by rw [hg], hrd, hwr, by rw [show 11 * (l + 1) = 11 * l + 11 by omega]; exact hq⟩
  simp [hr, hg]

end VG.Proof.Fe48.X86_64.P521Tree
