module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521TreeComb
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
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

-- separate module: the look-ups and stores of the leaves, whose symbolic runs build in parallel with the trees' checks

/-!
# The P-521 comb's leaves, the table's entries with their limbs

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

theorem word_wr_ne (m : Mem) (base : Addr) {o d : Nat} (v : BitVec 64) (h : d + 8 ≤ o ∨ o + 8 ≤ d)
    (ho : o + 8 ≤ 2 ^ 64) (hd : d + 8 ≤ 2 ^ 64) : word (m.writeW (off base o) v) base d = word m base d :=
  (writeW_outside m base v ho).word (by omega) hd

theorem off_ofNat (base : Addr) (a b : Nat) : off base a + BitVec.ofNat 64 b = off base (a + b) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

end VG.Proof.Fe48.X86_64.P521Tree

/-! ## A leaf: four lookups, each stored to its lane -/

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

attribute [local irreducible] VG.Spec.P521.p

variable {base T : Addr}

/-- The table lies past the 24 KiB working space. -/
def Far24 (base T : Addr) (n : Nat) : Prop := ∀ i < n, 24576 ≤ VG.Proof.Mont.ofs base (T + BitVec.ofNat 64 i)

theorem Far24.word {n : Nat} (h : Far24 base T n) {m m' : Mem} {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 24576) {d : Nat} (hd : d + 8 ≤ n) :
    m'.readW (T + BitVec.ofNat 64 d) 64 = m.readW (T + BitVec.ofNat 64 d) 64 := by
  refine Mem.readW_congr fun b hb => ?_
  rw [Offset.add_add]
  exact hU _ fun w hw => Or.inr (by have := hW w hw; have := h (d + b) (by omega); omega)

theorem HTab.next24 {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : HTab base T xy s) (hF : Far24 base T 202752)
    {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 24576) (hs : t.syms = s.syms) : HTab base T xy t :=
  have hw : ∀ {a n : Nat}, a + 8 * n ≤ 202752 → wordsVal t.mem T a n = wordsVal s.mem T a n := fun {a n} ha =>
    words_eq n a a fun _ _ => hF.word hU hW (by omega)
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [hw (by omega), hw (by omega)]; exact h.val j hj e he⟩

/-- Leaf lane `f` holds digit `j`'s entry: the limbs of its `x`, and those of its `y`, negated where the top tooth is
clear. -/
def LeafE (xy : Nat → Nat → Fin p × Fin p) (B j : Nat) (f : Nat → BitVec 64 × BitVec 64) : Prop :=
  ∃ X Y, X < 2 ^ 521 ∧ Y < 2 ^ 521 ∧ Fin.ofNat p X = (xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44))).1 ∧
    Fin.ofNat p Y = (xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44))).2 ∧ ∀ i < 11,
    f i = (BitVec.ofNat 64 (lim X i), (BitVec.ofNat 64 (lim Y i) ^^^ sg (!hTop B 6 2 (j % 44) (j / 44))) -
      sg (!hTop B 6 2 (j % 44) (j / 44)))

theorem qword256_lo (h x : BitVec 128) {k : Nat} (hk : k < 2) : qword256 (h ++ x) k = qword x k := by
  simp only [qword256, qword]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have : 64 * k + j < 128 := by omega
  simp [this, hj]

theorem vreg_lo {i : Nat} (hi : i < 11) : vreg i = .lo (xr i) := by
  revert i; decide

theorem qv_xr (t : State) {i k : Nat} (hi : i < 11) (hk : k < 2) : qv t (v i) k = qword (t.xmm (xr i)) k := by
  simp only [qv, v, vreg_lo hi, State.vy, State.ymm]; exact qword256_lo _ _ hk

theorem seq_step {a b c : Prog isa} {s : State} {P Q : State → Prop} (h : WP isa (.seq a b) s P)
    (k : ∀ t, P t → WP isa c t Q) : WP isa (.seq a (.seq b c)) s Q :=
  WP.seq_iff.2 (WP.mono (WP.seq_iff.1 h) fun _ ht => WP.seq_iff.2 (WP.mono ht k))

/-! ## The loop over leaves -/

section Loop

/-- The leaf at `D` holds the entries of digits `j` to `j + 3`. -/
def LeafAt (xy : Nat → Nat → Fin p × Fin p) (B : Nat) (base : Addr) (m : Mem) (D j : Nat) : Prop :=
  ∃ G : Nat → Nat → BitVec 64 × BitVec 64, (∀ l < 4, LeafE xy B (j + l) (G l)) ∧ ∀ l < 4, ∀ i < 11,
    word m base (D + 32 * i + 8 * l) = (G l i).1 ∧ word m base (D + 352 + 32 * i + 8 * l) = (G l i).2

end Loop

end VG.Proof.Fe48.X86_64.P521.HComb
