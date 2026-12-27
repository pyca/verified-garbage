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
def Part (base : Addr) (W : List (Nat × Nat)) (D : Nat) (F : Nat → Nat → BitVec 64 × BitVec 64) (m m' : Mem)
    (n : Nat) : Prop :=
  Unch base W m m' ∧ ∀ l i, i < 11 → 11 * l + i < n →
    word m' base (D + 32 * i + 8 * l) = (F l i).1 ∧ word m' base (D + 352 + 32 * i + 8 * l) = (F l i).2

theorem word_wr_ne (m : Mem) (base : Addr) {o d : Nat} (v : BitVec 64) (h : d + 8 ≤ o ∨ o + 8 ≤ d)
    (ho : o + 8 ≤ 2 ^ 64) (hd : d + 8 ≤ 2 ^ 64) : word (m.writeW (off base o) v) base d = word m base d :=
  (writeW_outside m base v ho).word (by omega) hd

theorem unch_wr {base : Addr} {W : List (Nat × Nat)} {D o : Nat} {m m' : Mem} (hm : (D, 704) ∈ W)
    (h : Unch base W m m') (v : BitVec 64) (ho1 : D ≤ o) (ho2 : o + 8 ≤ D + 704) (hb : D + 704 ≤ 2 ^ 64) :
    Unch base W m (m'.writeW (off base o) v) := fun x hx => by
  have h1 := hx _ hm
  have h2 := writeW_outside m' base v (d := o) (by omega) x
  revert h1 h2; generalize ofs base x = q; intro h1 h2
  rw [h2 (by dsimp only at h1; omega)]
  exact h x hx

theorem part_step {base : Addr} {W : List (Nat × Nat)} {D : Nat} {F} {m m' : Mem} {l i : Nat} (hm : (D, 704) ∈ W)
    (hl : l < 4) (hi : i < 11) (hb : D + 704 ≤ 2 ^ 64) (hp : Part base W D F m m' (11 * l + i)) :
    Part base W D F m ((m'.writeW (off base (D + 32 * i + 8 * l)) (F l i).1).writeW
      (off base (D + 352 + 32 * i + 8 * l)) (F l i).2) (11 * l + i + 1) := by
  refine ⟨unch_wr hm (unch_wr hm hp.1 _ (by omega) (by omega) hb) _ (by omega) (by omega) hb, fun l' i' hi' hn => ?_⟩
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

theorem storeN_ok (s : State) {base : Addr} {W : List (Nat × Nat)} {D l : Nat} {F} {m0 : Mem} (hm : (D, 704) ∈ W) (hl : l < 4)
    (hr : s.gpr .r15 = off base D) (hb : D + 704 ≤ 2 ^ 64)
    (hw : ∀ o, D ≤ o → o + 8 ≤ D + 704 → InRegions s.wr (off base o) 8)
    (hF : ∀ i < 11, qword (s.xmm (xr i)) 0 = (F l i).1 ∧ qword (s.xmm (xr i)) 1 = (F l i).2)
    (hp : Part base W D F m0 s.mem (11 * l)) : ∀ n ≤ 11,
    WP isa (.block ((List.range n).flatMap (storeI l))) s fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ j, n ≤ j → j < 11 → t.xmm (xr j) = s.xmm (xr j)) ∧ Part base W D F m0 t.mem (11 * l + n) ∧
      Unch base W s.mem t.mem
  | 0, _ => WP.block_nil_iff.2 ⟨rfl, rfl, rfl, fun _ _ _ => rfl, hp, Unch.refl _ _ _⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (storeN_ok s hm hl hr hb hw hF hp n (by omega)) fun t ⟨hg, hrd, hwr, hx, hq, hu⟩ => ?_
    have e1 : t.gpr .r15 + BitVec.ofNat 64 (32 * n + 8 * l) = off base (D + 32 * n + 8 * l) := by
      rw [hg, hr, off_ofNat, Nat.add_assoc]
    have e2 : t.gpr .r15 + BitVec.ofNat 64 (352 + 32 * n + 8 * l) = off base (D + 352 + 32 * n + 8 * l) := by
      rw [hg, hr, off_ofNat]; congr 1; omega
    refine WP.mono (st2_ok t (xr n) _ _ (by rw [e1, hwr]; exact hw _ (by omega) (by omega))
      (by rw [e2, hwr]; exact hw _ (by omega) (by omega))) fun u ⟨ug, urd, uwr, ux, um⟩ => ?_
    refine ⟨ug.trans hg, urd.trans hrd, uwr.trans hwr, fun j hj hj' => ?_, ?_, ?_⟩
    · rw [ux _ (fun h => by have := xr_inj hj' (by omega) h; omega), hx j (by omega) hj']
    · rw [um, e1, e2, hx n (Nat.le_refl _) (by omega), (hF n (by omega)).1, (hF n (by omega)).2]
      exact part_step hm hl (by omega) hb hq
    · rw [um, e1, e2]
      exact unch_wr hm (unch_wr hm hu _ (by omega) (by omega) hb) _ (by omega) (by omega) hb

theorem storeL_ok (s : State) {base : Addr} {W : List (Nat × Nat)} {D l : Nat} {F} {m0 : Mem} (hm : (D, 704) ∈ W) (hl : l < 4)
    (hr : s.gpr .r15 = off base D) (hb : D + 704 ≤ 2 ^ 64)
    (hw : ∀ o, D ≤ o → o + 8 ≤ D + 704 → InRegions s.wr (off base o) 8)
    (hF : ∀ i < 11, qword (s.xmm (xr i)) 0 = (F l i).1 ∧ qword (s.xmm (xr i)) 1 = (F l i).2)
    (hp : Part base W D F m0 s.mem (11 * l)) :
    WP isa (.block (storeL l)) s fun t => (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧
      t.gpr .rbx = s.gpr .rbx + 1 ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Part base W D F m0 t.mem (11 * (l + 1)) ∧
      Unch base W s.mem t.mem := by
  rw [storeL, WP.block_append_iff]
  refine WP.mono (storeN_ok s hm hl hr hb hw hF hp 11 (Nat.le_refl _)) fun t ⟨hg, hrd, hwr, _, hq, hu⟩ => ?_
  xrun
  refine ⟨fun r hr => ?_, by rw [hg], hrd, hwr, by rw [show 11 * (l + 1) = 11 * l + 11 by omega]; exact hq, hu⟩
  simp [hr, hg]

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
open VG.Proof.Fe48.X86_64.P521Tree (Part storeL_ok)
open VG.Impl.Fe48.X86_64.P521Tree (storeL leafCode)

attribute [local irreducible] VG.Spec.P521.p

variable {base T : Addr}

/-- The table lies past the 24 KiB working space. -/
def Far24 (base T : Addr) (n : Nat) : Prop := ∀ i < n, 24576 ≤ VG.Proof.Mont.ofs base (T + BitVec.ofNat 64 i)

theorem Far24.far {n : Nat} (h : Far24 base T n) : Far base T n := fun i hi => by have := h i hi; omega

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

theorem Part.congr {W : List (Nat × Nat)} {D : Nat} {F G} {m m' : Mem} {n : Nat} (h : Part base W D F m m' n)
    (e : ∀ l i, i < 11 → 11 * l + i < n → G l i = F l i) : Part base W D G m m' n :=
  ⟨h.1, fun l i hi hn => by rw [e l i hi hn]; exact h.2 l i hi hn⟩

theorem Part.point {D : Nat} {F} {m m' m'' : Mem} {n : Nat} (h : Part base (eW ++ [(D, 704)]) D F m m' n)
    (hU : Unch base eW m' m'') (hn44 : n ≤ 44) (hD : 8192 ≤ D) (hD' : D + 704 ≤ 24576) :
    Part base (eW ++ [(D, 704)]) D F m m'' n :=
  ⟨(h.1.trans hU).mono fun w hw => by
    rcases List.mem_append.1 hw with h | h
    · exact h
    · exact List.mem_append_left _ h, fun l i hi hn => by
    have hd : ∀ d, D ≤ d → d + 8 ≤ D + 704 → ∀ w ∈ eW, d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d := fun d h1 h2 w hw => by
      simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only; omega)
    obtain ⟨h1, h2⟩ := h.2 l i hi hn
    have hl : l < 4 := by omega
    rw [hU.word (hd _ (by omega) (by omega)) (by omega), hU.word (hd _ (by omega) (by omega)) (by omega)]
    exact ⟨h1, h2⟩⟩

theorem lane_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} {m0 : Mem} {F} {D l j : Nat}
    (hc : CR base s) (hI : HEnt base T xy B s) (hS : Scr s base 24576) (hl : l < 4) (hj : j < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hr : s.gpr .r15 = off base D) (hD : 8192 ≤ D) (hD' : D + 704 ≤ 24576)
    (hp : Part base (eW ++ [(D, 704)]) D F m0 s.mem (11 * l)) :
    WP isa (.seq HComb.point.inline (.block (storeL l))) s fun t => KeepRegs (.rbx :: eR) s t ∧
      t.gpr .rbx = s.gpr .rbx + 1 ∧ Unch base (eW ++ [(D, 704)]) s.mem t.mem ∧ ∃ G, (∀ l' < l, G l' = F l') ∧
      LeafE xy B j (G l) ∧ Part base (eW ++ [(D, 704)]) D G m0 t.mem (11 * (l + 1)) := by
  have hm : (D, 704) ∈ eW ++ [(D, 704)] := List.mem_append_right _ (List.mem_singleton_self _)
  refine WP.seq (WP.mono (point_okL hc hI hj hb) fun a ⟨ka, ua, _, X, Y, hXY, hX, hY, ex, ey⟩ => ?_)
  let G : Nat → Nat → BitVec 64 × BitVec 64 := fun l' i => if l' = l then (BitVec.ofNat 64 (lim X i),
    (BitVec.ofNat 64 (lim Y i) ^^^ sg (!hTop B 6 2 (j % 44) (j / 44))) - sg (!hTop B 6 2 (j % 44) (j / 44))) else F l' i
  have hp' : Part base (eW ++ [(D, 704)]) D G m0 a.mem (11 * l) :=
    Part.congr (Part.point hp ua (by omega) hD hD') fun l' i _ hn => by
      have : l' ≠ l := by omega
      simp only [G, this, ↓reduceIte]
  have nr : ∀ r ∈ [Reg.r15], r ∉ eR := by decide
  refine WP.mono (storeL_ok a (F := G) hm hl (by rw [ka.gpr _ (nr _ (List.mem_singleton_self _)), hr])
    (by have := hS.nowrap; omega)
    (fun o h1 h2 => by rw [ka.wr]; exact ⟨_, hS.wr, hS.contains (by omega) (by decide)⟩)
    (fun i hi => by
      rw [← qv_xr a hi (by decide), ← qv_xr a hi (by decide), (hXY i hi).1, (hXY i hi).2]
      simp only [G, ↓reduceIte, and_self]) hp') fun t ⟨tg, tb, trd, twr, tp, tu⟩ => ?_
  have hrbx : Reg.rbx ∉ eR := by decide
  refine ⟨⟨fun r hr => ?_, trd.trans ka.rd, twr.trans ka.wr⟩, by rw [tb, ka.gpr _ hrbx], ?_,
    G, fun l' hl' => funext fun i => by simp only [G, show l' ≠ l by omega, ↓reduceIte],
    ⟨X, Y, hX, hY, ex, ey, fun i _ => by simp only [G, ↓reduceIte]⟩, tp⟩
  · simp only [List.mem_cons, not_or] at hr
    rw [tg r hr.1, ka.gpr r hr.2]
  · exact (ua.trans tu).mono fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact List.mem_append_left _ h
      · exact h

theorem leaf_eq : leafCode.inlineAll = .seq HComb.point.inline (.seq (.block (storeL 0)) (.seq HComb.point.inline
    (.seq (.block (storeL 1)) (.seq HComb.point.inline (.seq (.block (storeL 2)) (.seq HComb.point.inline
      (.block (storeL 3)))))))) := rfl

/-- After `n` lanes of a leaf at `D` from digit `j`. -/
structure LInv (xy : Nat → Nat → Fin p × Fin p) (B j D : Nat) (s : State) (n : Nat) (t : State) : Prop where
  cr : CR base t
  ent : HEnt base T xy B t
  scr : Scr t base 24576
  rbx : t.gpr .rbx = BitVec.ofNat 64 (j + n)
  keep : KeepRegs (.rbx :: eR) s t
  syms : t.syms = s.syms
  unch : Unch base (eW ++ [(D, 704)]) s.mem t.mem
  part : ∃ G, (∀ l < n, LeafE xy B (j + l) (G l)) ∧ Part base (eW ++ [(D, 704)]) D G s.mem t.mem (11 * n)

theorem lane_step {xy : Nat → Nat → Fin p × Fin p} {B j D n : Nat} {s t : State} (hT : Far24 base T 202752)
    (hn : n < 4) (hj : j + n < 88) (hr : s.gpr .r15 = off base D) (hD : 8192 ≤ D) (hD' : D + 704 ≤ 24576)
    (h : LInv (base := base) (T := T) xy B j D s n t) :
    WP isa (.seq HComb.point.inline (.block (storeL n))) t (LInv (base := base) (T := T) xy B j D s (n + 1)) := by
  obtain ⟨G, hG, hp⟩ := h.part
  have r15 : t.gpr .r15 = off base D := by rw [h.keep.gpr _ (by decide), hr]
  refine WP.mono_syms (lane_ok h.cr h.ent h.scr hn hj h.rbx r15 hD hD' hp)
    fun u ⟨ku, bu, uu, G', e', le', pu⟩ su => ?_
  have hW : ∀ w ∈ eW ++ [(D, 704)], 2800 ≤ w.1 ∨ w.1 + w.2 ≤ 2560 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    · rw [List.mem_singleton.1 hw]; dsimp only; omega
  have hW' : ∀ w ∈ eW ++ [(D, 704)], w.1 + w.2 ≤ 24576 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    · rw [List.mem_singleton.1 hw]; dsimp only; omega
  have hW3 : ∀ w ∈ eW ++ [(D, 704)], 3024 + 8 * 10 ≤ w.1 ∨ w.1 + w.2 ≤ 3024 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    · rw [List.mem_singleton.1 hw]; dsimp only; omega
  have nr : Reg.rdi ∉ Reg.rbx :: eR ∧ Reg.r10 ∉ Reg.rbx :: eR := by decide
  refine ⟨h.cr.next ku nr uu hW, ⟨HTab.next24 h.ent.tab hT ku uu hW' su, ?_⟩, h.scr.of_keepRegs ku nr.1, ?_,
    h.keep.trans ku, su.trans h.syms, ?_, G', fun l hl => ?_, ?_⟩
  · rw [uu.wordsVal hW3 (by omega)]; exact h.ent.dg
  · rw [bu, h.rbx, ← Nat.add_assoc, BitVec.ofNat_add (j + n) 1]; rfl
  · exact (h.unch.trans uu).mono fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact h
      · exact h
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · rw [e' l hl]; exact hG l hl
    · exact le'
  · exact pu

theorem seq_step {a b c : Prog isa} {s : State} {P Q : State → Prop} (h : WP isa (.seq a b) s P)
    (k : ∀ t, P t → WP isa c t Q) : WP isa (.seq a (.seq b c)) s Q :=
  WP.seq_iff.2 (WP.mono (WP.seq_iff.1 h) fun _ ht => WP.seq_iff.2 (WP.mono ht k))

theorem leaf_ok {xy : Nat → Nat → Fin p × Fin p} {B j D : Nat} {s : State} (hT : Far24 base T 202752)
    (hc : CR base s) (hI : HEnt base T xy B s) (hS : Scr s base 24576) (hj : j + 4 ≤ 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hr : s.gpr .r15 = off base D) (hD : 8192 ≤ D) (hD' : D + 704 ≤ 24576) :
    WP isa leafCode.inlineAll s (LInv (base := base) (T := T) xy B j D s 4) := by
  have h0 : LInv (base := base) (T := T) xy B j D s 0 s :=
    ⟨hc, hI, hS, by rw [hb]; rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, rfl, Unch.refl _ _ _,
      fun _ _ => (0, 0), fun _ h => absurd h (Nat.not_lt_zero _), Unch.refl _ _ _, fun _ _ _ h => absurd h (by omega)⟩
  rw [leaf_eq]
  refine seq_step (lane_step hT (by decide) (by omega) hr hD hD' h0) fun a ha => ?_
  refine seq_step (lane_step hT (by decide) (by omega) hr hD hD' ha) fun b hb => ?_
  refine seq_step (lane_step hT (by decide) (by omega) hr hD hD' hb) fun c hc => ?_
  exact lane_step hT (by decide) (by omega) hr hD hD' hc

/-! ## The loop over leaves -/

section Loop
open VG.Impl.Fe48.X86_64.P521Tree (leaves)

/-- The leaf at `D` holds the entries of digits `j` to `j + 3`. -/
def LeafAt (xy : Nat → Nat → Fin p × Fin p) (B : Nat) (base : Addr) (m : Mem) (D j : Nat) : Prop :=
  ∃ G : Nat → Nat → BitVec 64 × BitVec 64, (∀ l < 4, LeafE xy B (j + l) (G l)) ∧ ∀ l < 4, ∀ i < 11,
    word m base (D + 32 * i + 8 * l) = (G l i).1 ∧ word m base (D + 352 + 32 * i + 8 * l) = (G l i).2

theorem LeafAt.unch {xy : Nat → Nat → Fin p × Fin p} {B D j : Nat} {m m' : Mem} (h : LeafAt xy B base m D j)
    {W : List (Nat × Nat)} (hU : Unch base W m m') (hW : ∀ w ∈ W, D + 704 ≤ w.1 ∨ w.1 + w.2 ≤ D)
    (hD : D + 704 ≤ 2 ^ 64) : LeafAt xy B base m' D j := by
  obtain ⟨G, hG, hw⟩ := h
  refine ⟨G, hG, fun l hl i hi => ?_⟩
  rw [hU.word (fun w h => by have := hW w h; omega) (by omega),
    hU.word (fun w h => by have := hW w h; omega) (by omega)]
  exact hw l hl i hi

theorem LInv.leafAt {xy : Nat → Nat → Fin p × Fin p} {B j D : Nat} {s t : State}
    (h : LInv (base := base) (T := T) xy B j D s 4 t) : LeafAt xy B base t.mem D j := by
  obtain ⟨G, hG, hp⟩ := h.part
  exact ⟨G, hG, fun l hl i hi => hp.2 l i hi (by omega)⟩

theorem leaves_eq : leaves.inlineAll = .loop (.seq leafCode.inlineAll
    (.block [.alu .add .r15 (.imm 704), .alu .sub .r13 (.imm 1)])) .ne := rfl

theorem adv_ok (s : State) {D n : Nat} (hr : s.gpr .r15 = off base D) (hn : s.gpr .r13 = BitVec.ofNat 64 (n + 1))
    (hn' : n + 1 < 2 ^ 64) :
    WP isa (.block [.alu .add .r15 (.imm 704), .alu .sub .r13 (.imm 1)]) s fun t =>
      (t.gpr .r15 = off base (D + 704) ∧ t.gpr .r13 = BitVec.ofNat 64 n ∧ t.zf = some (decide (n = 0)) ∧
        t.mem = s.mem) ∧ KeepRegs [.r15, .r13] s t := by
  refine wpk _ ?_ rfl
  xrun
  refine ⟨by rw [hr]; simp only [off, BitVec.add_assoc, BitVec.ofNat_add]; rfl, ?_, ?_⟩
  · rw [hn, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  · have e : s.gpr .r13 - 1 = BitVec.ofNat 64 n := by
      rw [hn, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    rw [e]
    by_cases h0 : n = 0
    · subst h0; rfl
    · have : BitVec.ofNat 64 n ≠ 0 := fun h => h0 (by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
      simp only [h0, decide_false]; exact decide_eq_false this

/-- After `i` of a loop's leaves from `D` and digit `j`. -/
structure LoopI (xy : Nat → Nat → Fin p × Fin p) (B j D : Nat) (s : State) (i : Nat) (t : State) : Prop where
  cr : CR base t
  ent : HEnt base T xy B t
  scr : Scr t base 24576
  rbx : t.gpr .rbx = BitVec.ofNat 64 (j + 4 * i)
  r15 : t.gpr .r15 = off base (D + 704 * i)
  r13 : t.gpr .r13 = BitVec.ofNat 64 (10 - i)
  keep : KeepRegs (.rbx :: .r15 :: .r13 :: eR) s t
  syms : t.syms = s.syms
  unch : Unch base (eW ++ [(D, 704 * i)]) s.mem t.mem
  leaves : ∀ q < i, LeafAt xy B base t.mem (D + 704 * q) (j + 4 * q)

theorem eW_le : ∀ w ∈ eW, w.1 + w.2 ≤ 8192 := by decide

theorem leaves_ok {xy : Nat → Nat → Fin p × Fin p} {B j D : Nat} {s : State} (hT : Far24 base T 202752)
    (hj : j + 40 ≤ 88) (hD : 8192 ≤ D) (hD' : D + 7040 ≤ 24576)
    (h0 : LoopI (base := base) (T := T) xy B j D s 0 s) :
    WP isa leaves.inlineAll s (LoopI (base := base) (T := T) xy B j D s 10) := by
  rw [leaves_eq]
  refine WP.loop (M := isa) (fun (m : Nat) (u : State) => ∃ i, m = 10 - i ∧ i < 10 ∧ LoopI (base := base) (T := T) xy B j D s i u) ?_ 10 s
    ⟨0, rfl, by decide, h0⟩
  rintro m u ⟨i, rfl, hi, hu⟩
  refine WP.seq_iff.2 (WP.mono (leaf_ok hT hu.cr hu.ent hu.scr (by omega) hu.rbx hu.r15 (by omega) (by omega))
    fun a ha => ?_)
  have sa := ha.syms
  have hr15 : a.gpr .r15 = off base (D + 704 * i) := by rw [ha.keep.gpr _ (by decide), hu.r15]
  have hr13 : a.gpr .r13 = BitVec.ofNat 64 (9 - i + 1) := by
    rw [ha.keep.gpr _ (by decide), hu.r13, show 10 - i = 9 - i + 1 by omega]
  refine WP.mono_syms (adv_ok a hr15 hr13 (by omega)) fun b ⟨⟨b15, b13, bz, bm⟩, kb⟩ sb => ?_
  have ev : isa.eval .ne b = some (!decide (9 - i = 0)) := by
    show b.zf.map (!·) = _
    rw [bz]; rfl
  have nb : ∀ r ∈ [Reg.rbx, Reg.rdi, Reg.r10], r ∉ [Reg.r15, Reg.r13] := by decide
  have Ub : Unch base (eW ++ [(D + 704 * i, 704)]) u.mem b.mem := by rw [bm]; exact ha.unch
  have I' : LoopI (base := base) (T := T) xy B j D s (i + 1) b := by
    refine ⟨?_, ?_, ha.scr.of_keepRegs kb (by decide), ?_, ?_, ?_, ?_, sb.trans (sa.trans hu.syms), ?_, ?_⟩
    · exact ha.cr.next kb (by decide) (W := []) (by rw [bm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw)
    · exact ⟨HTab.next24 ha.ent.tab hT kb (W := []) (by rw [bm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw) sb,
        by rw [bm]; exact ha.ent.dg⟩
    · rw [kb.gpr _ (by decide), ha.rbx, show j + 4 * (i + 1) = j + 4 * i + 4 by omega]
    · rw [b15, show D + 704 * (i + 1) = D + 704 * i + 704 by omega]
    · rw [b13, show 10 - (i + 1) = 9 - i by omega]
    · refine ⟨fun r hr => ?_, kb.rd.trans (ha.keep.rd.trans hu.keep.rd), kb.wr.trans (ha.keep.wr.trans hu.keep.wr)⟩
      simp only [List.mem_cons, not_or] at hr
      rw [kb.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.2.1, hr.2.2.1⟩),
        ha.keep.gpr r (by simp only [List.mem_cons, not_or]; exact ⟨hr.1, hr.2.2.2⟩),
        hu.keep.gpr r (by simp only [List.mem_cons, not_or]; exact hr)]
    · refine (hu.unch.trans Ub).cover fun w hw => ?_
      rcases List.mem_append.1 hw with hw | hw
      · rcases List.mem_append.1 hw with hw | hw
        · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
        · rw [List.mem_singleton.1 hw]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_refl _, by dsimp only; omega⟩
      · rcases List.mem_append.1 hw with hw | hw
        · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
        · rw [List.mem_singleton.1 hw]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by dsimp only; omega, by dsimp only; omega⟩
    · intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · refine (hu.leaves q hq).unch Ub (fun w hw => ?_) (by omega)
        rcases List.mem_append.1 hw with hw | hw
        · have := eW_le w hw; omega
        · rw [List.mem_singleton.1 hw]; dsimp only; omega
      · rw [bm]; exact ha.leafAt
  by_cases e : 9 - i = 0
  · left
    have : i + 1 = 10 := by omega
    rw [ev, e]
    exact ⟨rfl, this ▸ I'⟩
  · right
    rw [ev]
    exact ⟨by simp [e], 10 - (i + 1), by omega, i + 1, rfl, by omega, I'⟩

end Loop

end VG.Proof.Fe48.X86_64.P521.HComb
