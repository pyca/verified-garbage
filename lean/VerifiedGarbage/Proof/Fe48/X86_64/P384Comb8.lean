module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombStep
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb8
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
public import VerifiedGarbage.Proof.P384.HComb64
import VerifiedGarbage.Proof.Weierstrass.TCombCols
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.P384.HComb
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.P384.Order


/-! # P-384 on x86-64 with AVX512_IFMA: the comb's scalar, tables and conversion

What `P384HalfComb.lean` needs around the comb's steps: the scalar's words, the tables of `VG_P384_HCOMB64` in memory
(`Tab8`, `tab_ok`), and the conversion of the result to `R` (`toR8_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Comb8

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384.Comb8
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Spec.P384 (p)

variable {base : Addr}

/-! ## The set-up -/

theorem c0_lt : P384.HComb.c0 < 2 ^ (64 * 6) := by decide +kernel
theorem pow_c : 2 * 2 ^ (64 * 6) ≤ 2 ^ (64 * (6 + 1)) := by decide +kernel
theorem c0_lt7 : P384.HComb.c0 < 2 ^ (64 * (6 + 1)) := by decide +kernel
theorem k_c0 {w : Nat} (hw : w < 2 ^ (64 * 6)) : w + P384.HComb.c0 < 2 ^ (64 * (6 + 1)) := by
  have h1 := c0_lt
  have h2 := pow_c
  generalize 2 ^ (64 * 6) = P at *
  generalize 2 ^ (64 * (6 + 1)) = Q at *
  omega

/-- Words from a number. -/
theorem words_of {m : Mem} {o n x : Nat} (h : wordsVal m base o n = x) {i : Nat} (hi : i < n) :
    Mont.word m base (o + 8 * i) = BitVec.ofNat 64 (x / 2 ^ (64 * i) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := o) hi, h, BitVec.toNat_ofNat, Nat.mod_mod]

/-! ## The tables -/

theorem words_len : words.length = 6144 := by decide +kernel

theorem wordOf_wd (v w : Nat) : Impl.Weierstrass.wordOf v w = P384.CombSel.wd v w := by
  apply BitVec.eq_of_toNat_eq
  rw [Impl.Weierstrass.wordOf, P384.CombSel.wd, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_mod]

/-- `VG_P384_HCOMB64` in memory, readable and apart from the working space. -/
structure Tab8 (base T : Addr) (s : State) : Prop where
  sym : s.syms "VG_P384_HCOMB64" = T
  mem : TblMem s T words
  far : ∀ i < words.length, ∀ b < 8, 6784 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

theorem tab_ok (hL : Law Spec.P384.curve) {m : Mem} {T : Addr}
    (h : ∀ i < words.length, m.readW (T + BitVec.ofNat 64 (8 * i)) 64 = words.getD i 0) :
    P384.CombSel.TabOk m T (combAt Impl.P384.hcomb64) := by
  have hok := VG.Proof.P384.hcomb64Ok hL
  have hw : ∀ c < 16, ∀ e < 32, ∀ k < 12, m.readW (T + BitVec.ofNat 64 (3072 * c + (256 * k + 8 * e))) 64 =
      Impl.Weierstrass.wordOf (if k < 6 then (combAt Impl.P384.hcomb64 c e).1 else (combAt Impl.P384.hcomb64 c e).2) (k % 6) :=
    fun c hc e he k hk => by
      have := h (c * (2 * 6 * 32) + (k * 32 + e)) (by rw [words_len]; omega)
      rw [show words = Impl.Weierstrass.tcombWordsCols 6 Impl.P384.hcomb64 from rfl,
        tcombWordsCols_getD (n := 6) (H := 32) hok.len (fun c hc => hok.lenH c hc) hc (by omega) he] at this
      rw [← this]
      exact congrArg (fun x => m.readW (T + BitVec.ofNat 64 x) 64) (by omega)
  intro c hc e he i hi
  constructor
  · have := hw c hc e he i (by omega)
    rw [wordOf_wd, Nat.mod_eq_of_lt hi] at this
    simp only [hi, ↓reduceIte] at this
    rw [show 3072 * c + (256 * i + 8 * e) = 3072 * c + (256 * i + 8 * e) from rfl, this]
  · have := hw c hc e he (6 + i) (by omega)
    rw [wordOf_wd, show (6 + i) % 6 = i by omega] at this
    simp only [show ¬ 6 + i < 6 by omega, ↓reduceIte] at this
    exact this

theorem tab_lt (hL : Law Spec.P384.curve) : ∀ c < 16, ∀ e < 32, (combAt Impl.P384.hcomb64 c e).1 < p ∧
    (combAt Impl.P384.hcomb64 c e).2 < p := fun c hc e he => by
  have hok := VG.Proof.P384.hcomb64Ok hL
  have := hok.lt c hc e (show e < 32 from he)
  rw [show Spec.P384.curve.p = p by unfold Spec.P384.curve; rfl] at this
  exact this

/-! ## The conversion -/

section
open VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.Comb
open VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.Fe48.X86_64.P384.Comb
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)
open VG.Impl.Mont

theorem ops3 (E : Nat → Fin p) : runOps [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880] E 736 = E 736 * E 880 ∧
    runOps [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880] E 784 = E 784 * E 880 ∧
    runOps [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880] E 832 = E 832 * E 880 :=
  ⟨rfl, rfl, rfl⟩

theorem toR8_ok {M : Mod} (h : MP M) {s : State} (hc : CR base s 6784) (hM : ModOkW M 6784 p s.mem base) {K : List Ent}
    (hK : 4 ≤ K.length ∧ ∀ i < 4, (K.getD i .zero).b = 0 ∧ (K.getD i .zero).k = i ∧ (K.getD i .zero).u ≤ 41)
    {x : Nat → Fin p} (hH : Holds 0 8 s K x) :
    WP isa (Comb8.toR M).inline s fun t => Fr base 6784 P384.Comb.oW s t ∧ ModOkW M 6784 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      tm base t.mem 736 = x 0 ∧ tm base t.mem 784 = x 1 ∧ tm base t.mem 832 = x 2 := by
  have e0 : (Comb8.toR M).inline = Code.seq (.block ((carI ++ save Impl.Fe48.X86_64.ST) ++ (vzOut ++
      (pack M 0 736 ++ (pack M 1 784 ++ (pack M 2 832 ++ Impl.Weierstrass.X86_64.setConst 6 880 (2 ^ 768 % Spec.P384.p)))))))
      (fprogB M [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880]).inline := by
    simp only [Comb8.toR, Code.inline, List.append_assoc]; rfl
  have hn := hc.scr.nowrap
  have hp0 : 0 < p := by decide +kernel
  have Cs : Ctx P384.par s := (P384.ctx0_ok hc.scr (by decide) hc.r10 hc.kok).zs (by decide) (by decide)
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (P384.ln_ok Cs hc.scr.rdi hK hH) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base 6784 P384.Comb.oW s a := (Fr.refl hc.scr).vs va (by simp [P384.Comb.oW, P384.xz])
  rw [WP.block_append_iff]
  refine WP.mono (vzOut_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by decide) bm
  rw [← bm] at ha
  rw [WP.block_append_iff]
  refine WP.mono (lane_ok h Fb hM (l := 0) (o := 736) (by decide) (by decide) (ha 0 (by decide)).1) fun c ⟨c1, Fc, Uc⟩ => ?_
  rw [WP.block_append_iff]
  have lc (l : Nat) (hl : l < 4) : ln base c.mem l = ln base b.mem l := ln_eq Uc (by decide) hl
  refine WP.mono (lane_ok h Fc hM (l := 1) (o := 784) (by decide) (by decide) (by rw [lc 1 (by decide)]; exact (ha 1 (by decide)).1))
    fun d ⟨d1, Fd, Ud⟩ => ?_
  rw [lc 1 (by decide)] at d1
  rw [WP.block_append_iff]
  have ld (l : Nat) (hl : l < 4) : ln base d.mem l = ln base b.mem l :=
    (ln_eq Ud (by decide) hl).trans (lc l hl)
  refine WP.mono (lane_ok h Fd hM (l := 2) (o := 832) (by decide) (by decide) (by rw [ld 2 (by decide)]; exact (ha 2 (by decide)).1))
    fun e ⟨e1, Fe, Ue⟩ => ?_
  rw [ld 2 (by decide)] at e1
  obtain ⟨c2, hc2, hl2, hm2⟩ := r2
  refine WP.mono (setConst_ok Fe.scr (n := 6) (o := 880) (x := 2 ^ 768 % Spec.P384.p) (by decide) (by decide +kernel))
    fun f ⟨f1, kf, Of⟩ => ?_
  rw [← hc2] at f1
  have Uf := Of.unch
  have Ff := Fe.next kf (by decide) Uf (by decide)
  have g0 := ((Ud.trans (Ue.trans Uf)).wordsVal (d := 736) (k := 6) (by decide) (by omega)).trans c1
  have g1 := ((Ue.trans Uf).wordsVal (d := 784) (k := 6) (by decide) (by omega)).trans d1
  have g2 := (Uf.wordsVal (d := 832) (k := 6) (by decide) (by omega)).trans e1
  have hM' := hM.unch Ff.unch (by rw [h.n, h.mo]; decide) hn
  have lt (a : Nat) : a % p < p := Nat.mod_lt _ hp0
  refine WP.mono (fprogB_ok (slots6 h) (by rw [h.n]; exact unitR) [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880]
    (V := [736, 784, 832, 880]) (E := tm base f.mem)
    ⟨Ff.scr, hM', fun _ hx => hx, by
      rw [h.n]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [g0, g1, g2, f1]
      exact ⟨lt _, lt _, lt _, hl2⟩, by rw [h.n]; exact fun _ _ => rfl⟩ (by decide) (by decide)) fun t ⟨k, I⟩ => ?_
  have kr : KeepRegs (clob 6) f t := by rw [← h.n]; exact ⟨k.gpr, k.rd, k.wr⟩
  have hU := k.unch
  rw [h.n, h.tmp] at hU
  have Ft := Ff.next kr (by decide) hU (by decide)
  have V (a : Nat) (ha : a ∈ [736, 784, 832]) := And.intro (I.lt a (by revert a; decide)) (I.val a (by revert a; decide))
  rw [h.n] at V
  have o (l : Nat) : Fin.ofNat p (l % p) = Fin.ofNat p l := ofNat_mod l
  refine ⟨Ft, I.mod, fun a ha => (V a ha).1, (V 736 (by decide)).2.trans ((ops3 _).1.trans ?_),
    (V 784 (by decide)).2.trans ((ops3 _).2.1.trans ?_), (V 832 (by decide)).2.trans ((ops3 _).2.2.trans ?_)⟩
  · unfold tm; rw [g0, f1, hm2, o, (ha 0 (by decide)).2]
  · unfold tm; rw [g1, f1, hm2, o, (ha 1 (by decide)).2]
  · unfold tm; rw [g2, f1, hm2, o, (ha 2 (by decide)).2]

end

/-! ## `[k]G` -/

attribute [local irreducible] VG.Spec.P384.p

section
open VG.Proof.Fe48.X86_64.P384.Comb (MP CR tm)
open Spec.Weierstrass

/-- What the comb writes. -/
def fW8 : List (Nat × Nat) := [(736, 192), (1088, 5696)]

theorem c0_eq : P384.HComb.c0 = (2 ^ 384 - 1 - Spec.P384.curve.n) / 2 := by unfold P384.HComb.c0; rfl

theorem half8 (hL : Law Spec.P384.curve) : Weierstrass.Terms.Half Spec.P384.curve (ptN Spec.P384.curve VG.Proof.P384.hcomb64P) :=
  ⟨hL, (VG.Proof.P384.hcomb64Ok hL).onP, (VG.Proof.P384.hcomb64Ok hL).dbl, VG.Proof.P384.mul_n_of hL, by decide,
    VG.Proof.P384.n_cop, by decide +kernel⟩

end

end VG.Proof.Fe48.X86_64.P384.Comb8
