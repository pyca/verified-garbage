module

public import VerifiedGarbage.Impl.MlDsa.X86.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Base
public import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlDsa.X86.Sign.Params
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
import VerifiedGarbage.Proof.Rc2.PairMem
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlKem.X86.TopKem
import VerifiedGarbage.Proof.MlDsa.Sign.Setup
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ML-DSA on x86 (32-bit): preparing keys

`vg_mldsa*_prepare_verifying_key_matrix` and `vg_mldsa*_prepare_signing_key_matrix`
(`Impl/MlDsa/X86/PreparedKey.lean`), proven as the other top-level functions
on x86, in a layout of their own (`YL`: the key read; `prepared` and
`scratch` written; 96 bytes of stack), with runs related by the pointers and
`ρ` (`lkP`). `Core` is what holds between the pieces: the key copied, and the
polynomials so far, each before the next one to write (`N`); the flag in
`scratch` is that of the entries of `Â` so far (`J`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.PreparedKey

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.PreparedKey
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.X86.KeyGen (setArgs callP callPR seqR)
open VG.Impl.MlDsa.X86.Verify (Prims oACC oSB oSS accAnd)
open VG.Impl.MlDsa.X86.Sign (st32)
open VG.Proof.MlDsa.X86.Verify (PrimsOk)
open VG.Proof.MlDsa.X86.Sign (Lay.sep_iff)
open VG.Proof.MlDsa (PolyIs)
open VG.Proof.MlDsa.Prepare
open VG.Proof.MlDsa.Verify (vRho aSeed)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- 1 if `P`, and otherwise 0. -/
def bit (P : Prop) [Decidable P] : BitVec 32 := if P then 1 else 0

theorem bit_and {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ∧ Q ↔ R) : bit P &&& bit Q = bit R := by
  unfold bit
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (h.mp ⟨hP, hQ⟩)]; rfl
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right fun r => hQ (h.mpr r).2]; rfl
  · rw [ite_eq_right hP, ite_eq_right fun r => hP (h.mpr r).1]; exact BitVec.zero_and
  · rw [ite_eq_right hP, ite_eq_right fun r => hP (h.mpr r).1]; exact BitVec.zero_and

/-- What the proof needs of the primitives: that they are correct and constant time, and when the
sampler succeeds. -/
structure PrepOk (P : Prims) : Prop extends PrimsOk P where
  rej : Callee P.rejNtt fun stk => rejKR (fun B r => r = bit (Full B)) stk

/-- A layout: the key, of `kl` bytes, read; and `prepared`, of `pl`, and `scratch`, of `sl`, written. -/
def YL (kl pl sl : Nat) : Lay := ⟨[(kl, false), (pl, true), (sl, true)], 2, 96⟩

/-! ## The contracts' preconditions -/

section
variable {kl pl sl : Nat}

theorem yp_n : (YL kl pl sl).n = 3 := rfl

theorem paddr0 (s₀ : State) (i l : Nat) : Buf.addr s₀ ⟨i, 0, l⟩ = (arg s₀ i).setWidth 64 := by
  simp only [Buf.addr, Buf.ptr, BitVec.add_zero]

/-- The layout, from a 3-argument contract's precondition. -/
theorem tpre_of {s₀ : State} (h1 : 96 ≤ (s₀.gpr .esp).toNat)
    (h2 : (s₀.gpr .esp).toNat + 4 + 12 ≤ 2 ^ 32)
    (h3 : s₀.rd = [⟨(arg s₀ 0).setWidth 64, kl⟩])
    (h4 : s₀.wr = [⟨(arg s₀ 1).setWidth 64, pl⟩, ⟨(arg s₀ 2).setWidth 64, sl⟩, ⟨argAddr s₀ 0, 12⟩])
    (d01 : (⟨(arg s₀ 0).setWidth 64, kl⟩ : Region).Disjoint ⟨(arg s₀ 1).setWidth 64, pl⟩)
    (d02 : (⟨(arg s₀ 0).setWidth 64, kl⟩ : Region).Disjoint ⟨(arg s₀ 2).setWidth 64, sl⟩)
    (d0g : (⟨(arg s₀ 0).setWidth 64, kl⟩ : Region).Disjoint ⟨argAddr s₀ 0, 12⟩)
    (d12 : (⟨(arg s₀ 1).setWidth 64, pl⟩ : Region).Disjoint ⟨(arg s₀ 2).setWidth 64, sl⟩)
    (d1g : (⟨(arg s₀ 1).setWidth 64, pl⟩ : Region).Disjoint ⟨argAddr s₀ 0, 12⟩)
    (d2g : (⟨(arg s₀ 2).setWidth 64, sl⟩ : Region).Disjoint ⟨argAddr s₀ 0, 12⟩)
    (r0 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 0).setWidth 64, kl⟩)
    (r1 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 1).setWidth 64, pl⟩)
    (r2 : (⟨(s₀.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨(arg s₀ 2).setWidth 64, sl⟩)
    (s0 : (below (E0 s₀) 96).Disjoint ⟨(arg s₀ 0).setWidth 64, kl⟩)
    (s1 : (below (E0 s₀) 96).Disjoint ⟨(arg s₀ 1).setWidth 64, pl⟩)
    (s2 : (below (E0 s₀) 96).Disjoint ⟨(arg s₀ 2).setWidth 64, sl⟩)
    (sg : (below (E0 s₀) 96).Disjoint ⟨argAddr s₀ 0, 12⟩)
    (f0 : (arg s₀ 0).toNat + kl ≤ 2 ^ 32) (f1 : (arg s₀ 1).toNat + pl ≤ 2 ^ 32)
    (f2 : (arg s₀ 2).toNat + sl ≤ 2 ^ 32) :
    TPre (YL kl pl sl) s₀ := by
  have c3 : ∀ i, i < (YL kl pl sl).n → i = 0 ∨ i = 1 ∨ i = 2 := fun i hi => by rw [yp_n] at hi; omega_using [hi]
  refine ⟨h1, by show 16 ≤ 96; decide, by rw [yp_n]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sg, ?_, by show 2 < 3; decide⟩
  · intro i hi hw
    rw [h3]
    rcases c3 i hi with rfl | rfl | rfl
    · simp [argR, Lay.alen, YL]
    all_goals simp [YL, Lay.awr] at hw
  · intro i hi hw
    rw [h4]
    rcases c3 i hi with rfl | rfl | rfl
    · simp [YL, Lay.awr] at hw
    · simp [argR, Lay.alen, YL]
    · simp [argR, Lay.alen, YL]
  · rw [h4]; simp [gR, Lay.n, YL]
  · intro i hi j hj hne hw
    rcases c3 i hi with rfl | rfl | rfl <;> rcases c3 j hj with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | skip
    all_goals simp only [argR, YL, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [d01, d02, d01.symm, d12, d02.symm, d12.symm]
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;>
      simp only [argR, gR, YL, Lay.alen, Lay.n, List.getD_cons_zero, List.getD_cons_succ, List.length_cons,
        List.length_nil]
    · exact d0g.symm
    · exact d1g.symm
    · exact d2g.symm
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;> simp only [argR, YL, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [r0, r1, r2]
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;> simp only [argR, YL, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [s0, s1, s2]
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;> simp only [YL, Lay.alen, List.getD_cons_zero, List.getD_cons_succ]
    exacts [f0, f1, f2]

end

/-- What the proof uses of a parameter set and a kind of key. -/
structure PF (p : Params) (k : KeyKind) : Prop where
  l : 4 ≤ p.ℓ
  h4 : 4 * (k.len p / 4) = k.len p
  kl : 32 ≤ k.len p ∧ k.len p / 4 < 2 ^ 30
  scr : 8192 ≤ prepareScratchWords * 8
  pk : p.pkLen = 32 + 320 * p.k
  sk : t0Off p p.k ≤ p.skLen

theorem PF.of {p : Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) : PF p k := by
  rcases h with rfl | rfl | rfl <;> cases k <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

section
variable (p : Params) (k : KeyKind)

/-- The layout. -/
abbrev YP : Lay := YL (k.len p) (keyB p k) (prepareScratchWords * 8)

/-- The key on entry. -/
abbrev keyOf (s₀ : State) : List Byte := bytesAt s₀.mem (Buf.addr s₀ ⟨0, 0, k.len p⟩) (k.len p)

/-- `ρ`. -/
def lkP (s₀ : State) : List Byte := vRho (keyOf p k s₀)

/-- The pieces. -/
abbrev PP := Piece (TPre (YP p k)) (TPub (YP p k) (lkP p k))

/-- Between the pieces: the key copied, the first `t` polynomials of the key and `e` entries of `Â`,
all in slots before `N`. -/
structure Core (N e t : Nat) (s₀ s : State) : Prop where
  ctx : Ctx (YP p k) s₀ s
  enc : bytesAt s.mem (Buf.addr s₀ ⟨1, 0, k.len p⟩) (k.len p) = keyOf p k s₀
  seed : bytesAt s.mem (Buf.addr s₀ (sP oSB 32)) 32 = vRho (keyOf p k s₀)
  hi : s.mem.readW (Buf.addr s₀ (sP (oACC + 4) 4)) 32 = 0
  polys : ∀ r < t, r < p.k ∧ (p.ℓ + 1) * r < N ∧
    PolyIs s.mem (Buf.addr s₀ (slot p k ((p.ℓ + 1) * r))) (keyPoly p k (keyOf p k s₀) r)
  mats : ∀ r < p.k, ∀ c < p.ℓ, p.ℓ * r + c < e → (p.ℓ + 1) * r + (c + 1) < N ∧
    (AllF p (keyOf p k s₀) e → PolyIs s.mem (Buf.addr s₀ (slot p k ((p.ℓ + 1) * r + (c + 1))))
      (ent (aSeed (keyOf p k s₀) r c)))

/-- The flag, in `scratch`. -/
abbrev accP (s₀ s : State) : BitVec 32 := s.mem.readW (Buf.addr s₀ (sP oACC 4)) 32

/-- `Core`, and the flag. -/
def J (N e t : Nat) (s₀ s : State) : Prop :=
  Core p k N e t s₀ s ∧ accP s₀ s = bit (AllF p (keyOf p k s₀) e)

/-- A buffer that the pieces write with slots before `N` in use. -/
def Safe (N : Nat) (b : Buf) : Prop :=
  (YP p k).ok b = true ∧ ((b.arg = 1 ∧ matrixKeyRows (k.len p) + 1024 * N ≤ b.off) ∨ (b.arg = 2 ∧ oSB + 32 ≤ b.off) ∨
    b = sP oACC 4)

end

theorem keyB_pos (p : Params) (k : KeyKind) : 0 < keyB p k :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (MatrixKey.len_le p (k.len p))

section
variable {p : Params} {k : KeyKind} (F : PF p k)
include F

omit F in
theorem okK {o l : Nat} (hl : 0 < l) (h : o + l ≤ k.len p) : (YP p k).ok ⟨0, o, l⟩ = true :=
  Lay.ok_iff.mpr ⟨by show 0 < 3; decide, hl, h⟩

omit F in
theorem okP {o l : Nat} (hl : 0 < l) (h : o + l ≤ keyB p k) : (YP p k).okW ⟨1, o, l⟩ = true :=
  Lay.okW_iff.mpr ⟨Lay.ok_iff.mpr ⟨by show 1 < 3; decide, hl, h⟩, rfl⟩

theorem okS {o l : Nat} (hl : 0 < l) (h : o + l ≤ 8192) : (YP p k).okW (sP o l) = true :=
  Lay.okW_iff.mpr ⟨Lay.ok_iff.mpr ⟨by show 2 < 3; decide, hl, Nat.le_trans h F.scr⟩, rfl⟩

theorem okE : (YP p k).okW ⟨1, 0, k.len p⟩ = true :=
  okP (by have := F.kl; omega_using [this]) (Nat.le_trans (by omega_using []) (MatrixKey.len_le p (k.len p)))

omit F in
theorem okJ {r c : Nat} (hr : r < p.k) (hc : c ≤ p.ℓ) : (YP p k).okW (slot p k ((p.ℓ + 1) * r + c)) = true :=
  okP (by decide) (MatrixKey.poly_le p (k.len p) hr (Nat.lt_succ_of_le hc))

omit F in
theorem okJ0 {r : Nat} (hr : r < p.k) : (YP p k).okW (slot p k ((p.ℓ + 1) * r)) = true := okJ hr (c := 0) (Nat.zero_le _)

omit F in
/-- A buffer apart from those the pieces write. -/
theorem apart_of {N : Nat} {b : Buf} {bs : List Buf} (hb : (YP p k).ok b = true) (hs : ∀ c ∈ bs, Safe p k N c)
    (h : (b.arg = 1 ∧ b.off + b.len ≤ matrixKeyRows (k.len p) + 1024 * N) ∨
      (b.arg = 2 ∧ (b.off + b.len ≤ oSB + 32 ∧ oACC + 4 ≤ b.off))) :
    (YP p k).apart b bs = true := by
  simp only [Lay.apart, Bool.and_eq_true, List.all_eq_true]
  refine ⟨hb, fun c hc => ⟨(hs c hc).1, Lay.sep_iff.mpr ?_⟩⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases (hs c hc).2 with ⟨g1, g2⟩ | ⟨g1, g2⟩ | rfl
  · exact .inl ⟨h1.trans g1.symm, .inl (Nat.le_trans h2 g2)⟩
  · exact .inr ⟨by rw [h1, g1]; decide, .inl (by rw [h1]; rfl)⟩
  · exact .inr ⟨by rw [h1]; decide, .inl (by rw [h1]; rfl)⟩
  · exact .inr ⟨by rw [h1, g1]; decide, .inl (by rw [h1]; rfl)⟩
  · exact .inl ⟨h1.trans g1.symm, .inl (Nat.le_trans h2 g2)⟩
  · exact .inl ⟨h1, .inr h3⟩

theorem Core.keep {N N' M e t : Nat} {s₀ s s' : State} (h : Core p k N e t s₀ s) (hp : TPre (YP p k) s₀) {bs : List Buf}
    (hs : ∀ c ∈ bs, Safe p k N c) (h' : Ctx (YP p k) s₀ s') (fr : Frame (FR s₀ bs M) s.mem s'.mem) (hN : N ≤ N')
    (st : M + 16 ≤ 96 := by decide) :
    Core p k N' e t s₀ s' := by
  have hrows := MatrixKey.rows_ge (k.len p)
  have sl : ∀ {j : Nat}, j < N → matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ matrixKeyRows (k.len p) + 1024 * N :=
    fun hj => by omega_using [hj]
  refine ⟨h', ?_, ?_, ?_, fun r hr => ?_, fun r hr c hc he => ?_⟩
  · rw [keepBytes hp st (b := ⟨1, 0, k.len p⟩) (apart_of (Lay.okW_iff.mp (okE F)).1 hs
      (.inl ⟨rfl, by show 0 + k.len p ≤ _; omega_using [hrows]⟩)) fr]
    exact h.enc
  · rw [keepBytes hp st (b := sP oSB 32) (apart_of (Lay.okW_iff.mp (okS F (by decide) (by decide))).1 hs
      (.inr ⟨rfl, Nat.le_refl _, by show 904 ≤ 1152; decide⟩)) fr]
    exact h.seed
  · rw [keepW hp st (apart_of (b := sP (oACC + 4) 4) (Lay.okW_iff.mp (okS F (by decide) (by decide))).1 hs
      (.inr ⟨rfl, by show 908 ≤ 1184; decide, Nat.le_refl _⟩)) fr]
    exact h.hi
  · obtain ⟨h1, h2, h3⟩ := h.polys r hr
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hN, keepPolyD hp st (apart_of (Lay.okW_iff.mp (okJ0 h1)).1 hs (.inl ⟨rfl, sl h2⟩)) fr h3⟩
  · obtain ⟨h2, h3⟩ := h.mats r hr c hc he
    exact ⟨Nat.lt_of_lt_of_le h2 hN, fun ha => keepPolyD hp st
      (apart_of (Lay.okW_iff.mp (okJ hr hc)).1 hs (.inl ⟨rfl, sl h2⟩)) fr (h3 ha)⟩

/-- A piece that does not write the flag keeps it. -/
theorem acc_keepP {s₀ : State} (hp : TPre (YP p k) s₀) {bs : List Buf} {M : Nat} {s s' : State}
    (hs : ∀ c ∈ bs, (YP p k).ok c = true ∧ (c.arg = 1 ∨ c.arg = 2 ∧ oACC + 4 ≤ c.off))
    (fr : Frame (FR s₀ bs M) s.mem s'.mem) (st : M + 16 ≤ 96 := by decide) : accP s₀ s' = accP s₀ s := by
  refine keepW hp st ?_ fr
  simp only [Lay.apart, Bool.and_eq_true, List.all_eq_true]
  refine ⟨(Lay.okW_iff.mp (okS F (by decide) (by decide))).1, fun c hc => ⟨(hs c hc).1, Lay.sep_iff.mpr ?_⟩⟩
  rcases (hs c hc).2 with h | ⟨h, h'⟩
  · exact .inr ⟨by rw [h]; decide, .inl rfl⟩
  · exact .inl ⟨h.symm, .inl h'⟩

omit F in
/-- The bytes of the key at `o`, from the start. -/
theorem key_slice {s₀ s : State} (hp : TPre (YP p k) s₀) (h : Ctx (YP p k) s₀ s) {o l : Nat} (hl : 0 < l)
    (hol : o + l ≤ k.len p) : bytesAt s.mem (Buf.addr s₀ ⟨0, o, l⟩) l = ((keyOf p k s₀).drop o).take l := by
  have e := bytes_sub hp s₀.mem (a := 0) (o := 0) (k := o) (c := l) (L := k.len p) hol
    (okK (by omega_using [hl, hol]) (by omega_using [])) (by rw [Nat.zero_add]; exact okK hl hol)
  rw [Nat.zero_add] at e
  rw [h.roBytes hp (okK hl hol) rfl]
  exact e

/-! ## The start -/

theorem start_piece : PP p k (fun s₀ s => s = P0 s₀) (J p k 0 0 0) (start p k) := by
  have hkl := F.kl
  have hrows := MatrixKey.len_le p (k.len p)
  have h4 := F.h4
  unfold start
  refine (ldsc_piece (Y := YP p k) (ht := .block []) (by kernel_rfl)).seq ?_
  refine Piece.seq (B := fun s₀ s => Ctx (YP p k) s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ ⟨1, 0, k.len p⟩) (k.len p) = keyOf p k s₀)
    (copyW_piece (Y := YP p k) 0 0 1 0 (k.len p / 4) (by omega_using [hkl]) hkl.2
      (by rw [h4]; simp only [Bool.and_eq_true]
          exact ⟨⟨okK (o := 0) (l := k.len p) (by omega_using [hkl]) (by omega_using []), okE F⟩,
            Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
      (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h)
      fun s₀ s s' hp h h' fr hb => ⟨h', by
        rw [h4] at hb
        exact hb.trans (h.roBytes hp (okK (o := 0) (l := k.len p) (by omega_using [hkl]) (by omega_using [])) rfl)⟩) ?_
  have sepK : ∀ {o l : Nat}, 0 < l → o + l ≤ 8192 → (YP p k).apart ⟨1, 0, k.len p⟩ [sP o l] = true := fun h1 h2 => by
    simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨(Lay.okW_iff.mp (okE F)).1, (Lay.okW_iff.mp (okS F h1 h2)).1, Lay.sep_iff.mpr (.inr ⟨by simp, .inl rfl⟩)⟩
  have sepS : ∀ {o l o' l' : Nat}, 0 < l → o + l ≤ 8192 → 0 < l' → o' + l' ≤ 8192 → o + l ≤ o' ∨ o' + l' ≤ o →
      (YP p k).apart (sP o l) [sP o' l'] = true := fun h1 h2 h3 h4 h5 => by
    simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨(Lay.okW_iff.mp (okS F h1 h2)).1, (Lay.okW_iff.mp (okS F h3 h4)).1, Lay.sep_iff.mpr (.inl ⟨rfl, h5⟩)⟩
  have st : 0 + 16 ≤ (YP p k).stk := by show 16 ≤ 96; decide
  refine Piece.seq (B := fun s₀ s => (Ctx (YP p k) s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ ⟨1, 0, k.len p⟩) (k.len p) = keyOf p k s₀) ∧
      bytesAt s.mem (Buf.addr s₀ (sP oSB 32)) 32 = vRho (keyOf p k s₀))
    (copyW_piece (Y := YP p k) 0 0 2 oSB 8 (by decide) (by decide)
      (by simp only [Bool.and_eq_true]
          exact ⟨⟨okK (by decide) hkl.1, okS F (by decide) (by decide)⟩, Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
      (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h.1)
      fun s₀ s s' hp h h' fr hb => ⟨⟨h', (keepBytes hp st (sepK (by decide) (by decide)) (fr1 fr)).trans h.2⟩, hb.trans
        ((key_slice hp h.1 (o := 0) (l := 32) (by decide) hkl.1).trans (by rw [List.drop_zero]; rfl))⟩) ?_
  refine Piece.seq (B := fun s₀ s => ((Ctx (YP p k) s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ ⟨1, 0, k.len p⟩) (k.len p) = keyOf p k s₀) ∧
      bytesAt s.mem (Buf.addr s₀ (sP oSB 32)) 32 = vRho (keyOf p k s₀)) ∧ accP s₀ s = 1)
    (st32_piece (Y := YP p k) oACC 1 (okS F (by decide) (by decide)) (ht := .block []) (by kernel_rfl)
      (fun _ _ _ h => h.1.1) fun s₀ s s' hp h h' m => ?_)
    (st32_piece (Y := YP p k) (oACC + 4) 0 (okS F (by decide) (by decide)) (ht := .block []) (by kernel_rfl)
      (fun _ _ _ h => h.1.1.1) fun s₀ s s' hp h h' m => ?_)
  · have fr : Frame (FR s₀ [sP oACC 4] 0) s.mem s'.mem := by rw [m]; exact frW32 (Y := YP p k)
    exact ⟨⟨⟨h', (keepBytes hp st (sepK (by decide) (by decide)) fr).trans h.1.2⟩,
      (keepBytes hp st (b := sP oSB 32) (sepS (by decide) (by decide) (by decide) (by decide) (by decide)) fr).trans h.2⟩,
      by rw [accP, m]; exact Mem.readW_writeW_self32 _ _ _⟩
  · have fr : Frame (FR s₀ [sP (oACC + 4) 4] 0) s.mem s'.mem := by rw [m]; exact frW32 (Y := YP p k)
    exact ⟨{ ctx := h'
             enc := (keepBytes hp st (sepK (by decide) (by decide)) fr).trans h.1.1.2
             seed := (keepBytes hp st (b := sP oSB 32) (sepS (by decide) (by decide) (by decide) (by decide) (by decide)) fr).trans h.1.2
             hi := by rw [m]; exact Mem.readW_writeW_self32 _ _ _
             polys := fun _ h => absurd h (Nat.not_lt_zero _)
             mats := fun _ _ _ _ h => absurd h (Nat.not_lt_zero _) },
      ((keepW hp st (sepS (o := oACC) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide)) fr).trans h.2).trans
        (by rw [bit, ite_eq_left (allF_zero p _)])⟩

/-! ## The polynomial a row begins with -/

omit F in
theorem safe_slot {r c N : Nat} (hr : r < p.k) (hc : c ≤ p.ℓ) (hN : N ≤ (p.ℓ + 1) * r + c) :
    Safe p k N (slot p k ((p.ℓ + 1) * r + c)) :=
  ⟨(Lay.okW_iff.mp (okJ hr hc)).1, .inl ⟨rfl, Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _⟩⟩

theorem safe_ss {N l : Nat} (hl : 0 < l) (h : l ≤ 2048) : Safe p k N (sP oSS l) :=
  ⟨(Lay.okW_iff.mp (okS F hl (by simp only [oSS]; omega_using [h]))).1, .inr (.inl ⟨rfl, by show 1184 ≤ 4096; decide⟩)⟩

theorem unpack_piece {P : Prims} (hP : PrimsOk P) {r e : Nat} (hr : r < p.k) :
    PP p k (J p k ((p.ℓ + 1) * r) e r)
      (fun s₀ s => J p k ((p.ℓ + 1) * r) e r s₀ s ∧
        PolyIs s.mem (Buf.addr s₀ (slot p k ((p.ℓ + 1) * r))) (keyPoly0 p k (keyOf p k s₀) r)) (unpack P p k r) := by
  have sf : ∀ c ∈ [slot p k ((p.ℓ + 1) * r)], Safe p k ((p.ℓ + 1) * r) c := fun c hc => by
    rw [List.mem_singleton.mp hc]; exact safe_slot hr (Nat.zero_le _) (Nat.le_refl _)
  have keep : ∀ s₀ s s', TPre (YP p k) s₀ → J p k ((p.ℓ + 1) * r) e r s₀ s → Ctx (YP p k) s₀ s' →
      Frame (FR s₀ [slot p k ((p.ℓ + 1) * r)] 80) s.mem s'.mem → J p k ((p.ℓ + 1) * r) e r s₀ s' :=
    fun s₀ s s' hp h h' fr => ⟨h.1.keep F hp sf h' fr (Nat.le_refl _), (acc_keepP F hp (fun c hc => by
      rw [List.mem_singleton.mp hc]; exact ⟨(Lay.okW_iff.mp (okJ0 hr)).1, .inl rfl⟩) fr).trans h.2⟩
  cases k with
  | verifying =>
    have hv : 32 + 320 * r + 320 ≤ KeyKind.len p .verifying := by
      have := F.pk; show _ ≤ p.pkLen; omega_using [this, hr]
    exact Verify.t1_piece (Y := YP p .verifying) hP.unpackT1 0 (32 + 320 * r) 1 _
      (by simp only [Bool.and_eq_true]
          exact ⟨⟨okK (by decide) hv, okJ0 hr⟩, Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
      (Nat.le_refl _) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1.ctx)
      fun s₀ s s' hp h h' fr out => ⟨keep s₀ s s' hp h h' fr, by
        rw [key_slice hp h.1.ctx (by decide) hv] at out; exact out⟩
  | signing =>
    have hv : t0Off p r + 416 ≤ KeyKind.len p .signing := by
      have := F.sk; show _ ≤ p.skLen; simp only [t0Off] at this ⊢; omega_using [this, hr]
    exact Verify.bu_piece (Y := YP p .signing) hP.bitUnpack 0 (t0Off p r) 416 4095 4096 1 _ (by decide) (by decide)
      (by simp only [Bool.and_eq_true]
          exact ⟨⟨okK (by decide) hv, okJ0 hr⟩, Lay.sep_iff.mpr (.inr ⟨by simp, .inr rfl⟩)⟩)
      (Nat.le_refl _) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1.ctx)
      fun s₀ s s' hp h h' fr out => ⟨keep s₀ s s' hp h h' fr, by
        rw [key_slice hp h.1.ctx (by decide) hv] at out; exact out⟩

theorem ntt_piece {P : Prims} (hP : PrimsOk P) {r e : Nat} (hr : r < p.k) :
    PP p k (fun s₀ s => J p k ((p.ℓ + 1) * r) e r s₀ s ∧
        PolyIs s.mem (Buf.addr s₀ (slot p k ((p.ℓ + 1) * r))) (keyPoly0 p k (keyOf p k s₀) r))
      (J p k ((p.ℓ + 1) * r + 1) e (r + 1))
      (callP 2 "vg_mldsa_ntt" P.ntt [.buf (slot p k ((p.ℓ + 1) * r)), .buf (sP oSS 1024)]) := by
  refine inPlace_piece (Y := YP p k) hP.ntt 1 _ 2 oSS
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨okJ0 hr, okS F (by decide) (by decide)⟩, Lay.sep_iff.mpr (.inr ⟨by simp, .inl rfl⟩)⟩)
    (Nat.le_refl _) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ h => ⟨h.1.1.ctx, h.2.1⟩) fun s₀ s s' hp h h' fr out => ?_
  have hk := h.1.1.keep F hp (N' := (p.ℓ + 1) * r + 1) (fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [safe_slot hr (Nat.zero_le _) (Nat.le_refl _), safe_ss F (by decide) (by decide)]) h' fr (Nat.le_succ _)
  refine ⟨{ hk with polys := fun r' hr' => ?_ }, (acc_keepP F hp (fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨(Lay.okW_iff.mp (okJ0 hr)).1, .inl rfl⟩,
      ⟨(Lay.okW_iff.mp (okS F (by decide) (by decide))).1, .inr ⟨rfl, by decide⟩⟩]) fr).trans h.1.2⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hj | rfl
  · exact hk.polys r' hj
  · refine ⟨hr, Nat.lt_succ_self _, ?_⟩
    rw [h.2.2, keyPoly_eq] at out
    exact out

/-! ## An entry of `Â` -/

/-- With the bytes of the seed of entry `c` of row `r`. -/
abbrev JS (N e t r c : Nat) (s₀ s : State) : Prop :=
  J p k N e t s₀ s ∧ bytesAt s.mem (Buf.addr s₀ (sP oSB 34)) 34 = aSeed (keyOf p k s₀) r c

/-- With entry `c` of row `r` sampled, and the sampler's result. -/
abbrev JR (N e t r c : Nat) (s₀ s : State) : Prop :=
  J p k N e t s₀ s ∧ s.gpr .eax = bit (Full (aSeed (keyOf p k s₀) r c)) ∧ (Full (aSeed (keyOf p k s₀) r c) →
    PolyIs s.mem (Buf.addr s₀ (slot p k ((p.ℓ + 1) * r + (c + 1)))) (ent (aSeed (keyOf p k s₀) r c)))

theorem seed_piece {r c : Nat} :
    PP p k (J p k ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (r + 1)) (JS (p := p) (k := k) ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (r + 1) r c)
      (.seq (.block (st8 (oSB + 32) c)) (.block (st8 (oSB + 33) r))) := by
  have sb : ∀ {N o : Nat}, oSB + 32 ≤ o → o + 1 ≤ 8192 → ∀ b ∈ [sP o 1], Safe p k N b := fun h1 h2 b hb => by
    rw [List.mem_singleton.mp hb]; exact ⟨(Lay.okW_iff.mp (okS F (by decide) h2)).1, .inr (.inl ⟨rfl, h1⟩)⟩
  have sa : ∀ {o : Nat}, oSB + 32 ≤ o → o + 1 ≤ 8192 → ∀ b ∈ [sP o 1],
      (YP p k).ok b = true ∧ (b.arg = 1 ∨ b.arg = 2 ∧ oACC + 4 ≤ b.off) := fun h1 h2 b hb => by
    rw [List.mem_singleton.mp hb]
    exact ⟨(Lay.okW_iff.mp (okS F (by decide) h2)).1, .inr ⟨rfl, Nat.le_trans (by decide) h1⟩⟩
  have st0 : 0 + 16 ≤ (YP p k).stk := show 16 ≤ 96 by decide
  refine Piece.seq (B := fun s₀ s => J p k ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (r + 1) s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ (sP (oSB + 32) 1)) 1 = [BitVec.ofNat 8 c])
    (st8_piece (Y := YP p k) (oSB + 32) c (okS F (by decide) (by decide)) (ht := .block []) (by kernel_rfl)
      (fun _ _ _ h => h.1.ctx) fun s₀ s s' hp h h' m => ?_) ?_
  · have fr : Frame (FR s₀ [sP (oSB + 32) 1] 0) s.mem s'.mem := by rw [m]; exact frW8 (Y := YP p k)
    exact ⟨⟨h.1.keep F hp (sb (Nat.le_refl _) (by decide)) h' fr (Nat.le_refl _),
      (acc_keepP F hp (sa (Nat.le_refl _) (by decide)) fr).trans h.2⟩, by rw [m]; exact st8_bytes _ _ _ _ _⟩
  refine st8_piece (Y := YP p k) (oSB + 33) r (okS F (by decide) (by decide)) (ht := .block []) (by kernel_rfl)
      (fun _ _ _ h => h.1.1.ctx) fun s₀ s s' hp h h' m => ?_
  have fr : Frame (FR s₀ [sP (oSB + 33) 1] 0) s.mem s'.mem := by rw [m]; exact frW8 (Y := YP p k)
  have hk := h.1.1.keep F hp (sb (by decide) (by decide)) h' fr (Nat.le_refl _)
  refine ⟨⟨hk, (acc_keepP F hp (sa (by decide) (by decide)) fr).trans h.1.2⟩, ?_⟩
  have ok : ∀ {o l : Nat}, 0 < l → o + l ≤ 8192 → (YP p k).ok (sP o l) = true := fun h1 h2 => (Lay.okW_iff.mp (okS F h1 h2)).1
  have k1 := keepBytes hp st0 (b := sP (oSB + 32) 1) (by
    simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨ok (by decide) (by decide), ok (by decide) (by decide), Lay.sep_iff.mpr (.inl ⟨rfl, .inl (by decide)⟩)⟩) fr
  rw [show (34 : Nat) = 32 + (1 + 1) from rfl, bytes_cat hp _ (l₁ := 32) (ok (by decide) (by decide)) (ok (by decide) (by decide)),
    bytes_cat hp _ (l₁ := 1) (l₂ := 1) (ok (by decide) (by decide)) (ok (by decide) (by decide)), hk.seed, k1, h.2, m]
  simp only [aSeed, Proof.MlDsa.KeyGen.integerToBytes_one, List.append_assoc]
  exact congrArg (fun x => vRho (keyOf p k s₀) ++ ([BitVec.ofNat 8 c] ++ x)) (st8_bytes _ _ _ _ _)

theorem rej_piece {P : Prims} (hP : PrepOk P) {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    PP p k (JS (p := p) (k := k) ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (r + 1) r c) (JR (p := p) (k := k) ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (r + 1) r c)
      (callPR 2 "vg_mldsa_rej_ntt_poly" P.rejNtt
        [.buf (sP oSB 34), .buf (slot p k ((p.ℓ + 1) * r + (c + 1))), .buf (sP oSS 2048)]) := by
  have hsl := okJ (k := k) hr (c := c + 1) hc
  refine rejNttR_piece (Y := YP p k) hP.rej 2 oSB 1 _ 2 oSS
      (by simp only [Bool.and_eq_true]
          exact ⟨⟨⟨⟨⟨(Lay.okW_iff.mp (okS F (by decide) (by decide))).1, hsl⟩, okS F (by decide) (by decide)⟩,
            Lay.sep_iff.mpr (.inr ⟨by simp, .inl rfl⟩)⟩, Lay.sep_iff.mpr (.inl ⟨rfl, .inl (by decide)⟩)⟩,
            Lay.sep_iff.mpr (.inr ⟨by simp, .inl rfl⟩)⟩)
      (Nat.le_refl _) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1.1.ctx)
      (fun s₀ s₀' s s' _ _ hq h h' => by
        have e : vRho (keyOf p k s₀) = vRho (keyOf p k s₀') := hq.2.2
        rw [h.2, h'.2, aSeed, aSeed, e])
      fun s₀ s s' hp h h' fr red out ret => ?_
  have sf : ∀ b ∈ [slot p k ((p.ℓ + 1) * r + (c + 1)), sP oSS 2048], Safe p k ((p.ℓ + 1) * r + (c + 1)) b := fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [safe_slot hr hc (Nat.le_refl _), safe_ss F (by decide) (by decide)]
  rw [h.2] at out ret
  refine ⟨⟨h.1.1.keep F hp sf h' fr (Nat.le_refl _), (acc_keepP F hp (fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [⟨(Lay.okW_iff.mp hsl).1, .inl rfl⟩,
      ⟨(Lay.okW_iff.mp (okS F (by decide) (by decide))).1, .inr ⟨rfl, by decide⟩⟩]) fr).trans h.1.2⟩, ret, fun hf => ?_⟩
  have e1 : s'.gpr .eax = 1 := ret.trans (ite_eq_left hf)
  refine ⟨red e1, ?_⟩
  rcases out with ⟨-, b, hb⟩ | ⟨e0, -⟩
  · exact hf.eq hb
  · rw [e1] at e0; exact absurd e0 (by decide)

theorem and_piece {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    PP p k (JR (p := p) (k := k) ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (r + 1) r c)
      (J p k ((p.ℓ + 1) * r + (c + 1) + 1) (p.ℓ * r + c + 1) (r + 1)) (.block accAnd) := by
  have hsl := okJ (k := k) hr (c := c + 1) hc
  have st0 : 0 + 16 ≤ (YP p k).stk := show 16 ≤ 96 by decide
  refine Verify.accAnd_piece (Y := YP p k) (okS F (by decide) (by decide)) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ h => h.1.1.ctx) fun s₀ s s' hp h h' m => ?_
  replace m : s'.mem = s.mem.writeW (Buf.addr s₀ (sP oACC 4)) (accP s₀ s &&& s.gpr .eax) := m
  have fr : Frame (FR s₀ [sP oACC 4] 0) s.mem s'.mem := by rw [m]; exact frW32 (Y := YP p k)
  have okA : (YP p k).ok (sP oACC 4) = true := (Lay.okW_iff.mp (okS F (by decide) (by decide))).1
  have hk := h.1.1.keep F hp (N' := (p.ℓ + 1) * r + (c + 1) + 1) (fun b hb => by
    rw [List.mem_singleton.mp hb]; exact ⟨okA, .inr (.inr rfl)⟩) h' fr (Nat.le_succ _)
  have ef : Full (eSeed p (keyOf p k s₀) (p.ℓ * r + c)) = Full (aSeed (keyOf p k s₀) r c) := by
    rw [eSeed, (entry_eq hc).1, (entry_eq hc).2]
  refine ⟨{ hk with mats := fun r' hr' c' hc' he => ?_ }, ?_⟩
  · rcases (by omega_using [he] : p.ℓ * r' + c' < p.ℓ * r + c ∨ p.ℓ * r' + c' = p.ℓ * r + c) with hlt | heq
    · exact ⟨(hk.mats r' hr' c' hc' hlt).1, fun ha => (hk.mats r' hr' c' hc' hlt).2 (allF_succ.mpr ha).1⟩
    · obtain rfl : r' = r := by rw [← (entry_eq (r := r') hc').1, heq, (entry_eq hc).1]
      obtain rfl : c' = c := by rw [← (entry_eq (r := r') hc').2, heq, (entry_eq hc).2]
      refine ⟨Nat.lt_succ_self _, fun ha => keepPolyD hp st0 ?_ fr (h.2.2 (ef.mp (allF_succ.mpr ha).2))⟩
      simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨(Lay.okW_iff.mp hsl).1, okA, Lay.sep_iff.mpr (.inr ⟨by simp, .inl rfl⟩)⟩
  · have hm : accP s₀ s' = accP s₀ s &&& s.gpr .eax :=
      (congrArg (fun x : Mem => x.readW (Buf.addr s₀ (sP oACC 4)) 32) m).trans (Mem.readW_writeW_self32 _ _ _)
    rw [hm, h.1.2, h.2.1]
    exact bit_and ⟨fun ⟨a, b⟩ => allF_succ.mp ⟨a, ef.mpr b⟩,
      fun a => ⟨(allF_succ.mpr a).1, ef.mp (allF_succ.mpr a).2⟩⟩

theorem sample_piece {P : Prims} (hP : PrepOk P) {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    PP p k (J p k ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (r + 1))
      (J p k ((p.ℓ + 1) * r + (c + 1) + 1) (p.ℓ * r + c + 1) (r + 1)) (sample P p k (p.ℓ * r + c)) := by
  unfold sample
  rw [(entry_eq hc).1, (entry_eq hc).2]
  exact (seed_piece F).seq ((rej_piece F hP hr hc).seq (and_piece F hr hc))

/-! ## The rows -/

theorem row_piece {P : Prims} (hP : PrepOk P) {r : Nat} (hr : r < p.k) :
    PP p k (J p k ((p.ℓ + 1) * r) (p.ℓ * r) r) (J p k ((p.ℓ + 1) * (r + 1)) (p.ℓ * (r + 1)) (r + 1)) (row P p k r) := by
  refine (unpack_piece F hP.toPrimsOk hr).seq ((ntt_piece F hP.toPrimsOk hr).seq ?_)
  refine (seqR_piece (I := fun e => J p k ((p.ℓ + 1) * r + (e - p.ℓ * r + 1)) e (r + 1)) p.ℓ (p.ℓ * r) fun e h1 h2 => ?_).mono
    (fun _ _ _ h => by rw [Nat.sub_self, Nat.zero_add]; exact h) fun _ _ _ h => ?_
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h := sample_piece F hP hr (c := c) (by omega_using [h2])
    rw [Nat.add_sub_cancel_left, show p.ℓ * r + c + 1 - p.ℓ * r + 1 = c + 1 + 1 by omega_using []]
    exact h
  · rw [Nat.add_sub_cancel_left] at h
    rw [Nat.mul_succ, Nat.mul_succ]
    exact h

/-- What the body leaves. -/
def Done (p : Params) (k : KeyKind) (s₀ s : State) : Prop :=
  Prepared p k (keyOf p k s₀) s.mem (Buf.addr s₀ ⟨1, 0, keyB p k⟩)

/-- The flag copied after the key. -/
theorem flag_piece : PP p k (J p k ((p.ℓ + 1) * p.k) (p.ℓ * p.k) p.k)
    (fun s₀ s => Ctx (YP p k) s₀ s ∧ Done p k s₀ s) (copyW 2 (sP oACC (4 * 2)) ⟨1, k.len p, 4 * 2⟩ 2) := by
  have hlen := MatrixKey.len_le p (k.len p)
  have hrows := MatrixKey.rows_ge (k.len p)
  have hkl := F.kl
  have hF : (YP p k).okW ⟨1, k.len p, 4 * 2⟩ = true := okP (by decide) hlen
  have hA : (YP p k).okW (sP oACC (4 * 2)) = true := okS F (by decide) (by decide)
  refine copyW_piece (Y := YP p k) 2 oACC 1 (k.len p) 2 (by decide) (by decide)
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨(Lay.okW_iff.mp hA).1, hF⟩, Lay.sep_iff.mpr (.inr ⟨by simp, .inl rfl⟩)⟩)
    (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h.1.ctx) fun s₀ s s' hp h h' fr hb => ⟨h', ?_⟩
  have st : 0 + 16 ≤ (YP p k).stk := by show 16 ≤ 96; decide
  have ap : ∀ {o l : Nat}, 0 < l → o + l ≤ keyB p k → o + l ≤ k.len p ∨ k.len p + 8 ≤ o →
      (YP p k).apart ⟨1, o, l⟩ [⟨1, k.len p, 4 * 2⟩] = true := fun h1 h2 h3 => by
    simp only [Lay.apart, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨(Lay.okW_iff.mp (okP h1 h2)).1, (Lay.okW_iff.mp hF).1, Lay.sep_iff.mpr (.inl ⟨rfl, h3⟩)⟩
  have ad : ∀ {o l : Nat}, 0 < l → o + l ≤ keyB p k →
      Buf.addr s₀ ⟨1, o, l⟩ = Buf.addr s₀ ⟨1, 0, keyB p k⟩ + BitVec.ofNat 64 o := fun h1 h2 => by
    rw [Buf.addr_eq hp (Lay.okW_iff.mp (okP h1 h2)).1,
      Buf.addr_eq hp (Lay.okW_iff.mp (okP (o := 0) (l := keyB p k) (keyB_pos p k) (Nat.le_of_eq (Nat.zero_add _)))).1]
    simp only [BitVec.add_zero]
  have ae : Buf.addr s₀ ⟨1, 0, k.len p⟩ = Buf.addr s₀ ⟨1, 0, keyB p k⟩ := rfl
  have hall : p.ℓ * p.k = p.k * p.ℓ := Nat.mul_comm _ _
  refine Prepared.of ?_ ?_ (fun r hr => ?_) fun ha r hr c hc => ?_
  · rw [← ae, keepBytes hp st (b := ⟨1, 0, k.len p⟩) (ap (by omega_using [hkl]) (Nat.le_trans (by omega_using []) hlen) (.inl (by omega_using []))) (fr1 fr)]
    exact h.1.enc
  · rw [matrixKeyFlag, ← ad (o := k.len p) (l := 4 * 2) (by decide) hlen,
      Mem.readW, Proof.MlDsa.Sign.read_congr₂ (Proof.MlDsa.Sign.bytes_of_bytesAt hb), ← Mem.readW, keyF]
    have hv := VG.Proof.Rc2.Word32.readW64_lo s.mem (Buf.addr s₀ (sP oACC (4 * 2)))
    have hw := VG.Proof.Rc2.Word32.readW64_hi s.mem (Buf.addr s₀ (sP oACC (4 * 2)))
    have e4 : Buf.addr s₀ (sP oACC (4 * 2)) + BitVec.ofNat 64 4 = Buf.addr s₀ (sP (oACC + 4) 4) := by
      rw [Buf.addr_eq hp (Lay.okW_iff.mp hA).1, Buf.addr_eq hp (Lay.okW_iff.mp (okS F (o := oACC + 4) (l := 4) (by decide) (by decide))).1,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e4, h.1.hi] at hw
    rw [show s.mem.readW (Buf.addr s₀ (sP oACC (4 * 2))) 32 = accP s₀ s from rfl, h.2] at hv
    generalize s.mem.readW (Buf.addr s₀ (sP oACC (4 * 2))) 64 = v at hv hw
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat hv
    have h2 := congrArg BitVec.toNat hw
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at h1
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h2
    have := v.isLt
    change v.toNat / 2 ^ 32 % 2 ^ 32 = 0 at h2
    rw [← hall]
    by_cases ha : AllF p (keyOf p k s₀) (p.ℓ * p.k)
    · rw [bit, ite_eq_left ha] at h1; rw [ite_eq_left ha]
      change v.toNat % 2 ^ 32 = 1 at h1
      change v.toNat = 1; omega_using [h1, h2, this]
    · rw [bit, ite_eq_right ha] at h1; rw [ite_eq_right ha]
      change v.toNat % 2 ^ 32 = 0 at h1
      change v.toNat = 0; omega_using [h1, h2, this]
  · have hle : matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r) + 1024 ≤ keyB p k :=
      MatrixKey.poly_le p (k.len p) hr (i := 0) (by omega_using [])
    rw [← ad (l := 1024) (by decide) hle]
    exact keepPolyD hp st (ap (by decide) hle (.inr (by omega_using [hrows]))) (fr1 fr) (h.1.polys r hr).2.2
  · have hle := MatrixKey.poly_le p (k.len p) hr (i := c + 1) (by omega_using [hc])
    rw [← ad (l := 1024) (by decide) hle]
    refine keepPolyD hp st (ap (by decide) hle (.inr (by omega_using [hrows]))) (fr1 fr)
      ((h.1.mats r hr c hc (by rw [hall]; exact entry_lt hr hc)).2 (by rw [hall]; exact ha))

theorem body_piece {P : Prims} (hP : PrepOk P) :
    PP p k (fun s₀ s => s = P0 s₀) (fun s₀ s => Ctx (YP p k) s₀ s ∧ Done p k s₀ s) (body P p k) := by
  refine (start_piece F).seq (Piece.seq ((seqR_piece (I := fun r => J p k ((p.ℓ + 1) * r) (p.ℓ * r) r) p.k 0
    fun r _ hr => row_piece F hP (by omega_using [hr])).mono (fun _ _ _ h => h) fun _ _ _ h => by
      rw [Nat.zero_add] at h; exact h) (flag_piece F))

end

/-! ## The contracts -/

section
variable {p : Params}

theorem pub_pre_of {s₀ : State} (h : (publicContract p X86.abi 96).pre s₀) : TPre (YP p .verifying) s₀ := by
  sig_pre [publicContract, preparePublicKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, d01, d02, d0g, d12, d1g, d2g, r0, r1, r2, -, s0, s1, s2, sg, f0, f1, f2⟩ := h
  have hs : (⟨(E0 s₀).setWidth 64 - 96#64, 96⟩ : Region) = below (E0 s₀) 96 := by
    simp only [below]; rw [Taint.sub_setWidth (by omega)]
  rw [hs] at s0 s1 s2 sg
  exact tpre_of h1 h2 h3 h4 d01 d02 d0g d12 d1g d2g r0 r1 r2 s0 s1 s2 sg f0 f1 f2

theorem sec_pre_of {s₀ : State} (h : (secretContract p X86.abi 96).pre s₀) : TPre (YP p .signing) s₀ := by
  sig_pre [secretContract, prepareSecretKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, d01, d02, d0g, d12, d1g, d2g, r0, r1, r2, -, s0, s1, s2, sg, f0, f1, f2⟩ := h
  have hs : (⟨(E0 s₀).setWidth 64 - 96#64, 96⟩ : Region) = below (E0 s₀) 96 := by
    simp only [below]; rw [Taint.sub_setWidth (by omega)]
  rw [hs] at s0 s1 s2 sg
  exact tpre_of h1 h2 h3 h4 d01 d02 d0g d12 d1g d2g r0 r1 r2 s0 s1 s2 sg f0 f1 f2

theorem pub_pub_of {s₀ s₀' : State} (h : (publicContract p X86.abi 96).pub s₀ s₀') :
    TPub (YP p .verifying) (lkP p .verifying) s₀ s₀' := by
  sig_pub [publicContract, preparePublicKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, el, e₂, e₃, e₄⟩ := h
  refine ⟨e₁, fun i hi => ?_, ?_⟩
  · rw [yp_n] at hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega_using [hi]
    exacts [e₂, e₃, e₄]
  · simp only [lkP, keyOf, paddr0]
    exact congrArg vRho (Proof.MlDsa.KeyGen.leakBytes_inj el)

theorem sec_pub_of {s₀ s₀' : State} (h : (secretContract p X86.abi 96).pub s₀ s₀') :
    TPub (YP p .signing) (lkP p .signing) s₀ s₀' := by
  sig_pub [secretContract, prepareSecretKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, el, e₂, e₃, e₄⟩ := h
  refine ⟨e₁, fun i hi => ?_, ?_⟩
  · rw [yp_n] at hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega_using [hi]
    exacts [e₂, e₃, e₄]
  · simp only [lkP, keyOf, paddr0]
    exact Proof.MlDsa.KeyGen.leakBytes_inj el

/-- The body never writes `esp`. -/
theorem body_nosp {P : Prims} (hP : PrimsOk P) (p : Params) (k : KeyKind) : NoSp (body P p k) := by
  have cw : ∀ a b w, NoSp (copyW 2 a b w) := fun a b w => NoSp.of_all (by unfold copyW ptrTo; split <;> split <;> rfl)
  have hs : ∀ v e, NoSp (.block (st8 v e)) := fun _ _ => NoSp.of_all (by kernel_rfl)
  refine NoSp.seq (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (cw _ _ _) (NoSp.seq (cw _ _ _)
    (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.of_all (by kernel_rfl)))))) (NoSp.seq (NoSp.seqR (fun r => ?_) _ _) (cw _ _ _))
  refine NoSp.seq ?_ (NoSp.seq (NoSp.callP hP.ntt.nosp) (NoSp.seqR (fun e => NoSp.seq (NoSp.seq (hs _ _) (hs _ _)) (
    (NoSp.seq (NoSp.callPR hP.rejNtt.nosp) (NoSp.of_all (by kernel_rfl))))) _ _))
  cases k
  exacts [NoSp.callP hP.unpackT1.nosp, NoSp.callP hP.bitUnpack.nosp]

/-- The body never writes `ebp`. -/
theorem body_fp {P : Prims} (hP : PrimsOk P) (p : Params) (k : KeyKind) : noFp (body P p k) = true := by
  have cw : ∀ a b w, noFp (copyW 2 a b w) = true := fun a b w => (by unfold copyW ptrTo; split <;> split <;> rfl)
  have hs : ∀ v e, noFp (.block (st8 v e)) = true := fun _ _ => (by kernel_rfl)
  refine noFp_seq (noFp_seq (by kernel_rfl) (noFp_seq (cw _ _ _) (noFp_seq (cw _ _ _)
    (noFp_seq (by kernel_rfl) (by kernel_rfl))))) (noFp_seq (Fp.seqR (fun r => ?_) _ _) (cw _ _ _))
  refine noFp_seq ?_ (noFp_seq (Fp.callP hP.ntt.fp) (Fp.seqR (fun e => noFp_seq (noFp_seq (hs _ _) (hs _ _)) (
    (noFp_seq (Fp.callPR hP.rejNtt.fp) (by kernel_rfl)))) _ _))
  cases k
  exacts [Fp.callP hP.unpackT1.fp, Fp.callP hP.bitUnpack.fp]

/-- The functions never write `esp`. -/
theorem prepare_nosp {P : Prims} (hP : PrimsOk P) (p : Params) (k : KeyKind) : NoSp (prepare P p k) :=
  NoSp.leaf (body_nosp hP p k)

/-- Memory with the arguments `0`, `0x10000` and `0x40000` at `0x5004`. -/
def satMemP : Mem := fun a => if a = 0x500a then 1 else if a = 0x500e then 4 else 0

theorem done_leaf {k : KeyKind} {s₀ s s' : State} (hp : TPre (YP p k) s₀) (hm : Frame [frameR s₀] s.mem s'.mem)
    (h : Done p k s₀ s) : Prepared p k (bytesAt s₀.mem ((arg s₀ 0).setWidth 64) (k.len p)) s'.mem ((arg s₀ 1).setWidth 64) := by
  unfold Done at h
  simp only [keyOf] at h
  rw [paddr0 s₀ 0] at h
  rw [← paddr0 s₀ 1 (keyB p k)]
  exact h.congr (Buf.leafKeep hp (Lay.okW_iff.mp (okP (keyB_pos p k) (Nat.le_of_eq (Nat.zero_add _)))).1 hm)

/-- `vg_mldsa{44,65,87}_prepare_verifying_key_matrix`, with the primitives `P`, is verified against `publicContract`. -/
theorem public_verified {P : Prims} (hP : PrepOk P) (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Verified X86.target (prepare P p .verifying) (publicContract p X86.abi 96) := by
  have F := PF.of hp3 .verifying
  refine Piece.verified (((topLeaf (body_nosp hP.toPrimsOk p .verifying)
    (body_fp hP.toPrimsOk p .verifying) (body_piece F hP)).pre_mono (fun _ h => pub_pre_of h)
    fun _ _ _ _ h => pub_pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, h, hm, -⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [publicContract, preparePublicKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    exact done_leaf (pub_pre_of h₀) hm h
  · refine ⟨satState satMemP [⟨0, p.pkLen⟩] [⟨0x10000, matrixPublicKeyBytes p⟩, ⟨0x40000, prepareScratchWords * 8⟩, ⟨0x5004, 12⟩], ?_⟩
    rcases hp3 with rfl | rfl | rfl <;>
      sig_sat_check [publicContract, preparePublicKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal,
        X86.argBytes, satState, satMemP]

/-- `secretContract`'s precondition can hold with 96 bytes of stack, or 128, as for a call of
the function with its arguments (`Impl.CallFwd.X86.callFwd`). -/
theorem secret_sat {stack : Nat} (h : stack = 96 ∨ stack = 128) (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (secretContract p X86.abi stack).pre s := by
  refine ⟨satState satMemP [⟨0, p.skLen⟩] [⟨0x10000, matrixSecretKeyBytes p⟩, ⟨0x40000, prepareScratchWords * 8⟩, ⟨0x5004, 12⟩], ?_⟩
  rcases hp3 with rfl | rfl | rfl <;> rcases h with rfl | rfl <;>
    sig_sat_check [secretContract, prepareSecretKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes, satState, satMemP]

/-- `vg_mldsa{44,65,87}_prepare_signing_key_matrix`, with the primitives `P`, is verified against `secretContract`. -/
theorem secret_verified {P : Prims} (hP : PrepOk P) (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Verified X86.target (prepare P p .signing) (secretContract p X86.abi 96) := by
  have F := PF.of hp3 .signing
  refine Piece.verified (((topLeaf (body_nosp hP.toPrimsOk p .signing)
    (body_fp hP.toPrimsOk p .signing) (body_piece F hP)).pre_mono (fun _ h => sec_pre_of h)
    fun _ _ _ _ h => sec_pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, h, hm, -⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [secretContract, prepareSecretKeyMatrixSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    exact done_leaf (sec_pre_of h₀) hm h
  · exact secret_sat (.inl rfl) hp3

end

end VG.Proof.MlDsa.X86.PreparedKey
