module

-- separate module: it needs none of the kernels `Inst` imports, so it builds in parallel with them
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Proof.MlDsa.RISCV64.Verify.Compute
import VerifiedGarbage.Proof.MlDsa.RISCV64.CacheCopy
import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Steps
import VerifiedGarbage.Proof.MlDsa.KeyGen.Masked
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.RISCV64.SampleCT
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.MRun
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Impl.MlDsa.RISCV64.PreparedKey.Prepare
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Spec.MlDsa.MatrixKey
meta import VerifiedGarbage.Impl.MlDsa.KeyForm

/-!
# ML-DSA on RISC-V: preparing keys

`vg_mldsa*_prepare_verifying_key_matrix` and `vg_mldsa*_prepare_signing_key_matrix`
(`Impl/MlDsa/RISCV64/PreparedKey/Prepare.lean`), piece by piece as verification
(`Verify/Compute.lean`), in a layout of their own (`play`): `scratch`, the
stack and `prepared` written, the key only read. `Core` is what holds between
the pieces: our caller's registers saved in `scratch`, the key copied, the
polynomials so far, each before the next one to write (`N`), and in `s4` 1 if
every entry of `Â` so far was sampled within its bound and 0 if not. Each
polynomial is made in `scratch` (`Made`) and copied to its place. Two runs
agree on the pointers and on `ρ` (`PPub`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Prepare

open VG VG.RISCV64 VG.Proof.MlKem.RISCV64
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.RISCV64.PreparedKey
open VG.Impl.MlDsa.RISCV64.Verify (Prims sc oSB oSS oP nttAt rejNttAt bitUnpackAt unpackT1At)
open VG.Impl.MlDsa.RISCV64.KeyGen (Ptr Arg callAt setB seqR and24)
open VG.Impl.MlDsa.RISCV64.CacheCopy (copyN)
open VG.Impl.MlKem.RISCV64 (copy topSave topEnd)
open VG.Impl.Sha3.RISCV64.Stream (mov)
open VG.Proof.MlDsa.RISCV64.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relStart reg disjW disjW' Callee
  zx Regs2 and24_ok setB_ok copyS keepD bytes_keepW polyIs_keepW taint31 taint4)
open VG.Proof.MlDsa.RISCV64.Verify (VPrimsOk vptr_ok)
open VG.Proof.MlDsa (PolyIs Reduced)
open VG.Proof.MlDsa.Prepare
open VG.Proof.MlDsa.Verify (vRho aSeed)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The size of `scratch`, in bytes. -/
abbrev scrLen (_ : Params) : Nat := prepareScratchWords * 8

/-- 1 if `P`, and otherwise 0. -/
def bit (P : Prop) [Decidable P] : BitVec 64 := if P then 1 else 0

theorem bit_and {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ∧ Q ↔ R) : bit P &&& bit Q = bit R := by
  unfold bit
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (h.mp ⟨hP, hQ⟩)]; rfl
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right fun r => hQ (h.mpr r).2]; rfl
  · rw [ite_eq_right hP, ite_eq_right fun r => hP (h.mpr r).1]; exact BitVec.zero_and
  · rw [ite_eq_right hP, ite_eq_right fun r => hP (h.mpr r).1]; exact BitVec.zero_and

theorem zx_bit (P : Prop) [Decidable P] : zx (bit P) = bit P := by
  unfold bit; split <;> decide

/-- What the proof needs of the primitives: that they are correct and constant time, and when the
sampler succeeds. -/
structure PrepOk (P : Prims) (S : Nat) : Prop extends VPrimsOk P S where
  rej : ∃ stk, stk ≤ S ∧ Verified RISCV64.target P.rejNtt (Proof.MlDsa.rejNTTContract RISCV64.abi stk) ∧
    ∀ s t s', (Proof.MlDsa.rejNTTContract RISCV64.abi stk).pre s → Exec isa P.rejNtt s t s' →
      s'.gpr .a0 = bit (Full (bytesAt s.mem (s.gpr .a0) 34))

/-! ## The parameter sets -/

/-- What the proof uses of a parameter set and a kind of key. -/
structure PF (p : Params) (k : KeyKind) : Prop where
  k8 : 4 ≤ p.k ∧ p.k ≤ 8
  l7 : 4 ≤ p.ℓ ∧ p.ℓ ≤ 7
  kl : 32 ≤ k.len p
  kb : keyB p k < 2 ^ 31 - 2048
  scr : 13312 ≤ scrLen p
  pk : p.pkLen = 32 + 320 * p.k
  sk : t0Off p p.k ≤ p.skLen

theorem PF.of {p : Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) : PF p k := by
  rcases h with rfl | rfl | rfl <;> cases k <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-! ## The precondition -/

section
variable (σ : State)

abbrev aKey : Addr := σ.gpr .a0
abbrev aOut : Addr := σ.gpr .a1
abbrev aScr : Addr := σ.gpr .a2

end

/-- The precondition of the contracts, with `STK` bytes of stack. -/
structure PPre (p : Params) (k : KeyKind) (STK : Nat) (σ : State) : Prop where
  al : σ.sp.toNat % 16 = 0
  stk : STK ≤ σ.sp.toNat
  rd : σ.rd = [reg (aKey σ) (k.len p)]
  wr : σ.wr = [reg (aOut σ) (keyB p k), reg (aScr σ) (scrLen p)]
  d_ko : (reg (aKey σ) (k.len p)).Disjoint (reg (aOut σ) (keyB p k))
  d_kc : (reg (aKey σ) (k.len p)).Disjoint (reg (aScr σ) (scrLen p))
  d_oc : (reg (aOut σ) (keyB p k)).Disjoint (reg (aScr σ) (scrLen p))
  b_k : (below σ.sp STK).Disjoint (reg (aKey σ) (k.len p))
  b_o : (below σ.sp STK).Disjoint (reg (aOut σ) (keyB p k))
  b_c : (below σ.sp STK).Disjoint (reg (aScr σ) (scrLen p))
  f_k : (aKey σ).toNat + k.len p ≤ 2 ^ 64
  f_o : (aOut σ).toNat + keyB p k ≤ 2 ^ 64
  f_c : (aScr σ).toNat + scrLen p ≤ 2 ^ 64
  al_o : (aOut σ).toNat % 8 = 0
  al_c : (aScr σ).toNat % 8 = 0

/-- The key on entry. -/
abbrev keyOf (p : Params) (k : KeyKind) (σ : State) : List Byte := bytesAt σ.mem (aKey σ) (k.len p)

/-- What two runs agree on: the pointers and `ρ`. -/
def PPub (p : Params) (k : KeyKind) (σ₁ σ₂ : State) : Prop :=
  σ₁.sp = σ₂.sp ∧ vRho (keyOf p k σ₁) = vRho (keyOf p k σ₂) ∧ aKey σ₁ = aKey σ₂ ∧ aOut σ₁ = aOut σ₂ ∧
    aScr σ₁ = aScr σ₂

/-! ## The buffers -/

/-- The sizes of the buffers. -/
abbrev psz (p : Params) (k : KeyKind) (STK : Nat) : List Nat := [scrLen p, STK, k.len p, keyB p k, k.len p]

/-- `scratch` (0), the stack (1), the key (2, and 4) and `prepared` (3). -/
def play (p : Params) (k : KeyKind) (STK : Nat) (σ : State) : Lay :=
  ⟨fun i => [aScr σ, σ.sp - BitVec.ofNat 64 STK, aKey σ, aOut σ, aKey σ].getD i 0, psz p k STK⟩

/-- The buffers written. -/
abbrev pWb : List Nat := [0, 1, 3]

theorem play_ok {p : Params} {k : KeyKind} {STK : Nat} {σ : State} (hp : PPre p k STK σ) : OkW (play p k STK σ) pWb := by
  have es : (⟨σ.sp - BitVec.ofNat 64 STK, STK⟩ : Region) = below σ.sp STK := rfl
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [play, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hp.f_c
    · show (σ.sp - BitVec.ofNat 64 STK).toNat + STK ≤ 2 ^ 64
      have := hp.stk; have := σ.sp.isLt; bv_omega
    · exact hp.f_k
    · exact hp.f_o
    · exact hp.f_k
  · simp only [play, List.length_cons, List.length_nil] at hi hj
    simp only [pWb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Lay.buf, play, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
    first | omega | (try rw [es])
    exacts [hp.b_c.symm, hp.d_kc.symm, hp.d_oc.symm, hp.d_kc.symm, hp.b_c, hp.b_k, hp.b_o, hp.b_k, hp.d_kc, hp.b_k.symm,
      hp.d_ko, hp.d_oc, hp.b_o.symm, hp.d_ko.symm, hp.d_ko.symm, hp.d_kc, hp.b_k.symm, hp.d_ko]

theorem play_pub {p : Params} {k : KeyKind} {STK : Nat} {σ₁ σ₂ : State} (h : PPub p k σ₁ σ₂) :
    play p k STK σ₁ = play p k STK σ₂ := by
  obtain ⟨e0, -, e1, e2, e3⟩ := h
  simp only [play, aKey, aOut, aScr] at *
  rw [e0, e1, e2, e3]

/-- `sepB`, of its parts. -/
theorem sepB_of {sz : List Nat} {i o l j o' l' : Nat} (hi : i < sz.length) (hj : j < sz.length)
    (h1 : o + l ≤ sz.getD i 0) (h2 : o' + l' ≤ sz.getD j 0) (h : i ≠ j ∨ o + l ≤ o' ∨ o' + l' ≤ o) :
    sepB sz (i, o, l) (j, o', l') = true := by
  simp only [sepB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨hi, hj⟩, h1⟩, h2⟩, by rwa [or_assoc]⟩

section
variable (p : Params) (k : KeyKind)

/-- A region that the pieces write with polynomials before `N` in use: in `scratch`, after `ρ` and apart from
our caller's registers; the stack; or in `prepared`, from polynomial `N`. -/
def Safe (STK N : Nat) (w : Nat × Nat × Nat) : Prop :=
  (w.1 = 0 ∧ 952 ≤ w.2.1 ∧ (w.2.1 + w.2.2 ≤ 1288 ∨ 1368 ≤ w.2.1) ∧ w.2.1 + w.2.2 ≤ 13312) ∨ w = (1, 0, STK) ∨
    (w.1 = 3 ∧ matrixKeyRows (k.len p) + 1024 * N ≤ w.2.1 ∧ w.2.1 + w.2.2 ≤ keyB p k)

/-- A region that the pieces keep. -/
def Held (N : Nat) (w : Nat × Nat × Nat) : Prop :=
  (w.1 = 0 ∧ (w.2.1 + w.2.2 ≤ 952 ∨ (1288 ≤ w.2.1 ∧ w.2.1 + w.2.2 ≤ 1368))) ∨ (w.1 = 2 ∧ w.2.1 + w.2.2 ≤ k.len p) ∨
    (w.1 = 3 ∧ w.2.1 + w.2.2 ≤ matrixKeyRows (k.len p) + 1024 * N ∧ w.2.1 + w.2.2 ≤ keyB p k)

variable {p k}

theorem safe_sep {STK N : Nat} (hscr : 13312 ≤ scrLen p) {w : Nat × Nat × Nat} (hw : Held p k N w)
    {W : List (Nat × Nat × Nat)} (h : ∀ v ∈ W, Safe p k STK N v) : sepAll (psz p k STK) w W = true := by
  obtain ⟨i, o, l⟩ := w
  refine List.all_eq_true.mpr fun ⟨j, o', l'⟩ hv => ?_
  have hs := h _ hv
  simp only [Held] at hw
  simp only [Safe, Prod.mk.injEq] at hs
  have hi : i < 5 ∧ o + l ≤ (psz p k STK).getD i 0 := by
    rcases hw with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, -, h⟩
    · exact ⟨by decide, Nat.le_trans (by omega_using [h]) hscr⟩
    · exact ⟨by decide, h⟩
    · exact ⟨by decide, h⟩
  have hj : j < 5 ∧ o' + l' ≤ (psz p k STK).getD j 0 := by
    rcases hs with ⟨rfl, -, -, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, h⟩
    · exact ⟨by decide, Nat.le_trans h hscr⟩
    · exact ⟨by decide, Nat.le_of_eq (Nat.zero_add _)⟩
    · exact ⟨by decide, h⟩
  exact sepB_of hi.1 hj.1 hi.2 hj.2 (by omega_using [hw, hs])

end

/-! ## What holds between the pieces -/

section
variable (p : Params) (k : KeyKind) (STK : Nat)

/-- What holds throughout. -/
structure PC (σ s : State) : Prop where
  site : Site (play p k STK σ) pWb STK s
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  pres : ∀ r ∈ preserved, r ∉ savedTop → s.gpr r = σ.gpr r
  sav : TopSaved s.mem (aScr σ) σ
  key : bytesAt s.mem ((play p k STK σ).A 2 0) (k.len p) = keyOf p k σ

/-- Polynomial `j` of the rows. -/
abbrev pA (σ : State) (j : Nat) : Addr := (play p k STK σ).A 3 (matrixKeyRows (k.len p) + 1024 * j)

/-- Between the pieces: the key copied, the first `t` polynomials of the key and `e` entries of `Â`,
all in slots before `N`, and in `s4` whether the first `g` entries are sampled. -/
structure Core (N e g t : Nat) (σ s : State) : Prop where
  pc : PC p k STK σ s
  enc : bytesAt s.mem ((play p k STK σ).A 3 0) (k.len p) = keyOf p k σ
  seed : bytesAt s.mem ((play p k STK σ).A 0 oSB) 32 = vRho (keyOf p k σ)
  s4 : s.gpr .s4 = bit (AllF p (keyOf p k σ) g)
  polys : ∀ r < t, r < p.k ∧ (p.ℓ + 1) * r < N ∧
    PolyIs s.mem (pA p k STK σ ((p.ℓ + 1) * r)) (keyPoly p k (keyOf p k σ) r)
  mats : ∀ r < p.k, ∀ c < p.ℓ, p.ℓ * r + c < e → (p.ℓ + 1) * r + (c + 1) < N ∧
    (AllF p (keyOf p k σ) e → PolyIs s.mem (pA p k STK σ ((p.ℓ + 1) * r + (c + 1))) (ent (aSeed (keyOf p k σ) r c)))

/-- The pieces. -/
abbrev PP := Piece (PPre p k STK) (PPub p k)

/-- The polynomial made in `scratch`. -/
abbrev pM (σ : State) : Addr := (play p k STK σ).A 0 (oP 0)

/-- `Core`, and the polynomial `f` made in `scratch`. -/
abbrev Made (f : State → Poly) (N e g t : Nat) (σ s : State) : Prop := Core p k STK N e g t σ s ∧ PolyIs s.mem (pM p k STK σ) (f σ)

end

section
variable {p : Params} {k : KeyKind} (F : PF p k) {STK : Nat}
include F

omit F in
theorem inB_le {L : Lay} {q : Ptr} {l : Nat} (h : PtrIn L q l) : q.2 + l ≤ L.sizes.getD (ix q.1) 0 := (KeyGen.inB_bounds h.2).2.2

omit F in
theorem PC.keepW {σ s s' : State} (h : PC p k STK σ s) {W : List (Nat × Nat × Nat)}
    (h0 : sepAll (psz p k STK) (0, 1288, 80) W = true) (h2 : sepAll (psz p k STK) (2, 0, k.len p) W = true)
    (hw : ∀ w ∈ W, w.1 ∈ pWb) (hk : Kept ((play p k STK σ).RL W) s s') : PC p k STK σ s' := by
  have hL := h.site.ok
  refine ⟨h.site.kept hk, hk.rd.trans h.rd, hk.wr.trans h.wr, hk.sp.trans h.sp,
    fun r hr hs => (hk.cs r hr).trans (h.pres r hr hs),
    h.sav.keep hk.frame (keepD hL (i := 0) (o := 1288) (l := 80) h0 (by decide)), ?_⟩
  refine (Proof.MlKem.bytesAt_frame hk.frame (fun r hr => ?_) (Nat.le_trans (Nat.le_add_left _ _) (hL.fit 2 (show 2 < 5 by decide)))).trans h.key
  obtain ⟨w, hm, rfl⟩ := List.mem_map.mp hr
  exact disjW hL (i := 2) (o := 0) (l := k.len p) (List.all_eq_true.mp h2 w hm) (.inr (hw w hm))

theorem PC.keep {N : Nat} {σ s s' : State} (h : PC p k STK σ s) {W : List (Nat × Nat × Nat)}
    (hs : ∀ v ∈ W, Safe p k STK N v) (hk : Kept ((play p k STK σ).RL W) s s') : PC p k STK σ s' := by
  refine h.keepW (safe_sep F.scr (.inl ⟨rfl, .inr ⟨Nat.le_refl _, by decide⟩⟩) hs)
    (safe_sep F.scr (.inr (.inl ⟨rfl, Nat.le_of_eq (Nat.zero_add _)⟩)) hs) (fun w hw => ?_) hk
  rcases hs w hw with h | h | h
  · rw [h.1]; decide
  · rw [h]; exact (by decide : 1 ∈ pWb)
  · rw [h.1]; decide

omit F in
theorem sep1 {STK : Nat} {a b : Nat × Nat × Nat} (h : sepB (psz p k STK) a b = true) : sepAll (psz p k STK) a [b] = true := by
  simp only [sepAll, List.all_cons, List.all_nil, Bool.and_true]; exact h

omit F in
theorem PC.regs2 {σ s s' : State} (h : PC p k STK σ s) (hr : Regs2 s s') : PC p k STK σ s' :=
  ⟨h.site.regs2 hr, hr.rd.trans h.rd, hr.wr.trans h.wr, hr.sp.trans h.sp,
    fun r hp hs => by
      have : r ≠ .a0 ∧ r ≠ .s4 := ⟨fun e => by subst e; simp [preserved] at hp,
        fun e => by subst e; simp [savedTop] at hs⟩
      rw [hr.gpr r this.1 this.2]; exact h.pres r hp hs,
    by rw [hr.mem]; exact h.sav, by rw [hr.mem]; exact h.key⟩

omit F in
theorem rows_kb : k.len p + 8 ≤ matrixKeyRows (k.len p) ∧ k.len p + 8 ≤ keyB p k :=
  ⟨MatrixKey.rows_ge _, MatrixKey.len_le p _⟩

theorem polyIs_held {N : Nat} {σ : State} (hL : OkW (play p k STK σ) pWb) {m m' : Mem} {W : List (Nat × Nat × Nat)}
    (hs : ∀ v ∈ W, Safe p k STK N v) (fr : Frame ((play p k STK σ).RL W) m m') {j : Nat} (hj : j < N)
    (hb : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) {f : Poly} (h : PolyIs m (pA p k STK σ j) f) :
    PolyIs m' (pA p k STK σ j) f :=
  polyIs_keepW hL fr (safe_sep F.scr (.inr (.inr ⟨rfl, by show _ + 1024 * j + 1024 ≤ _; omega_using [hj], hb⟩)) hs)
    (by decide) rfl h

omit F in
theorem slot_le {r c : Nat} (hr : r < p.k) (hc : c ≤ p.ℓ) :
    matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + c) + 1024 ≤ keyB p k :=
  MatrixKey.poly_le p (k.len p) hr (Nat.lt_succ_of_le hc)

theorem Core.keep {N N' e g t : Nat} {σ s s' : State} (h : Core p k STK N e g t σ s) {W : List (Nat × Nat × Nat)}
    (hs : ∀ v ∈ W, Safe p k STK N v) (hk : Kept ((play p k STK σ).RL W) s s') (hN : N ≤ N') :
    Core p k STK N' e g t σ s' := by
  have hL := h.pc.site.ok
  obtain ⟨h1, h2⟩ := rows_kb (p := p) (k := k)
  refine ⟨h.pc.keep F hs hk, ?_, ?_, (hk.cs .s4 (by decide)).trans h.s4, fun r hr => ?_, fun r hr c hc he => ?_⟩
  · refine (bytes_keepW hL hk.frame (i := 3) (o := 0) (l := k.len p) (safe_sep F.scr
      (.inr (.inr ⟨rfl, by show 0 + k.len p ≤ _; omega_using [h1], by show 0 + k.len p ≤ _; omega_using [h2]⟩)) hs)
      (by decide) (by have := F.kb; omega_using [h2, this])).trans h.enc
  · exact (bytes_keepW hL hk.frame (i := 0) (o := oSB) (l := 32) (safe_sep F.scr (.inl ⟨rfl, .inl (by decide)⟩) hs)
      (by decide) (by decide)).trans h.seed
  · obtain ⟨g1, g2, g3⟩ := h.polys r hr
    exact ⟨g1, Nat.lt_of_lt_of_le g2 hN, polyIs_held F hL hs hk.frame g2 (slot_le g1 (c := 0) (Nat.zero_le _)) g3⟩
  · obtain ⟨g2, g3⟩ := h.mats r hr c hc he
    exact ⟨Nat.lt_of_lt_of_le g2 hN, fun ha => polyIs_held F hL hs hk.frame g2 (slot_le hr hc) (g3 ha)⟩

/-! ## Two runs -/

omit F in
theorem two_of {σ₁ σ₂ x y : State} (pub : PPub p k σ₁ σ₂) (h₁ : PC p k STK σ₁ x) (h₂ : PC p k STK σ₂ y) :
    Two (play p k STK σ₁) pWb STK x y :=
  ⟨h₁.site, play_pub pub ▸ h₂.site, by rw [h₁.sp, h₂.sp, pub.1]⟩

omit F in
/-- A piece's constant time, from two runs with the same layout. -/
theorem rel2 {I : State → State → Prop} (hI : ∀ σ s, I σ s → PC p k STK σ s) {c : Prog isa}
    (h : ∀ σ, RelCT isa (Two (play p k STK σ) pWb STK) c fun _ _ => True) :
    RelCT isa (Rel2 (PPre p k STK) (PPub p k) I) c fun _ _ => True :=
  rel_of (RelCT.exists_ h) fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, two_of pub (hI _ _ h₁) (hI _ _ h₂)⟩

omit F in
theorem rel4 {I : State → State → Prop} (hI : ∀ σ s, I σ s → PC p k STK σ s) {c : Prog isa}
    {hc : VG.Taint.Hint VG.RISCV64.taint.T}
    (h : (VG.RISCV64.taint.check (Taint.ofRegs [.s8, .s9, .s10, .s11]) c hc).isSome = true) :
    RelCT isa (Rel2 (PPre p k STK) (PPub p k) I) c fun _ _ => True :=
  rel2 hI fun _ => taint4 (fun _ _ h => h) h

/-! ## The polynomial copied to its place -/

omit F in
theorem scr_in {o l : Nat} (hscr : 13312 ≤ scrLen p) (σ : State) (h : o + l ≤ 13312) : PtrIn (play p k STK σ) (sc o) l :=
  ⟨vptr_ok rfl (by omega_using [h]), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 0 < 5 by decide⟩, Nat.le_trans h hscr⟩⟩

theorem slot_in {j : Nat} (hj : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) (σ : State) :
    PtrIn (play p k STK σ) (slot p k j) 1024 :=
  ⟨vptr_ok rfl (by have := F.kb; omega_using [this, hj]), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 3 < 5 by decide⟩, hj⟩⟩

omit F in
theorem copy_glue {a b : Ptr} {n : Nat} (ha : KeyGen.argOk (.ptr a) = true) (hb : KeyGen.argOk (.ptr b) = true)
    (hn : n < 2 ^ 31 - 2048) : KeyGen.glueOk [(.a0, .ptr a), (.a1, .ptr b), (.a2, .imm n)] = true := by
  simp only [KeyGen.glueOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨by decide, ha⟩, ⟨by decide, hb⟩, by decide, decide_eq_true hn⟩

omit F in
/-- A copy between buffers. -/
theorem copyN_site {L : Lay} {s : State} (hs : Site L pWb STK s) {a b : Ptr} {n : Nat} (pa : PtrIn L a n) (pb : PtrIn L b n)
    (wb : ix b.1 ∈ pWb) (h0 : 0 < n) (hn : n < 2 ^ 31 - 2048) (hd : sepB L.sizes (tri a n) (tri b n) = true) :
    WP isa (copyN a b n) s fun s' => Kept (L.RL [tri b n]) s s' ∧ bytesAt s'.mem (lpa L b) n = bytesAt s.mem (lpa L a) n := by
  have ea := hs.base (KeyGen.baseReg_of pa.1)
  have eb := hs.base (KeyGen.baseReg_of pb.1)
  refine WP.mono (CacheCopy.copyN_ok (copy_glue pa.1 pb.1 hn) h0 (s := s) ?_ ?_ ?_)
    fun s' ⟨cs, rd, wr, sp, fr, hb⟩ => ?_
  · rw [ea, eb]; exact hs.dE hd (.inr wb)
  · rw [ea]; exact hs.crE pa
  · rw [eb]; exact hs.cwE pb wb
  · rw [eb] at fr hb; rw [ea] at hb
    exact ⟨⟨cs, sp, rd, wr, fr⟩, hb⟩

omit F in
theorem copyN_two {L : Lay} {a b : Ptr} {n : Nat} (ha : KeyGen.argOk (.ptr a) = true) (hb : KeyGen.argOk (.ptr b) = true)
    (hn : n < 2 ^ 31 - 2048) : RelCT isa (Two L pWb STK) (copyN a b n) fun _ _ => True :=
  CacheCopy.copyN_tr (copy_glue ha hb hn) fun x y ⟨hx, hy, hsp⟩ =>
    ⟨hsp, by rw [hx.base (KeyGen.baseReg_of ha), hy.base (KeyGen.baseReg_of ha)],
      by rw [hx.base (KeyGen.baseReg_of hb), hy.base (KeyGen.baseReg_of hb)]⟩

omit F in
theorem safe_slot {N j : Nat} (hN : N ≤ j) (hj : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) :
    Safe p k STK N (tri (slot p k j) 1024) :=
  .inr (.inr ⟨rfl, Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _, hj⟩)

/-- The copy of the polynomial in `scratch` to slot `j`, given what is kept. -/
theorem out_ok {N e g t j : Nat} {σ s : State} (h : Core p k STK N e g t σ s) (hN : N ≤ j)
    (hj : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) :
    WP isa (out p k j) s fun s' => Core p k STK (j + 1) e g t σ s' ∧
      ∀ f, PolyIs s.mem (pM p k STK σ) f → PolyIs s'.mem (pA p k STK σ j) f := by
  refine WP.mono (copyN_site h.pc.site (scr_in F.scr σ (by decide)) (slot_in F hj σ) (show 3 ∈ pWb by decide) (by decide) (by decide)
    (sepB_of (show 0 < 5 by decide) (show 3 < 5 by decide) (Nat.le_trans (by decide) F.scr) hj (.inl (show (0 : Nat) ≠ 3 by decide))))
    fun s' ⟨hk, hb⟩ => ⟨h.keep F (fun v hv => ?_) hk (by omega_using [hN]),
      fun f hf => Proof.MlDsa.PreparedKey.polyIs_of_copy hb hf⟩
  rw [List.mem_singleton.mp hv]; exact safe_slot hN hj

theorem out_two {j : Nat} (hj : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) (σ : State) :
    RelCT isa (Two (play p k STK σ) pWb STK) (out p k j) fun _ _ => True :=
  copyN_two (scr_in (k := k) (STK := STK) F.scr σ (l := 1024) (by decide)).1 (slot_in (STK := STK) F hj σ).1 (by decide)

/-! ## The prologue -/

omit F in
theorem pro_ok (F : PF p k) (hSTK : 1168 ≤ STK) {σ : State} (hp : PPre p k STK σ) :
    WP isa (.block pro) σ fun s => PC p k STK σ s ∧ s.gpr .s4 = 1 := by
  have hL := play_ok hp
  have hscr := F.scr
  have w0 : (play p k STK σ).buf 0 ∈ σ.wr := by
    rw [show (play p k STK σ).buf 0 = reg (aScr σ) (scrLen p) from rfl, hp.wr]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have wS : ∀ {o n : Nat}, o + n ≤ 13312 → InRegions σ.wr (aScr σ + BitVec.ofNat 64 o) n := fun {o n} h =>
    Lay.covers (L := play p k STK σ) (o := o) (l := n) w0 (Nat.le_trans h hscr) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  rw [pro, WP.block_append_iff]
  refine WP.mono (topSave_ok rfl hp.al_c fun o _ h₂ => wS (by omega_using [h₂]))
    fun s₁ ⟨sav, fr, g₁, rd₁, wr₁, sp₁⟩ => ?_
  have g3 : s₁.gpr .a0 = aKey σ := by rw [g₁]
  have g4 : s₁.gpr .a1 = aOut σ := by rw [g₁]
  have g5 : s₁.gpr .a2 = aScr σ := by rw [g₁]
  have hmv : WP isa (.block [mov .s10 .a0, mov .s9 .a1, mov .s8 .a0, mov .s11 .a2, .li .s4 1]) s₁ fun s =>
      s.gpr .s10 = aKey σ ∧ s.gpr .s9 = aOut σ ∧ s.gpr .s8 = aKey σ ∧ s.gpr .s11 = aScr σ ∧
      s.gpr .s4 = 1 ∧ (∀ r ∈ preserved, r ∉ savedTop → s.gpr r = s₁.gpr r) ∧
      s.mem = s₁.mem ∧ s.rd = s₁.rd ∧ s.wr = s₁.wr ∧ s.sp = s₁.sp := by
    mrun [mov, g3, g4, g5]
    refine ⟨rfl, fun r hr hs => ?_⟩
    simp only [savedTop, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    obtain ⟨-, a4, -, -, -, a8, a9, a10, a11⟩ := hs
    simp only [a4, a8, a9, a10, a11, ite_false]
  refine WP.mono hmv fun s ⟨g30, g29, g28, g31, g24, cs, m, rd, wr, sp⟩ => ⟨⟨⟨hL, rfl, by decide, by decide,
    Nat.le_trans (by decide) hscr, rfl, by rw [sp, sp₁]; rfl, hSTK, by rw [sp, sp₁]; exact hp.stk,
    by rw [sp, sp₁]; exact hp.al, hp.al_c, g31, g30, g29, g28,
    fun i hi hi1 => ?_, fun i hi hi1 => ?_⟩, rd.trans rd₁, wr.trans wr₁, sp.trans sp₁,
    fun r hr hs => (cs r hr hs).trans (by rw [g₁]), by rw [m]; exact sav, ?_⟩, g24⟩
  · show _ ∈ s.wr
    rw [wr, wr₁, hp.wr]
    simp only [pWb, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [Lay.buf, play, Lay.size]
    · exact absurd rfl hi1
    · simp [Lay.buf, play, Lay.size]
  · show _ ∈ s.rd ++ s.wr
    rw [rd, rd₁, wr, wr₁, hp.rd, hp.wr]
    rcases (by omega_using [hi, hi1] : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;> simp [Lay.buf, play, Lay.size]
  · rw [m]
    have e : (play p k STK σ).A 2 0 = aKey σ := BitVec.add_zero _
    rw [e]
    refine Proof.MlKem.bytesAt_frame fr (fun r hr => ?_) (by have := hp.f_k; omega_using [this])
    rw [List.mem_singleton] at hr; subst hr
    exact hp.d_kc.sub_right (Offset.sub_base _ (by omega_using [hscr]))

theorem pro_piece (hSTK : 1168 ≤ STK) :
    PP p k STK (fun σ s => s = σ) (fun σ s => PC p k STK σ s ∧ s.gpr .s4 = 1) (.block pro) :=
  ⟨fun σ s hp hs => by subst hs; exact pro_ok F hSTK hp,
    Sample.taint_block [.a0, .a1, .a2] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      subst h₁ h₂; exact pub.1)
      (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
      subst h₁ h₂
      obtain ⟨-, -, e0, e1, e2⟩ := pub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [e0, e1, e2]) (by taint_decide)⟩

/-! ## The start -/

omit F in
/-- Bytes of the key. -/
theorem key_slice {σ s : State} (h : PC p k STK σ s) {o l : Nat} (hl : o + l ≤ k.len p) :
    bytesAt s.mem ((play p k STK σ).A 2 o) l = ((keyOf p k σ).drop o).take l := by
  have e := h.key
  simp only [Lay.A, BitVec.add_zero] at e ⊢
  rw [← e, Proof.MlKem.bytesAt_slice _ _ hl]

omit F in
theorem key_in {o l : Nat} (hl : o + l ≤ k.len p) (ho : o < 2 ^ 31 - 2048) (σ : State) :
    PtrIn (play p k STK σ) (.s10, o) l :=
  ⟨vptr_ok rfl ho, by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 2 < 5 by decide⟩, hl⟩⟩

theorem start_piece : PP p k STK (fun σ s => PC p k STK σ s ∧ s.gpr .s4 = 1) (Core p k STK 0 0 0 0) (start p k) := by
  obtain ⟨h1, h2⟩ := rows_kb (p := p) (k := k)
  have hkl := F.kl
  have hkb := F.kb
  have po : ∀ σ, PtrIn (play p k STK σ) (.s9, 0) (k.len p) := fun σ => ⟨vptr_ok rfl (by decide), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 3 < 5 by decide⟩, by show 0 + k.len p ≤ keyB p k; omega_using [h2]⟩⟩
  have pk : ∀ σ, PtrIn (play p k STK σ) (.s10, 0) (k.len p) := key_in (Nat.le_of_eq (Nat.zero_add _)) (by decide)
  have hn : k.len p < 2 ^ 31 - 2048 := by omega_using [h2, hkb]
  unfold start
  refine Piece.seq (J := fun σ s => (PC p k STK σ s ∧ s.gpr .s4 = 1) ∧
      bytesAt s.mem ((play p k STK σ).A 3 0) (k.len p) = keyOf p k σ)
    ⟨fun σ s _ ⟨h, h4⟩ => ?_, rel2 (fun _ _ h => h.1) fun σ => copyN_two (pk σ).1 (po σ).1 hn⟩
    ⟨fun σ s _ ⟨⟨h, h4⟩, he⟩ => ?_, rel4 (fun _ _ h => h.1.1) (by taint_decide)⟩
  · exact WP.mono (copyN_site h.site (pk σ) (po σ) (by decide) (by omega_using [hkl]) hn
      (sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (inB_le (pk σ)) (inB_le (po σ)) (.inl (by decide))))
      fun s' ⟨hk, hb⟩ => ⟨⟨h.keepW (sep1 (sepB_of (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) (Nat.le_trans (by decide) F.scr) (inB_le (po σ)) (.inl (by decide))))
        (sep1 (sepB_of (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) (inB_le (pk σ)) (inB_le (po σ)) (.inl (by decide))))
        (fun w hw => by rw [List.mem_singleton.mp hw]; exact (by decide : 3 ∈ pWb)) hk, (hk.cs .s4 (by decide)).trans h4⟩, hb.trans h.key⟩
  · have hS : oSB + 32 ≤ (psz p k STK).getD 0 0 := Nat.le_trans (by decide) F.scr
    refine WP.mono (copyS h.site (sb := .s10) (so := 0) (db := .s11) (dO := oSB) (len := 32)
      (key_in (by omega_using [hkl]) (by decide) σ) (scr_in F.scr σ (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (sepB_of (show 2 < 5 by decide) (show 0 < 5 by decide) (by show 0 + 32 ≤ k.len p; omega_using [hkl])
        hS (.inl (by decide))))
      fun s' ⟨hk, hb⟩ => ?_
    refine ⟨h.keepW (sep1 (sepB_of (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) (Nat.le_trans (by decide) F.scr) hS (.inr (by decide))))
        (sep1 (sepB_of (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) (inB_le (pk σ)) hS (.inl (by decide))))
        (fun w hw => by rw [List.mem_singleton.mp hw]; decide) hk,
      ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    · exact (bytes_keepW h.site.ok hk.frame (i := 3) (o := 0) (l := k.len p)
        (sep1 (sepB_of (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) (inB_le (po σ)) hS (.inl (by decide)))) (by decide) (by omega_using [hn])).trans he
    · refine hb.trans ((key_slice h (o := 0) (l := 32) (by omega_using [hkl])).trans ?_)
      rw [List.drop_zero]; rfl
    · rw [hk.cs .s4 (by decide), h4, bit, ite_eq_left (allF_zero p _)]

/-! ## The polynomial a row begins with -/

omit F in
/-- The seed and the primitives' working space may be written. -/
theorem safe_sc {N o l : Nat} (h1 : 952 ≤ o) (h2 : o + l ≤ 1288 ∨ 1368 ≤ o) (h3 : o + l ≤ 13312) :
    Safe p k STK N (tri (sc o) l) := .inl ⟨rfl, h1, h2, h3⟩

omit F in
theorem safe_stk {N : Nat} : Safe p k STK N (1, 0, STK) := .inr (.inl rfl)

section
variable {P : Prims} {S : Nat} (hP : PrepOk P S) (hS : S ≤ STK)
include hP hS

theorem unpack_piece {r e g : Nat} (hr : r < p.k) :
    PP p k STK (Core p k STK ((p.ℓ + 1) * r) e g r)
      (Made p k STK (fun σ => keyPoly0 p k (keyOf p k σ) r) ((p.ℓ + 1) * r) e g r) (unpack P p k r) := by
  have pB : ∀ σ, PtrIn (play p k STK σ) (sc (oP 0)) 1024 := fun σ => scr_in F.scr σ (by decide)
  have sf : ∀ v ∈ [tri (sc (oP 0)) 1024, (1, 0, STK)], Safe p k STK ((p.ℓ + 1) * r) v := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [safe_sc (by decide) (by decide) (by decide), safe_stk]
  have hb := F.kb
  obtain ⟨-, h2⟩ := rows_kb (p := p) (k := k)
  cases k with
  | verifying =>
    have hv : 32 + 320 * r + 320 ≤ KeyKind.len p .verifying := by
      have := F.pk; show _ ≤ p.pkLen; omega_using [this, hr]
    have pv := fun σ => key_in (STK := STK) hv (by omega_using [hv, h2, hb]) σ
    have m : ∀ σ, KeyGen.T1Ok (play p .verifying STK σ) pWb (.s10, 32 + 320 * r) (sc (oP 0)) := fun σ =>
      ⟨pv σ, pB σ, by decide, sepB_of (show 2 < 5 by decide) (show 0 < 5 by decide) (inB_le (pv σ)) (inB_le (pB σ)) (.inl (show (2 : Nat) ≠ 0 by decide)),
        by decide⟩
    refine ⟨fun σ s _ h => KeyGen.t1_ok hP.unpackT1 h.pc.site hS (m σ) fun s' hk out => ⟨h.keep F sf hk (Nat.le_refl _), ?_⟩,
      rel2 (fun _ _ h => h.pc) fun σ => KeyGen.t1_tr hP.unpackT1 hS (m σ) fun _ _ h => h⟩
    have e : bytesAt s.mem (lpa (play p .verifying STK σ) (.s10, 32 + 320 * r)) 320 = _ := key_slice h.pc hv
    rw [e] at out
    exact out
  | signing =>
    have hv : t0Off p r + 416 ≤ KeyKind.len p .signing := by
      have := F.sk; show _ ≤ p.skLen; simp only [t0Off] at this ⊢; omega_using [this, hr]
    have pv := fun σ => key_in (STK := STK) hv (by omega_using [hv, h2, hb]) σ
    have m : ∀ σ, KeyGen.BuOk (play p .signing STK σ) pWb (.s10, t0Off p r) 416 4095 4096 (sc (oP 0)) := fun σ =>
      ⟨pv σ, pB σ, by decide, sepB_of (show 2 < 5 by decide) (show 0 < 5 by decide) (inB_le (pv σ)) (inB_le (pB σ)) (.inl (show (2 : Nat) ≠ 0 by decide)),
        by decide, by decide, by decide, by decide⟩
    refine ⟨fun σ s _ h => KeyGen.bu_ok hP.bitUnpack h.pc.site hS (m σ) fun s' hk out => ⟨h.keep F sf hk (Nat.le_refl _), ?_⟩,
      rel2 (fun _ _ h => h.pc) fun σ => KeyGen.bu_tr hP.bitUnpack hS (m σ) fun _ _ h => h⟩
    have e : bytesAt s.mem (lpa (play p .signing STK σ) (.s10, t0Off p r)) 416 = _ := key_slice h.pc hv
    rw [e] at out
    exact out

theorem ntt_piece {N e g t : Nat} {f : State → Poly} :
    PP p k STK (Made p k STK f N e g t) (Made p k STK (fun σ => ntt (f σ)) N e g t) (nttAt P (sc (oP 0))) := by
  have m : ∀ σ, KeyGen.IpOk (play p k STK σ) pWb (sc (oP 0)) (sc oSS) := fun σ =>
    ⟨scr_in F.scr σ (by decide), scr_in F.scr σ (by decide), by decide, by decide,
      sepB_of (show 0 < 5 by decide) (show 0 < 5 by decide) (inB_le (scr_in F.scr σ (by decide)))
        (inB_le (scr_in F.scr σ (by decide))) (.inr (by decide)), by decide, by decide⟩
  refine ⟨fun σ s _ h => KeyGen.ip_ok hP.ntt h.1.pc.site hS (m σ) h.2.1 fun s' hk out => ⟨h.1.keep F (fun v hv => ?_) hk (Nat.le_refl _), ?_⟩,
    rel_of (Q := fun x y => ∃ σ, Two (play p k STK σ) pWb STK x y ∧ Reduced x.mem (pM p k STK σ) ∧ Reduced y.mem (pM p k STK σ))
      (RelCT.exists_ fun σ => KeyGen.ip_tr hP.ntt hS (m σ) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, two_of pub h₁.1.pc h₂.1.pc, h₁.2.1, by rw [pM, play_pub pub]; exact h₂.2.1⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [safe_sc (by decide) (by decide) (by decide), safe_sc (by decide) (by decide) (by decide), safe_stk]
  · have e : Proof.MlDsa.polyAt s.mem (lpa (play p k STK σ) (sc (oP 0))) = f σ := h.2.2
    rw [e] at out
    exact out

omit hP hS in
theorem out0_piece {r e g : Nat} (hr : r < p.k) :
    PP p k STK (Made p k STK (fun σ => keyPoly p k (keyOf p k σ) r) ((p.ℓ + 1) * r) e g r)
      (Core p k STK ((p.ℓ + 1) * r + 1) e g (r + 1)) (out p k ((p.ℓ + 1) * r)) := by
  have hj := slot_le (k := k) hr (c := 0) (Nat.zero_le _)
  refine ⟨fun σ s _ h => WP.mono (out_ok F h.1 (Nat.le_refl _) hj) fun s' ⟨h', hf⟩ => { h' with polys := fun r' hr' => ?_ },
    rel2 (fun _ _ h => h.1.pc) fun σ => out_two F hj σ⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hlt | rfl
  · exact h'.polys r' hlt
  · exact ⟨hr, Nat.lt_succ_self _, hf _ h.2⟩

/-! ## An entry of `Â` -/

omit hP hS in
theorem seed_ok {N e g t r c : Nat} {σ s : State} (hr : r < 8) (hc : c < 8) (h : Core p k STK N e g t σ s) :
    WP isa (.block (setB (sc (oSB + 32)) c ++ setB (sc (oSB + 33)) r)) s fun s' => Core p k STK N e g t σ s' ∧
      bytesAt s'.mem ((play p k STK σ).A 0 oSB) 34 = aSeed (keyOf p k σ) r c := by
  have sb : ∀ {o : Nat}, 952 ≤ o → o + 1 ≤ 1288 → ∀ v ∈ [tri (sc o) 1], Safe p k STK N v := fun h1 h2 v hv => by
    rw [List.mem_singleton.mp hv]; exact safe_sc h1 (.inl h2) (by omega_using [h2])
  refine WP.block_append (WP.mono (setB_ok h.pc.site (q := sc (oSB + 32)) (scr_in F.scr σ (by decide)) (by decide) (by decide)
    (v := c) (by omega_using [hc])) fun s₁ ⟨k₁, b₁⟩ => ?_)
  have h₁ := h.keep F (sb (by decide) (by decide)) k₁ (Nat.le_refl _)
  refine WP.mono (setB_ok h₁.pc.site (q := sc (oSB + 33)) (scr_in F.scr σ (by decide)) (by decide) (by decide)
    (v := r) (by omega_using [hr])) fun s₂ ⟨k₂, b₂⟩ => ?_
  have h₂ := h₁.keep F (sb (by decide) (by decide)) k₂ (Nat.le_refl _)
  refine ⟨h₂, ?_⟩
  have hsz : ∀ {o l : Nat}, o + l ≤ 13312 → o + l ≤ (psz p k STK).getD 0 0 := fun h => Nat.le_trans h F.scr
  have b₁' := (bytes_keepW h₁.pc.site.ok k₂.frame (i := 0) (o := oSB + 32) (l := 1)
    (sep1 (sepB_of (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) (hsz (by decide)) (hsz (by decide)) (.inr (by decide)))) (by decide) (by decide)).trans b₁
  rw [show (34 : Nat) = 32 + 1 + 1 from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, h₂.seed,
    show aSeed (keyOf p k σ) r c = _ from Proof.MlDsa.KeyGen.seedA_eq (vRho (keyOf p k σ)) r c, List.append_assoc]
  refine congrArg _ ?_
  have e2 : bytesAt s₂.mem ((play p k STK σ).A 0 (oSB + 33)) 1 = [BitVec.ofNat 8 r] := b₂
  simp only [Lay.A, BitVec.add_assoc, ← BitVec.ofNat_add] at b₁' e2 ⊢
  rw [b₁', e2]; rfl

omit hP hS in
theorem seed_piece {N e g t r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    PP p k STK (Core p k STK N e g t) (fun σ s => Core p k STK N e g t σ s ∧
      bytesAt s.mem ((play p k STK σ).A 0 oSB) 34 = aSeed (keyOf p k σ) r c)
      (.block (setB (sc (oSB + 32)) c ++ setB (sc (oSB + 33)) r)) := by
  have hr8 : r < 8 := Nat.lt_of_lt_of_le hr F.k8.2
  have hc8 : c < 8 := Nat.lt_of_lt_of_le hc (Nat.le_trans F.l7.2 (by decide))
  exact ⟨fun σ s _ h => seed_ok F hr8 hc8 h, rel2 (fun _ _ h => h.pc) fun σ =>
    taint31 (fun _ _ h => h) (Verify.vsetB2_taint c hc8 r hr8)⟩

/-- An entry sampled in `scratch`, and the sampler's result in `a0`. -/
abbrev Rn (N e g t r c : Nat) (σ s : State) : Prop :=
  Core p k STK N e g t σ s ∧ zx (s.gpr .a0) = bit (Full (aSeed (keyOf p k σ) r c)) ∧
    (Full (aSeed (keyOf p k σ) r c) → PolyIs s.mem (pM p k STK σ) (ent (aSeed (keyOf p k σ) r c)))

theorem rej_piece {N e g t r c : Nat} :
    PP p k STK (fun σ s => Core p k STK N e g t σ s ∧
      bytesAt s.mem ((play p k STK σ).A 0 oSB) 34 = aSeed (keyOf p k σ) r c)
      (Rn (p := p) (k := k) (STK := STK) N e g t r c) (rejNttAt P (sc (oP 0))) := by
  have m : ∀ σ, KeyGen.RnOk (play p k STK σ) pWb (sc oSB) (sc (oP 0)) (sc oSS) := fun σ =>
    have i : ∀ {o l : Nat}, o + l ≤ 13312 → PtrIn (play p k STK σ) (sc o) l := fun h => scr_in F.scr σ h
    have d : ∀ {o l o' l' : Nat}, o + l ≤ 13312 → o' + l' ≤ 13312 → o + l ≤ o' ∨ o' + l' ≤ o →
        sepB (psz p k STK) (tri (sc o) l) (tri (sc o') l') = true := fun h1 h2 h3 =>
      sepB_of (show 0 < 5 by decide) (show 0 < 5 by decide) (Nat.le_trans h1 F.scr) (Nat.le_trans h2 F.scr) (.inr h3)
    ⟨i (by decide), i (by decide), i (by decide), by decide, by decide, d (by decide) (by decide) (by decide),
      d (by decide) (by decide) (by decide), d (by decide) (by decide) (by decide), by decide, by decide⟩
  refine ⟨fun σ s _ ⟨h, hsd⟩ => ?_, rel_of (Q := fun x y => ∃ σ, Two (play p k STK σ) pWb STK x y ∧
      bytesAt x.mem ((play p k STK σ).A 0 oSB) 34 = bytesAt y.mem ((play p k STK σ).A 0 oSB) 34)
      (RelCT.exists_ fun σ => KeyGen.rn_tr hP.rejNtt hS (m σ) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, two_of pub h₁.1.pc h₂.1.pc, by
        rw [h₁.2, play_pub pub, h₂.2, aSeed, aSeed, pub.2.1]⟩⟩
  have hs := h.pc.site
  obtain ⟨stk, hstk, hver, hret⟩ := hP.rej
  obtain ⟨c1, c2⟩ := KeyGen.rn_cov hs (m σ)
  have hv : ∀ s₀, (Proof.MlDsa.rejNTTContract RISCV64.abi stk).pre s₀ → ∃ t s', Exec isa P.rejNtt s₀ t s' ∧
      abiPreserved s₀ s' ∧ ((Proof.MlDsa.rejNTTContract RISCV64.abi stk).post s₀ s' ∧
        s'.gpr .a0 = bit (Full (bytesAt s₀.mem (s₀.gpr .a0) 34))) := fun s₀ h₀ => by
    obtain ⟨t, s', e, ha, hp⟩ := hver.1 s₀ h₀
    exact ⟨t, s', e, ha, hp, hret s₀ t s' h₀ e⟩
  refine KeyGen.callV (k := { Proof.MlDsa.rejNTTContract RISCV64.abi stk with
      post := fun s₀ s' => (Proof.MlDsa.rejNTTContract RISCV64.abi stk).post s₀ s' ∧
        s'.gpr .a0 = bit (Full (bytesAt s₀.mem (s₀.gpr .a0) 34)) }) hv
    (hs.depth hP.rejNtt.stack hS) (m σ).hg (KeyGen.rn_preS hs (Nat.le_trans hstk hS) (m σ)) c1 c2
    fun s' hk ⟨hp, hx⟩ => ?_
  replace hk := hs.keptW [tri (sc (oP 0)) 1024, tri (sc oSS) 2048] (Nat.le_trans hP.rejNtt.stack hS) hk
  obtain ⟨g3, g4, -⟩ := KeyGen.rn_vg hs (m σ) (KeyGen.rnRd (play p k STK σ) (sc oSB)) (KeyGen.rnWr (play p k STK σ) (sc (oP 0)) (sc oSS))
  have hq := KeyGen.rejNtt_post hp
  rw [State.withRegions_mem, State.withRegions_gpr, g3, g4, KeyGen.view_glue_mem] at hq
  rw [g3, KeyGen.view_glue_mem, State.withRegions_gpr] at hx
  have esd : bytesAt s.mem (lpa (play p k STK σ) (sc oSB)) 34 = aSeed (keyOf p k σ) r c := hsd
  rw [esd] at hq hx
  refine ⟨h.keep F (fun v hv => ?_) hk (Nat.le_refl _), by rw [hx, zx_bit], fun hf => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | rfl
    exacts [safe_sc (by decide) (by decide) (by decide), safe_sc (by decide) (by decide) (by decide), safe_stk]
  · have e1 : (s'.gpr .a0).setWidth 32 = 1 := by rw [hx, bit, ite_eq_left hf]; rfl
    refine ⟨hq.1 e1, ?_⟩
    rcases hq.2 with ⟨-, b, hb⟩ | ⟨e0, -⟩
    · exact hf.eq hb
    · rw [e1] at e0; exact absurd e0 (by decide)

omit F hP hS in
theorem full_eq {r c : Nat} (hc : c < p.ℓ) (key : List Byte) : Full (eSeed p key (p.ℓ * r + c)) = Full (aSeed key r c) := by
  rw [eSeed, (entry_eq hc).1, (entry_eq hc).2]

omit F hP hS in
theorem and_piece {N t r c : Nat} (hc : c < p.ℓ) :
    PP p k STK (Rn (p := p) (k := k) (STK := STK) N (p.ℓ * r + c) (p.ℓ * r + c) t r c) (fun σ s =>
      Core p k STK N (p.ℓ * r + c) (p.ℓ * r + c + 1) t σ s ∧
        (Full (aSeed (keyOf p k σ) r c) → PolyIs s.mem (pM p k STK σ) (ent (aSeed (keyOf p k σ) r c))))
      (.block and24) := by
  refine ⟨fun σ s _ ⟨h, ha, hf⟩ => WP.mono (and24_ok s) fun s' ⟨_, e24, hr⟩ => ⟨⟨h.pc.regs2 hr, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
    rel4 (fun _ _ h => h.1.pc) (by taint_decide)⟩
  · rw [hr.mem]; exact h.enc
  · rw [hr.mem]; exact h.seed
  · rw [e24, h.s4, ha]
    exact bit_and ⟨fun ⟨a, b⟩ => allF_succ.mp ⟨a, (full_eq hc _).mpr b⟩,
      fun a => ⟨(allF_succ.mpr a).1, (full_eq hc _).mp (allF_succ.mpr a).2⟩⟩
  · rw [hr.mem]; exact h.polys
  · rw [hr.mem]; exact h.mats
  · rw [hr.mem]; exact hf

omit hP hS in
theorem outA_piece {t r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    PP p k STK (fun σ s => Core p k STK ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (p.ℓ * r + c + 1) t σ s ∧
        (Full (aSeed (keyOf p k σ) r c) → PolyIs s.mem (pM p k STK σ) (ent (aSeed (keyOf p k σ) r c))))
      (Core p k STK ((p.ℓ + 1) * r + (c + 1) + 1) (p.ℓ * r + c + 1) (p.ℓ * r + c + 1) t)
      (out p k ((p.ℓ + 1) * r + (c + 1))) := by
  have hj := slot_le (k := k) hr (c := c + 1) hc
  refine ⟨fun σ s _ ⟨h, hf⟩ => WP.mono (out_ok F h (Nat.le_refl _) hj) fun s' ⟨h', ho⟩ =>
      { h' with mats := fun r' hr' c' hc' he => ?_ },
    rel2 (fun _ _ h => h.1.pc) fun σ => out_two F hj σ⟩
  rcases (by omega_using [he] : p.ℓ * r' + c' < p.ℓ * r + c ∨ p.ℓ * r' + c' = p.ℓ * r + c) with hlt | heq
  · obtain ⟨g1, g2⟩ := h'.mats r' hr' c' hc' hlt
    exact ⟨g1, fun ha => g2 (allF_succ.mpr ha).1⟩
  · obtain rfl : r' = r := by rw [← (entry_eq (r := r') hc').1, heq, (entry_eq hc).1]
    obtain rfl : c' = c := by rw [← (entry_eq (r := r') hc').2, heq, (entry_eq hc).2]
    exact ⟨Nat.lt_succ_self _, fun ha => ho _ (hf ((full_eq hc _).mp (allF_succ.mpr ha).2))⟩

theorem sample_piece {t r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    PP p k STK (Core p k STK ((p.ℓ + 1) * r + (c + 1)) (p.ℓ * r + c) (p.ℓ * r + c) t)
      (Core p k STK ((p.ℓ + 1) * r + (c + 1) + 1) (p.ℓ * r + c + 1) (p.ℓ * r + c + 1) t) (sample P p k (p.ℓ * r + c)) := by
  unfold sample
  rw [(entry_eq hc).1, (entry_eq hc).2]
  exact (seed_piece F hr hc).seq ((rej_piece F hP hS).seq ((and_piece hc).seq (outA_piece F hr hc)))

/-! ## The rows -/

theorem row_piece {r : Nat} (hr : r < p.k) :
    PP p k STK (Core p k STK ((p.ℓ + 1) * r) (p.ℓ * r) (p.ℓ * r) r)
      (Core p k STK ((p.ℓ + 1) * (r + 1)) (p.ℓ * (r + 1)) (p.ℓ * (r + 1)) (r + 1)) (row P p k r) := by
  have hn := ntt_piece F (N := (p.ℓ + 1) * r) (e := p.ℓ * r) (g := p.ℓ * r) (t := r) (f := fun σ => keyPoly0 p k (keyOf p k σ) r) hP hS
  simp only [keyPoly_eq] at hn
  refine (unpack_piece F hP hS hr).seq (hn.seq ((out0_piece F hr).seq ?_))
  refine (Piece.seqR (I := fun e => Core p k STK ((p.ℓ + 1) * r + (e - p.ℓ * r + 1)) e e (r + 1)) p.ℓ (p.ℓ * r) fun e h1 h2 => ?_).mono
    (fun _ _ _ h => by rw [Nat.sub_self, Nat.zero_add]; exact h) fun _ _ _ h => ?_
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h := sample_piece F hP hS (t := r + 1) hr (c := c) (by omega_using [h2])
    rw [Nat.add_sub_cancel_left, show p.ℓ * r + c + 1 - p.ℓ * r + 1 = c + 1 + 1 by omega_using []]
    exact h
  · rw [Nat.add_sub_cancel_left] at h
    rw [Nat.mul_succ, Nat.mul_succ]
    exact h

end

/-! ## The flag -/

/-- What the functions leave, before the epilogue: the matrix key. -/
structure Fin (p : Params) (k : KeyKind) (STK : Nat) (σ s : State) : Prop where
  pc : PC p k STK σ s
  done : Prepared p k (keyOf p k σ) s.mem ((play p k STK σ).A 3 0)

omit F in
/-- Eight bytes, the first the low byte of `v` and the others 0. -/
theorem flag_bytes {P : Prop} [Decidable P] {m : Mem} {a : Addr} (h0 : m a = (bit P).setWidth 8)
    (h : ∀ i < 7, m (a + BitVec.ofNat 64 (i + 1)) = 0) : m.readW a 64 = bit P := by
  have : m.read a 8 = bit P := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    match i, hi with
    | 0, _ => rw [BitVec.add_zero, h0]; unfold bit; split <;> decide
    | i + 1, hi =>
      rw [h i (by omega_using [hi])]
      unfold bit
      split
      · exact (by decide +kernel : ∀ i < 7, (0 : BitVec 8) = (1 : BitVec 64).extractLsb' (8 * (i + 1)) 8) i (by omega_using [hi])
      · exact (by decide +kernel : ∀ i < 7, (0 : BitVec 8) = (0 : BitVec 64).extractLsb' (8 * (i + 1)) 8) i (by omega_using [hi])
  rw [Mem.readW, this]; exact BitVec.setWidth_eq _

omit F in
theorem flag_taint (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ hc, (VG.RISCV64.taint.check
    (Taint.ofRegs [.s8, .s9, .s10, .s11]) (.block (flag p k)) hc).isSome = true := by
  rcases hp3 with rfl | rfl | rfl <;> cases k <;> exact ⟨_, by taint_decide⟩

omit F in
theorem write1 (m : Mem) (a x : Addr) (b : BitVec (8 * 1)) : m.write a 1 b x = if x = a then b else m x := by
  have h := VG.WriteBytes.writeW8_apply m a x b
  simp only [Mem.writeW, BitVec.setWidth_eq] at h
  exact h

omit F in
theorem flag_block {s : State} {a : Addr} (ha : s.gpr .s9 + BitVec.ofNat 64 (k.len p) = a) (hl : k.len p < 2 ^ 31 - 2048)
    (hw : ∀ i < 8, InRegions s.wr (a + BitVec.ofNat 64 i) 1) :
    WP isa (.block (flag p k)) s fun s' => (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ Frame [⟨a, 8⟩] s.mem s'.mem ∧ s'.mem a = (s.gpr .s4).setWidth 8 ∧
      ∀ i < 7, s'.mem (a + BitVec.ofNat 64 (i + 1)) = 0 := by
  unfold flag
  rw [WP.block_append_iff]
  refine WP.mono (KeyGen.arg_ok .a1 (a := .ptr (.s9, k.len p)) (vptr_ok rfl hl) (fun q e => by cases e; exact (by decide : Reg.s9 ≠ Reg.a1)) s)
    fun s₁ e₁ => ?_
  subst e₁
  have e : KeyGen.argVal s (.ptr (.s9, k.len p)) = a := ha
  rw [e]
  obtain w0 := hw 0 (by decide)
  obtain w1 := hw 1 (by decide)
  obtain w2 := hw 2 (by decide)
  obtain w3 := hw 3 (by decide)
  obtain w4 := hw 4 (by decide)
  obtain w5 := hw 5 (by decide)
  obtain w6 := hw 6 (by decide)
  obtain w7 := hw 7 (by decide)
  rw [BitVec.add_zero] at w0
  mrun [w0, w1, w2, w3, w4, w5, w6, w7]
  refine ⟨fun r hr => ?_, fun x hx => ?_, ?_, fun i hi => ?_⟩
  · have h1 : r ≠ .t0 := fun e => by subst e; simp [preserved] at hr
    have h2 : r ≠ .a1 := fun e => by subst e; simp [preserved] at hr
    simp only [h1, h2, ite_false]
  · have hne : ∀ i < 8, x ≠ a + BitVec.ofNat 64 i := fun i hi e =>
      hx _ (List.mem_singleton_self _) (by rw [e]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
    have h0 := hne 0 (by decide)
    rw [BitVec.add_zero] at h0
    simp only [write1, h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide), hne 5 (by decide),
      hne 6 (by decide), hne 7 (by decide), ite_false]
  · simp [write1]
  · rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [write1]

theorem flag_piece (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PP p k STK (Core p k STK ((p.ℓ + 1) * p.k) (p.ℓ * p.k) (p.ℓ * p.k) p.k) (Fin p k STK) (.block (flag p k)) := by
  obtain ⟨h1, h2⟩ := rows_kb (p := p) (k := k)
  have hkb := F.kb
  refine ⟨fun σ s _ h => ?_, rel4 (fun _ _ h => h.pc) (flag_taint hp3).choose_spec⟩
  have hs := h.pc.site
  have hL := hs.ok
  have pf : PtrIn (play p k STK σ) (.s9, k.len p) 8 := ⟨vptr_ok rfl (by omega_using [h2, hkb]), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 3 < 5 by decide⟩, h2⟩⟩
  refine WP.mono (flag_block (a := (play p k STK σ).A 3 (k.len p)) (by rw [hs.s9]) (by omega_using [h2, hkb]) fun i hi =>
    hs.cwE pf (show 3 ∈ pWb by decide) _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩)
    fun s' ⟨cs, sp, rd, wr, fr, b0, b1⟩ => ?_
  have hk : Kept ((play p k STK σ).RL [(3, k.len p, 8)]) s s' := ⟨cs, sp, rd, wr, fr⟩
  have hsz : (psz p k STK).getD 3 0 = keyB p k := rfl
  have hall : p.ℓ * p.k = p.k * p.ℓ := Nat.mul_comm _ _
  have ad : ∀ o, (play p k STK σ).A 3 0 + BitVec.ofNat 64 o = (play p k STK σ).A 3 o := fun o => by
    simp only [Lay.A, BitVec.add_zero]
  have sp3 : ∀ {o l : Nat}, o + l ≤ keyB p k → o + l ≤ k.len p ∨ k.len p + 8 ≤ o →
      sepAll (psz p k STK) (3, o, l) [(3, k.len p, 8)] = true := fun h3 h4 =>
    sep1 (sepB_of (show 3 < 5 by decide) (show 3 < 5 by decide) h3 h2 (.inr h4))
  refine ⟨h.pc.keepW (sep1 (sepB_of (show 0 < 5 by decide) (show 3 < 5 by decide) (Nat.le_trans (by decide) F.scr) h2 (.inl (by decide))))
    (sep1 (sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (Nat.le_of_eq (Nat.zero_add _)) h2 (.inl (by decide))))
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact (by decide : 3 ∈ pWb)) hk,
    Prepared.of ?_ ?_ (fun r hr => ?_) fun ha r hr c hc => ?_⟩
  · exact (bytes_keepW hL hk.frame (i := 3) (o := 0) (l := k.len p) (sp3 (by omega_using [h2]) (.inl (by omega_using []))) (by decide)
      (by omega_using [h2, hkb])).trans h.enc
  · rw [matrixKeyFlag, ad]
    refine (flag_bytes (P := AllF p (keyOf p k σ) (p.ℓ * p.k)) (by rw [b0, h.s4]) b1).trans ?_
    rw [keyF, ← hall]; rfl
  · rw [ad]
    have hle := slot_le (k := k) hr (c := 0) (Nat.zero_le _)
    exact polyIs_keepW hL hk.frame (sp3 hle (.inr (by omega_using [h1]))) (by decide) rfl (h.polys r hr).2.2
  · rw [ad]
    have hle := slot_le (k := k) hr (c := c + 1) hc
    exact polyIs_keepW hL hk.frame (sp3 hle (.inr (by omega_using [h1]))) (by decide) rfl
      ((h.mats r hr c hc (by rw [hall]; exact entry_lt hr hc)).2 (by rw [hall]; exact ha))

/-! ## The epilogue -/

theorem end_piece : PP p k STK (Fin p k STK)
    (fun σ s => RISCV64.target.abiPreserved σ s ∧ Prepared p k (keyOf p k σ) s.mem (aOut σ)) (.block topEnd) := by
  refine ⟨fun σ s _ ⟨h, hd⟩ => ?_, rel4 (fun _ _ h => h.pc) (by taint_decide)⟩
  have hs := h.site
  refine WP.mono (topEnd_ok hs.s11 hs.al0 h.sav (fun o h₁ h₂ => mem_rd_wr' ((hs.cwE (scr_in (l := 8) F.scr σ (o := o)
      (by omega_using [h₂])) (show 0 ∈ pWb by decide)) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)) h.pres)
    fun s' ⟨pr, lr, _, m, sp', _, _⟩ => ⟨⟨pr, sp'.trans h.sp, lr⟩, ?_⟩
  rw [m]
  have e : (play p k STK σ).A 3 0 = aOut σ := BitVec.add_zero _
  rw [← e]; exact hd

/-! ## The functions -/

theorem prepare_piece {P : Prims} {S : Nat} (hP : PrepOk P S) (hS : S ≤ STK) (hSTK : 1168 ≤ STK)
    (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PP p k STK (fun σ s => s = σ)
      (fun σ s => RISCV64.target.abiPreserved σ s ∧ Prepared p k (keyOf p k σ) s.mem (aOut σ)) (prepare P p k) := by
  refine (pro_piece F hSTK).seq ((start_piece F).seq (Piece.seq ((Piece.seqR
    (I := fun r => Core p k STK ((p.ℓ + 1) * r) (p.ℓ * r) (p.ℓ * r) r) p.k 0
    fun r _ hr => row_piece F hP hS (by omega_using [hr])).mono (fun _ _ _ h => h) fun _ _ _ h => ?_)
    ((flag_piece F hp3).seq (end_piece F))))
  rw [Nat.zero_add] at h; exact h

end

/-! ## The contracts -/

section
variable {p : Params}

theorem pub_pre_of {n : Nat} {σ : State} (h : (publicContract p RISCV64.abi (n + 1)).pre σ) : PPre p .verifying (n + 1) σ := by
  sig_pre [publicContract, preparePublicKeyMatrixSig, RISCV64.abi, RISCV64.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13.1, h13.2⟩

theorem sec_pre_of {n : Nat} {σ : State} (h : (secretContract p RISCV64.abi (n + 1)).pre σ) : PPre p .signing (n + 1) σ := by
  sig_pre [secretContract, prepareSecretKeyMatrixSig, RISCV64.abi, RISCV64.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13.1, h13.2⟩

theorem pub_pub_of {n : Nat} {σ₁ σ₂ : State} (h : (publicContract p RISCV64.abi n).pub σ₁ σ₂) : PPub p .verifying σ₁ σ₂ := by
  sig_pub [publicContract, preparePublicKeyMatrixSig, RISCV64.abi, RISCV64.argRegs] at h
  obtain ⟨e₁, el, e₂, e₃, e₄⟩ := h
  exact ⟨e₁, congrArg vRho (Proof.MlDsa.KeyGen.leakBytes_inj el), e₂, e₃, e₄⟩

theorem sec_pub_of {n : Nat} {σ₁ σ₂ : State} (h : (secretContract p RISCV64.abi n).pub σ₁ σ₂) : PPub p .signing σ₁ σ₂ := by
  sig_pub [secretContract, prepareSecretKeyMatrixSig, RISCV64.abi, RISCV64.argRegs] at h
  obtain ⟨e₁, el, e₂, e₃, e₄⟩ := h
  exact ⟨e₁, Proof.MlDsa.KeyGen.leakBytes_inj el, e₂, e₃, e₄⟩

/-- A state that satisfies the contracts' preconditions, with a key of `kl` bytes and `ol` of `prepared`. -/
def prepSat (p : Params) (kl ol : Nat) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x10000 | .a2 => 0x40000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, kl⟩]
  wr := [⟨0x10000, ol⟩, ⟨0x40000, scrLen p⟩]

/-- `vg_mldsa{44,65,87}_prepare_verifying_key_matrix`, with the primitives `P`, is verified against `publicContract`. -/
theorem public_verified {P : Prims} (hP : PrepOk P 1168) (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Verified RISCV64.target (prepare P p .verifying) (publicContract p RISCV64.abi 1168) := by
  have hk := prepare_piece (PF.of hp3 .verifying) hP (Nat.le_refl _) (Nat.le_refl _) hp3
  refine ⟨fun s hs => WP.mono (hk.ok s s (pub_pre_of hs) rfl) fun s' ⟨ha, h⟩ => ⟨ha, ?_⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ =>
      relStart hk.tr s₁ s₂ t₁ t₂ s₁' s₂' (pub_pre_of h₁) (pub_pre_of h₂) (pub_pub_of hpub) e₁ e₂,
    prepSat p p.pkLen (matrixPublicKeyBytes p), ?_⟩
  · sig_post [publicContract, preparePublicKeyMatrixSig, RISCV64.abi, RISCV64.argRegs]
    exact h
  · rcases hp3 with rfl | rfl | rfl <;>
      sig_sat_check [publicContract, preparePublicKeyMatrixSig, RISCV64.abi, RISCV64.argRegs, prepSat]

/-- `vg_mldsa{44,65,87}_prepare_signing_key_matrix`, with the primitives `P`, is verified against `secretContract`. -/
theorem secret_verified {P : Prims} (hP : PrepOk P 1168) (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Verified RISCV64.target (prepare P p .signing) (secretContract p RISCV64.abi 1168) := by
  have hk := prepare_piece (PF.of hp3 .signing) hP (Nat.le_refl _) (Nat.le_refl _) hp3
  refine ⟨fun s hs => WP.mono (hk.ok s s (sec_pre_of hs) rfl) fun s' ⟨ha, h⟩ => ⟨ha, ?_⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ =>
      relStart hk.tr s₁ s₂ t₁ t₂ s₁' s₂' (sec_pre_of h₁) (sec_pre_of h₂) (sec_pub_of hpub) e₁ e₂,
    prepSat p p.skLen (matrixSecretKeyBytes p), ?_⟩
  · sig_post [secretContract, prepareSecretKeyMatrixSig, RISCV64.abi, RISCV64.argRegs]
    exact h
  · rcases hp3 with rfl | rfl | rfl <;>
      sig_sat_check [secretContract, prepareSecretKeyMatrixSig, RISCV64.abi, RISCV64.argRegs, prepSat]

end

end VG.Proof.MlDsa.RISCV64.Prepare
