module

public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.RestRow
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShortCT
import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp8
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.MlKem.X86_64.FragHash
import VerifiedGarbage.Proof.MlKem.X86_64.FragOf
import VerifiedGarbage.Proof.MlKem.X86_64.FragPrim
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Spec.Sha3.Contract
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.RestRow
meta import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp8
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.MlKem.Kpke16Contract
meta import VerifiedGarbage.Proof.MlKem.KpkeMulContract
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragHash
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit

/-!
# ML-DSA key generation on x86-64: `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

The function, piece by piece, for any parameter set of Table 1 and any
verified implementations of the primitives (`keyGen_piece`): it returns 1 with
`KeyGen_internal(ξ)` in `pk` and `sk` if every sampler succeeded (for some
bounds), and 0 if key generation fails within the least bounds; it leaks only
the pointers, `ρ` and what `RejBoundedPoly` leaks; so it meets the shared
contract (`keyGen_verified`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG.Proof.MlDsa.Arith.Representation

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc seqR topEpi oSV)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack keyGenInternal)
open VG.Proof.MlDsa (polyAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K pkK skK)
open VG.Spec.Sha3 (bytesAt)

variable {c : Cur} {mont : Bool}

/-! ## A row -/

theorem row_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) (hri : c.r ≤ i) (hie : p.ℓ * (i + 1) ≤ c.e)
    (hw : c.e ≤ p.ℓ * c.r + 11) :
    Piece p (KRx P.montgomery p c (p.ℓ + p.k) p.ℓ i) (KRx P.montgomery p c (p.ℓ + p.k) p.ℓ (i + 1)) (row P p c.r i) := by
  unfold Impl.MlDsa.X86_64.KeyGen.row
  exact (dot_piece hP hF hi hri hie hw).seq ((inv_piece hP hF hi).seq (rp_piece hP hF hi))

/-! ## The keys in memory -/

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem t1Max_eq : Spec.MlDsa.t1Max = 1023 := by decide

theorem pk_bytes {p : Params} (hF : PFacts p) {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64}
    {np nj : Nat} {s : State} (h : KR mont p c σ A S R np nj p.k s) :
    bytesAt s.mem (pa s (.r12, 0)) p.pkLen = pkK p A S (rhoOf p σ) := by
  rw [hF.pk, Proof.MlKem.bytesAt_add, h.pk0, show pa s (.r12, 0) = s.gpr .r12 + BitVec.ofNat 64 0 from rfl,
    add_ofNat_zero, Proof.MlDsa.KeyGen.bytesAt_pieces s.mem (s.gpr .r12) 32 320 p.k, pkK, t1Max_eq]
  exact congrArg _ (flatMap_congr_mem fun i hi => (h.rows i (List.mem_range.mp hi)).1)

theorem sk_bytes {p : Params} (hF : PFacts p) {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64}
    {nj : Nat} {s : State} (h : KR mont p c σ A S R (p.ℓ + p.k) nj p.k s)
    (htr : bytesAt s.mem (pa s (.r13, 64)) 64 = Spec.MlDsa.H (pkK p A S (rhoOf p σ)) 64) :
    bytesAt s.mem (pa s (.r13, 0)) p.skLen = skK p A S (rhoOf p σ) (kOf p σ) := by
  have e0 : pa s (.r13, 0) = s.gpr .r13 := by rw [pa, add_ofNat_zero]
  have h0 : bytesAt s.mem (s.gpr .r13) 32 = rhoOf p σ := by rw [← e0]; exact h.sk0
  have h1 : bytesAt s.mem (s.gpr .r13 + BitVec.ofNat 64 32) 32 = kOf p σ := h.sk1
  have h2 : bytesAt s.mem (s.gpr .r13 + BitVec.ofNat 64 (32 + 32)) 64 = Spec.MlDsa.H (pkK p A S (rhoOf p σ)) 64 := htr
  rw [hF.sk, oT0, show 128 = 32 + 32 + 64 from rfl, e0, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, h0, h1, h2,
    Proof.MlDsa.KeyGen.bytesAt_pieces s.mem (s.gpr .r13) (32 + 32 + 64) (lenS p) (p.ℓ + p.k),
    ← oT0, Proof.MlDsa.KeyGen.bytesAt_pieces s.mem (s.gpr .r13) (oT0 p) 416 p.k, skK]
  rw [flatMap_congr_mem (g := fun r => bitPack (S r) p.η p.η) fun r hr => h.packs r (List.mem_range.mp hr),
    flatMap_congr_mem (g := fun i => bitPack (t0K p A S i) 4095 4096) fun i hi => (h.rows i (List.mem_range.mp hi)).2]
  rfl

/-! ## `tr = H(pk, 64)` -/

/-- At the end: the keys, but for the return. -/
abbrev KFin (mont : Bool) (p : Params) (σ s : State) : Prop :=
  ∃ A S R, KR mont p ⟨p.k * p.ℓ, p.k, none⟩ σ A S R (p.ℓ + p.k) p.ℓ p.k s ∧
    bytesAt s.mem (pa s (.r13, 64)) 64 = Spec.MlDsa.H (pkK p A S (rhoOf p σ)) 64

/-- The end of the hash of `pk`, `d` blocks of it absorbed, as `tailBy`. -/
theorem trHash_by (P : Prims) {p : Params} {d : Nat} :
    trHash P p d = tailBy (.call ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb)
      (.call ("vg_keccak_pad_scratch" ++ P.ksfx) P.pad) (.call ("vg_keccak_squeeze_scratch" ++ P.ksfx) P.squeeze)
      [((.r12, 136 * d), p.pkLen - 136 * d)] 136 (p.pkLen % 136) 0x1f (.r13, 64) 64 := by
  rw [trHash, tailBy, absAllC_by]; rfl

theorem trHash_piece {P : Prims} (hK : KeccakOk P) {p : Params} (hF : PFacts p) {d : Nat}
    (hd : 136 * d ≤ p.pkLen) : Piece p (KRx P.montgomery p ⟨p.k * p.ℓ, p.k, some d⟩ (p.ℓ + p.k) p.ℓ p.k) (KFin P.montgomery p) (trHash P p d) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hpk := hF.pk
  have hc : hashChk (kgB p) (kgW p) [((.r12, 136 * d), p.pkLen - 136 * d)] 136 (.r13, 64) 64 = true := by
    rw [hpk] at hd ⊢
    simp only [hashChk, pieceChk, kabsChk, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨by decide, by layd⟩, ⟨⟨⟨⟨⟨by layd, ?_⟩, ?_⟩, ?_⟩, ?_⟩, show Reg.r12 ∉ MlKem.X86_64.argRegs by decide⟩, by decide⟩,
      by layd⟩, by decide⟩, by decide⟩
    · layk [hpk]
    · omega_using [hk]
    · layk [hpk]
    · layk [hpk]
  have hq : p.pkLen % 136 = VG.Impl.MlKem.X86_64.totLen [(((.r12, 136 * d) : Ptr), p.pkLen - 136 * d)] % 136 := by
    simp only [VG.Impl.MlKem.X86_64.totLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_using [hd]
  rw [trHash_by]
  refine ⟨fun σ s hp ⟨A, S, R, h⟩ => ?_, rel_of (Q := Two p) (RelCT.mono
    (tailBy_tr hK.absorb hK.pad hK.squeeze (kgB_bases p) hq hc (by decide))
    (fun _ _ h => h.lrel) fun _ _ h => h) fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ =>
      kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  have L := h.kc.lay hF hp
  have h' := h.drop
  refine WP.mono (WP.mx (noLd_spec (noLd_seq (absAllBy_noLd hK.noMx.1 _ _ _)
      (noLd_seq (noLd_seq (by rfl) (noLd_call hK.noMx.2.1)) (noLd_seq (by rfl) (noLd_call hK.noMx.2.2)))))
    (tailBy_ok hK.absorb hK.pad hK.squeeze (kgB_bases p) hq hc (by decide) L
      (by rw [Proof.MlKem.bytesAt_length]; exact Nat.mul_mod_right _ _) (h.hs d rfl).2))
    fun s' ⟨⟨hP', ho⟩, hx⟩ => ⟨A, S, R, ?_, ?_⟩
  · have hc : KRChk p ⟨p.k * p.ℓ, p.k, none⟩ (p.ℓ + p.k) p.ℓ p.k [(sc 0, 200), (sc 200, 640), ((.r13, 64), 64)] :=
      (KRChk.rbx hF h'.hw.2 (Nat.le_refl _) (Nat.le_refl _) (.inl (by decide)) (.inl (by decide))
        (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []) (.inl (by decide)) (.inl rfl)).append (ws₁ := [_])
      ((KRChk.rbx hF h'.hw.2 (Nat.le_refl _) (Nat.le_refl _) (.inl (by decide)) (.inl (by decide))
        (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []) (.inl (by decide)) (.inl rfl)).append (ws₁ := [_])
      (KRChk.r13 hF h'.hw.2 (Nat.le_refl _) (Nat.le_refl _) (by decide) (.inl (by decide))
        (.inl (by simp only [oT0]; omega_using [])) (by rw [hF.sk, oT0]; omega_using [])))
    exact h'.keep hF hp hP'.b hx (hP'.cs .r15 (by decide)) hc
  · have e : bytesAt s.mem (pa s (.r12, 0)) (136 * d) ++ pieces s [((.r12, 136 * d), p.pkLen - 136 * d)] =
        pkK p A S (rhoOf p σ) := by
      rw [← pk_bytes hF h, show p.pkLen = 136 * d + (p.pkLen - 136 * d) by omega_using [hd], Proof.MlKem.bytesAt_add,
        show pa s (.r12, 0) + BitVec.ofNat 64 (136 * d) = pa s (.r12, 136 * d) by simp only [pa, add_ofNat_zero]]
      simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_sub_cancel_left]
    rw [e] at ho
    rw [hP'.pa (show Reg.r13 ∈ calleeSaved by decide), ho, shake31', ← Proof.MlKem.shake256_eq]
    rfl

/-! ## The return -/

theorem outcome_of {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64}
    (hl : 0 < p.ℓ) (hG : Good p σ (p.k * p.ℓ) (p.ℓ + p.k) A S R) :
    Spec.MlDsa.Outcome (fun b => keyGenInternal p b (xiOf σ)) (R.setWidth 32)
      (pkK p A S (rhoOf p σ), skK p A S (rhoOf p σ) (kOf p σ)) := by
  rcases hG with ⟨rfl, b, hbA, hbS⟩ | ⟨rfl, hn⟩
  · refine .inl ⟨rfl, b, ?_⟩
    show keyGenInternal p b (xiOf σ) = _
    rw [Proof.MlDsa.KeyGen.keyGenInternal_eq,
      Proof.MlDsa.KeyGen.expandA_some (A := fun r s => A (p.ℓ * r + s)) fun r hr s hs => ?_,
      Option.bind_some, Proof.MlDsa.KeyGen.expandS_some (S := S) hbS, Option.map_some,
      Proof.MlDsa.KeyGen.kgRest_eq]
    have := hbA (p.ℓ * r + s) (idx_lt hr hs)
    rwa [Nat.mul_add_div hl, Nat.div_eq_of_lt hs, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hs] at this
  · exact .inr ⟨rfl, hn⟩

theorem epi_piece {p : Params} (hF : PFacts p) :
    Piece p (KFin mont p) (fun σ s => abiPreserved σ s ∧ (kgK p).post σ s) (.block topEpi) := by
  refine ⟨fun σ s hp ⟨A, S, R, h, htr⟩ => ?_, rel_of (Q := Two p) (taintRel [.rbx] (fun x y h => two_rbx h)
    (by taint_decide)) fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁, _⟩ ⟨_, _, _, h₂, _⟩ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  have L := h.kc.lay hF hp
  have hin : ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8 := fun k hk =>
    L.cR (p := sc (oSV + 8 * k)) (l := 8) (by layd) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  refine WP.mono (WP.mx (noLd_spec (by rfl)) (topEpi_ok h.kc.top hin)) fun s' ⟨⟨hr, hg, hm⟩, hx⟩ =>
    ⟨⟨hg.1, hg.2, by rw [← MX, ← MX, hx, h.kc.mx]⟩, ?_⟩
  have e12 : pa s (.r12, 0) = σ.gpr .rsi := by rw [pa, h.kc.top.regs (.r12, .rsi) (by decide), add_ofNat_zero]
  have e13 : pa s (.r13, 0) = σ.gpr .rdx := by rw [pa, h.kc.top.regs (.r13, .rdx) (by decide), add_ofNat_zero]
  show Spec.MlDsa.Outcome _ _ _
  rw [hr, h.r15, hm, ← e12, ← e13, pk_bytes hF h, sk_bytes hF h htr]
  exact outcome_of (by have := hF.l; omega_using [this]) h.good

/-! ## The function -/

/-- The rows from `r`, `n` of them, whose entries of `Â` are there. -/
theorem rows_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {r n : Nat} (hr : r + n ≤ p.k)
    (hri : c.r ≤ r) (he : p.ℓ * (r + n) ≤ c.e) (hw : c.e ≤ p.ℓ * c.r + 11) :
    Piece p (KRx P.montgomery p c (p.ℓ + p.k) p.ℓ r) (KRx P.montgomery p c (p.ℓ + p.k) p.ℓ (r + n)) (seqR (row P p c.r) r n) :=
  Piece.seqR (I := fun i => KRx P.montgomery p c (p.ℓ + p.k) p.ℓ i) n r fun i h0 hi => row_piece hP hF (by omega_using [hr, hi])
    (by omega_using [hri, h0]) (Nat.le_trans (Nat.mul_le_mul_left _ (show i + 1 ≤ r + n by omega_using [hi])) he) hw

/-- The entries of a batch are in `Â`, and the blocks that it absorbs are written. -/
def kindOk (p : Params) (e r d : Nat) : Batch.Kind → Bool
  | .eight => decide (e + 8 ≤ p.k * p.ℓ)
  | .absorb _ m => decide (1 ≤ e ∧ e - 1 + 8 ≤ p.k * p.ℓ ∧ m ≠ 0 ∧ m ≤ 5 ∧ 136 * (d + m) ≤ 32 + 320 * r)

/-- What a schedule must satisfy, with `e` entries of `Â`, `r` rows and `d` blocks absorbed: every batch samples
entries that are in `Â` and fit, absorbs blocks of `pk` that are written, and is followed by at least one row, whose
entries are there; and in the end there is everything. -/
def batchesOk (p : Params) : List Batch → Nat → Nat → Nat → Bool
  | [], e, r, d => decide (e = p.k * p.ℓ ∧ r = p.k ∧ 136 * d ≤ p.pkLen)
  | b :: l, e, r, d => decide (p.ℓ * r ≤ e ∧ r + b.n ≤ p.k ∧ 1 ≤ b.n ∧ e + b.kind.num ≤ p.ℓ * r + 11 ∧
      p.ℓ * (r + b.n) ≤ e + b.kind.num ∧ e + b.kind.num ≤ p.ℓ * (r + b.n) + p.ℓ ∧ kindOk p e r d b.kind = true) &&
      batchesOk p l (e + b.kind.num) (r + b.n) (d + b.kind.blocks)

theorem batches_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) :
    ∀ (l : List Batch) {e r d : Nat}, batchesOk p l e r d = true →
      Piece p (KRx P.montgomery p ⟨e, r, some d⟩ (p.ℓ + p.k) p.ℓ r) (KFin P.montgomery p) (batches P p direct l e r d)
  | [], e, r, d, h => by
    obtain ⟨rfl, rfl, hd⟩ := of_decide_eq_true h
    exact trHash_piece hP.keccak hF hd
  | b :: l, e, r, d, h => by
    rw [batchesOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := of_decide_eq_true h.1
    have hr : r ≤ p.k := Nat.le_trans (Nat.le_add_right _ _) h2
    refine Piece.seq (J := KRx P.montgomery p ⟨e + b.kind.num, r, some (d + b.kind.blocks)⟩ (p.ℓ + p.k) p.ℓ r) ?_
      ((rows_piece (c := ⟨e + b.kind.num, r, some (d + b.kind.blocks)⟩) hP hF h2 (Nat.le_refl _) h5 h4).seq
        ((shift_piece hF h2 h3 h5 h4 h6).seq (batches_piece hP hF l h.2)))
    obtain ⟨k, n⟩ := b
    cases k with
    | eight => exact expA8_piece hP hF (of_decide_eq_true h7) hr h1 h4
    | absorb N m =>
      obtain ⟨h7, h8, h9, h10, h11⟩ := of_decide_eq_true h7
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega_using [h7]⟩
      exact expAh_piece hP hF h8 hr h1 (by
        have := N.le_num
        omega_using [this, show e + 1 + (N.num - 1) ≤ p.ℓ * r + 11 from h4]) h9 h10 h11

/-- The schedules are good. -/
theorem plan_ok {p : Params} (hF : PFacts p) : batchesOk p (plan p) 0 0 0 = true := by
  rcases hF.mem with rfl | rfl | rfl <;> decide

theorem rest_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) :
    Piece p (fun σ s => KSamp p σ (p.ℓ + p.k) s) (KFin P.montgomery p) (rest P p) := by
  unfold rest
  refine (copies_piece (mont := P.montgomery) hF).seq (Piece.seq (J := KRx P.montgomery p ⟨0, 0, none⟩ (p.ℓ + p.k) 0 0) ?_
    (Piece.seq (J := KRx P.montgomery p ⟨0, 0, none⟩ (p.ℓ + p.k) p.ℓ 0) ?_
      ((kzero_piece hF (Nat.le_refl _) (Nat.zero_le _)).seq (batches_piece hP hF _ (plan_ok hF)))))
  · refine Piece.mono (Piece.seqR (I := fun r => KRx P.montgomery p ⟨0, 0, none⟩ r 0 0) (p.ℓ + p.k) 0 fun r _ hr => packS_piece hP hF (by omega_using [hr]))
      (fun _ _ _ h => h) fun _ _ _ h => ?_
    simpa using h
  · refine Piece.mono (Piece.seqR (I := fun j => KRx P.montgomery p ⟨0, 0, none⟩ (p.ℓ + p.k) j 0) p.ℓ 0 fun j _ hj => nttS_piece hP hF (by omega_using [hj]))
      (fun _ _ _ h => h) fun _ _ _ h => ?_
    simpa using h

theorem keyGen_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) :
    Piece p (fun σ s => s = σ) (fun σ s => abiPreserved σ s ∧ (kgK p).post σ s) (keyGen P p) :=
  (pro_piece hF).seq ((seeds_piece hP.keccak hF).seq ((sampS_piece hP hF).seq
    ((rest_piece hP hF).seq (epi_piece hF))))

theorem keyGen_correct {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) (σ : State) (hp : (kgK p).pre σ) :
    ∃ t s', Exec isa (keyGen P p) σ t s' ∧ abiPreserved σ s' ∧ (kgK p).post σ s' :=
  (keyGen_piece hP hF).ok σ σ hp rfl

theorem keyGen_ct {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) :
    ConstantTime isa (kgK p).pre (kgK p).pub (keyGen P p) :=
  relStart (Q := fun _ _ => True) (keyGen_piece hP hF).tr

/-- A state satisfying `keyGenContract`'s precondition. -/
def keyGenSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x4000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 32⟩]
  wr := [⟨0x2000, p.pkLen⟩, ⟨0x4000, p.skLen⟩, ⟨0x10000, scrLen p⟩]

theorem keyGen_implies (p : Params) (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    (kgK p).Implies (Spec.MlDsa.keyGenContract p X86_64.abi 32) :=
  { pre := by sig_implies_pre [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, kgK, X86_64.abi, VG.X86_64.argRegs]
    post := by sig_implies_post [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, kgK, X86_64.abi, VG.X86_64.argRegs]
    pub := by
      intro s₁ s₂ _ _ h
      sig_pub [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, kgK, X86_64.abi, VG.X86_64.argRegs] at h
      obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
      exact ⟨hdi, hsi, hdx, hcx, hsp, hb⟩
    sat := by
      rcases hp with rfl | rfl | rfl
      · sig_implies_sat [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, kgK, X86_64.abi, VG.X86_64.argRegs]
          [keyGenSat] using keyGenSat Spec.MlDsa.mlDsa44
      · sig_implies_sat [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, kgK, X86_64.abi, VG.X86_64.argRegs]
          [keyGenSat] using keyGenSat Spec.MlDsa.mlDsa65
      · sig_implies_sat [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, kgK, X86_64.abi, VG.X86_64.argRegs]
          [keyGenSat] using keyGenSat Spec.MlDsa.mlDsa87 }

end VG.Proof.MlDsa.X86_64.KeyGen

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG.Proof.MlDsa.Arith.Representation

open VG VG.X86_64
open VG.Impl.MlDsa.X86_64.KeyGen (Prims keyGen)

/-- `vg_mldsa*_keygen` of the parameter set `p` meets its contract, for any
verified implementations `P` of the primitives it calls. -/
theorem keyGen_verified {P : Prims} (hP : PrimsOk P) (p : Spec.MlDsa.Params)
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    Verified X86_64.target (keyGen P p) (Spec.MlDsa.keyGenContract p X86_64.abi 32) :=
  Verified.of_correct (keyGen_correct hP (pfacts hp)) (keyGen_ct hP (pfacts hp)) (keyGen_implies p hp)

end VG.Proof.MlDsa.X86_64.KeyGen

end

/-!
# ML-DSA key generation on x86-64, with this library's primitives

The x86-64 implementations of the primitives (`prims`) are verified, use at
most 16 bytes of stack (24 for `vg_mldsa_rej_ntt_poly8`), and never write
`rsp` but by calls nested at most twice (three times for
`vg_mldsa_rej_ntt_poly8`), with any implementation `v` of the polynomial
arithmetic (`prims_okWith`), so key generation with them is verified
(`keyGen_verifiedWith`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.KeyGen

open VG.Proof.MlDsa.X86_64 (FnOk ArithImpl Comp Same Same.ok Code.allInstrs_of_all)
open VG.Impl.MlDsa.X86_64.Arith (Backend)

/-- A function of the polynomial arithmetic satisfies what the proofs of key generation need of it. -/
theorem calleeOf {k : Nat → Contract isa} {c : Prog isa} (h : FnOk k c) : Callee c k :=
  ⟨⟨0, by decide, h.ver⟩, h.nosp, h.mx, h.depth⟩

theorem prims_okWith (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation := .scalar) :
    PrimsOk (primsWith v.code Q.callee) where
  ntt := ⟨⟨8, by decide, v.ok.ntt.ver⟩, v.ok.ntt.nosp, v.ok.ntt.mx, v.ok.ntt.depth⟩
  rejBounded := ⟨⟨16, by decide, v.ok.rejBounded.ver⟩, v.ok.rejBounded.nosp, v.ok.rejBounded.mx, v.ok.rejBounded.depth⟩
  rejBoundedRet := ⟨v.ok.rejBounded.ver, v.ok.rejBounded.ret⟩
  rowPack := calleeOf v.ok.rowPack
  bitPack := calleeOf v.ok.bitPack
  rej8 := ⟨v.ok.rej8.ver, v.ok.rej8.nosp, v.ok.rej8.mx, v.ok.rej8.depth⟩
  rej8Ret := v.ok.rej8.retPub
  rejh := fun N => match N with
    | .four => ⟨v.ok.rej3.ok, v.ok.rej3.ct, v.ok.rej3.nosp, v.ok.rej3.depth⟩
    | .eight => ⟨v.ok.rej7.ok, v.ok.rej7.ct, v.ok.rej7.nosp, v.ok.rej7.depth⟩
  streams := v.ok.streams.imp fun _ h => ⟨⟨8, by decide, h.ver⟩, h.nosp, h.mx, h.depth⟩
  dot := fun c hc => calleeOf (v.ok.dot c hc)
  invNtt := calleeOf v.ok.invNtt
  keccak := .of_permutation Q rfl rfl rfl

/-! For any implementation of the polynomial arithmetic and of the
permutation, that key generation never writes `rsp` is checked by evaluating
it with every function of them empty (`keyGen_same`, as `sign_same`). -/

/-- The primitives with every function's code empty. -/
def primsEmpty : Prims :=
  { primsWith .empty with absorb := .block [], pad := .block [], squeeze := .block [] }

theorem keyGen_same {m mc : Prog isa → Bool} (hm : Comp m mc) {B : Backend} (h1 : mc B.ntt = true)
    (h5 : mc B.rowPack = true) (h6 : mc B.rej8 = true) (h7 : mc B.dot4 = true) (h8 : mc B.dot5 = true)
    (h9 : mc B.dot7 = true) (h10 : mc B.streams = true) (h11 : mc B.invNtt = true)
    (h13 : mc B.bitPack = true) (h15 : mc B.rejBounded = true) (h14 : mc B.rej7 = true) (h12 : mc B.rej3 = true) {K : Impl.Sha3.X86_64.Stream.Callee}
    (h16 : mc (Impl.Sha3.X86_64.Stream.absorbWith K) = true) (h17 : mc (Impl.Sha3.X86_64.Stream.padWith K) = true)
    (h18 : mc (Impl.Sha3.X86_64.Stream.squeezeWith K) = true) (p : Spec.MlDsa.Params) :
    Same m (keyGen (primsWith B K) p) (keyGen primsEmpty p) := by
  have hd : mc ((primsWith B K).dot p.ℓ) = true := by
    unfold Prims.dot; split
    · exact h7
    · split
      · exact h8
      · exact h9
  have he : primsEmpty.dot p.ℓ = .block [] := by
    unfold Prims.dot; split
    · rfl
    · split <;> rfl
  have hs : ∀ r n e, Same m (shift p r n e) (shift p r n e) := fun _ _ _ => rfl
  have hb : ∀ (l : List Batch) (e r d : Nat), Same m (batches (primsWith B K) p direct l e r d) (batches primsEmpty p direct l e r d) := by
    intro l
    induction l with
    | nil => intro e r d; unfold batches; same_tac hm
    | cons b l ih =>
      intro e r d
      obtain ⟨k, _⟩ := b
      unfold batches
      refine Same.seq hm ?_ (Same.seq hm ?_ (Same.seq hm (hs _ _ _) (ih _ _ _)))
      · rcases k with _ | ⟨_ | _, _⟩ <;> same_tac hm
      · same_tac hm
        all_goals rw [he]; exact Same.call hm hd _ _
  unfold keyGen
  same_tac hm
  any_goals exact hb _ _ _ _

theorem keyGen0_sp {p : Spec.MlDsa.Params}
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    (keyGen primsEmpty p).allInstrs (fun i => !isa.writesSp i) = true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- The sponge's functions over `Q` never write `rsp`. -/
theorem keccak_sp (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.Sha3.X86_64.Stream.absorbWith Q.callee).allInstrs (fun i => !isa.writesSp i) = true ∧
      (Impl.Sha3.X86_64.Stream.padWith Q.callee).allInstrs (fun i => !isa.writesSp i) = true ∧
        (Impl.Sha3.X86_64.Stream.squeezeWith Q.callee).allInstrs (fun i => !isa.writesSp i) = true :=
  ⟨Code.allInstrs_of_all (Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Absorb.absorb_fill _) Q.blocksSpSafe (by decide +kernel)),
    Code.allInstrs_of_all (Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Pad.pad_fill _) Q.spSafe (by decide +kernel)),
    Code.allInstrs_of_all (Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Squeeze.squeeze_fill _) Q.spSafe (by decide +kernel))⟩

variable (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Spec.MlDsa.Params}
  (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87)
include hp

theorem keyGen_spSafe : (keyGen (primsWith v.code Q.callee) p).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_allInstrs (Same.ok (keyGen_same (Comp.all _) (Code.allInstrs_of_all v.ok.ntt.sp)
    (Code.allInstrs_of_all v.ok.rowPack.sp) (Code.allInstrs_of_all v.ok.rej8.sp)
    (Code.allInstrs_of_all (v.ok.dot 4 (.inl rfl)).sp) (Code.allInstrs_of_all (v.ok.dot 5 (.inr (.inl rfl))).sp)
    (Code.allInstrs_of_all (v.ok.dot 7 (.inr (.inr rfl))).sp) (v.ok.streams.elim fun _ h => Code.allInstrs_of_all h.sp)
    (Code.allInstrs_of_all v.ok.invNtt.sp) (Code.allInstrs_of_all v.ok.bitPack.sp)
    (Code.allInstrs_of_all v.ok.rejBounded.sp) (Code.allInstrs_of_all v.ok.rej7.sp)
    (Code.allInstrs_of_all v.ok.rej3.sp) (keccak_sp Q).1 (keccak_sp Q).2.1 (keccak_sp Q).2.2 p) (keyGen0_sp hp))

theorem keyGen_verifiedWith :
    Verified X86_64.target (keyGen (primsWith v.code Q.callee) p) (Spec.MlDsa.keyGenContract p X86_64.abi 32) :=
  keyGen_verified (prims_okWith v Q) p hp

end VG.Proof.MlDsa.X86_64.KeyGen
