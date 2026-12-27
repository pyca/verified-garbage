module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseDCT
import VerifiedGarbage.Proof.Framework.X86_64.Syms
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Blocks
import VerifiedGarbage.Proof.MlDsa.Arith.DotSum
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.SmallBits
import VerifiedGarbage.Proof.MlKem.X86_64.FragBase
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseA
import VerifiedGarbage.Proof.Sha3.X86_64.Round
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified

/-! ### `MlDsa.X86_64.Sign.PhaseA4`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on x86-64: `ExpandA`, eight entries at a time

`ρ` to each of the eight seeds at `RS8` (`IA8`); then, for each group of eight
entries `e, …, e + 7`, their indices to the seeds (`GS`, `slot_ok`) and one
call of `vg_mldsa_rej_ntt_poly8`, ANDed into `r15` (`call8_ok`).
Each step keeps `IA` (`expandA_ok`). With the rows of a matrix key, `Â` is there
(`KeyRows.polyK`), and nothing is computed (`matrix_ok`, `MX`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep Keep.gpr WP.keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.X86_64.Sample.Lanes (schedOf)

/-- `ExpandA` after `e` entries, with `ρ` in each seed of `RS8`. -/
structure IA8 (p : Params) (D : Nat) (SL : List String) (σ : State) (e : Nat) (s : State) : Prop where
  ia : IA p D SL σ e s
  rs8 : ∀ k < 8, bytesAt s.mem (pa s (sc (oRS8 + 34 * k))) 32 = rhoOf p σ

/-- … and the seeds of entries `e, …, e + j - 1` in the first `j` seeds. -/
structure GS (p : Params) (D : Nat) (SL : List String) (σ : State) (e j : Nat) (s : State) : Prop where
  ia8 : IA8 p D SL σ e s
  done : ∀ k < j, bytesAt s.mem (pa s (sc (oRS8 + 34 * k))) 34 = seedE p σ (e + k)

/-! ## Pieces that keep `IA` -/

theorem IA.step {p : Params} {D : Nat} {σ : State} {e : Nat} {s s' : State} (h : IA p D SL σ e s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hst : stChkF p ws = true)
    (hf : famChk (sgBF p) ws (aBase p) e = true) (e15 : s'.gpr .r15 = s.gpr .r15) : IA p D SL σ e s' := by
  refine ⟨h.st.stepF h.h9 hP hst, h.h9, by rw [e15]; exact h.r01, fun h1 => ?_,
    fun h0 => h.bad (by rw [← e15]; exact h0)⟩
  obtain ⟨ok, fam⟩ := h.ok (by rw [← e15]; exact h1)
  exact ⟨ok, Fam.keep (h.st.layF h.h9) hP hf fam⟩

/-- The seeds of `RS8` apart from `ws`. -/
def rs8Chk (p : Params) (ws : List (Ptr × Nat)) (n : Nat) : Bool :=
  (List.range 8).all fun k => keepB (sgBF p) ws (sc (oRS8 + 34 * k)) n

theorem rs8Chk_spec {p : Params} {ws : List (Ptr × Nat)} {n : Nat} (h : rs8Chk p ws n = true) {k : Nat}
    (hk : k < 8) : keepB (sgBF p) ws (sc (oRS8 + 34 * k)) n = true :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem IA8.step {p : Params} {D : Nat} {σ : State} {e : Nat} {s s' : State} (h : IA8 p D SL σ e s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hst : stChkF p ws = true)
    (hf : famChk (sgBF p) ws (aBase p) e = true) (h4 : rs8Chk p ws 32 = true) (e15 : s'.gpr .r15 = s.gpr .r15) :
    IA8 p D SL σ e s' :=
  ⟨h.ia.step hP hst hf e15, fun k hk => ((h.ia.st.layF h.ia.h9).keepBytes hP (rs8Chk_spec h4 hk)).trans (h.rs8 k hk)⟩

/-! ## The seeds of a group -/

/-- What seed `j` of entry `e + j` needs of the layout. -/
def slotChk (p : Params) (e j : Nat) : Bool :=
  let w1 : List (Ptr × Nat) := [(sc (oRS8 + 34 * j + 32), 1)]
  let w2 : List (Ptr × Nat) := [(sc (oRS8 + 34 * j + 33), 1)]
  stChkF p w1 && stChkF p w2 && inB (sgF p) (sc (oRS8 + 34 * j + 32)) 1 && inB (sgF p) (sc (oRS8 + 34 * j + 33)) 1 &&
    famChk (sgBF p) w1 (aBase p) e &&
    famChk (sgBF p) w2 (aBase p) e && rs8Chk p w1 32 && rs8Chk p w2 32 &&
    keepB (sgBF p) w2 (sc (oRS8 + 34 * j + 32)) 1 &&
    (List.range j).all (fun k => keepB (sgBF p) w1 (sc (oRS8 + 34 * k)) 34 && keepB (sgBF p) w2 (sc (oRS8 + 34 * k)) 34) &&
    decide ((e + j) % p.ℓ < 256) && decide ((e + j) / p.ℓ < 256)

theorem slot_ok {p : Params} {D : Nat} {σ : State} {e j : Nat} (hj8 : j < 8) (hc : slotChk p e j = true) {s : State}
    (h : GS p D SL σ e j s) : WP isa (.block (setSR p e j)) s fun s' => GS p D SL σ e (j + 1) s' ∧ s'.gpr .r15 = s.gpr .r15 := by
  simp only [slotChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, w1⟩, w2⟩, f1⟩, f2⟩, r1⟩, r2⟩, k12⟩, kd⟩, hj⟩, hi⟩ := hc
  have L := (h.ia8.ia.st.layF h.ia8.ia.h9)
  unfold setSR
  rw [WP.block_append_iff]
  refine WP.mono (setB_okB L (show Reg.rbx ≠ .rax by decide) hj w1) fun s1 ⟨hP1, hcs1, hm1⟩ => ?_
  have e1 : s1.gpr .r15 = s.gpr .r15 := hcs1 _ (by decide)
  have I1 := h.ia8.step hP1 c1 f1 r1 e1
  refine WP.mono (setB_okB (I1.ia.st.layF I1.ia.h9) (show Reg.rbx ≠ .rax by decide) hi w2) fun s2 ⟨hP2, hcs2, hm2⟩ => ?_
  have e2 : s2.gpr .r15 = s1.gpr .r15 := hcs2 _ (by decide)
  have I2 := I1.step hP2 c2 f2 r2 e2
  refine ⟨⟨I2, fun k hk => ?_⟩, e2.trans e1⟩
  rcases (by omega_using [hk] : k < j ∨ k = j) with hk' | rfl
  · have kk := List.all_eq_true.mp kd k (List.mem_range.mpr hk')
    simp only [Bool.and_eq_true] at kk
    rw [(I1.ia.st.layF I1.ia.h9).keepBytes hP2 kk.2, L.keepBytes hP1 kk.1]
    exact h.done k hk'
  · refine seed34 (I2.rs8 k (by omega_using [hj8])) ?_ ?_
    · rw [pa_sc_add, (I1.ia.st.layF I1.ia.h9).keepBytes hP2 k12, hm1, hP1.pa (show Reg.rbx ∈ bases by decide)]; exact bytes1_write _ _ _
    · rw [pa_sc_add, hm2, hP2.pa (show Reg.rbx ∈ bases by decide)]; exact bytes1_write _ _ _

/-! ## The call -/

theorem pa_poly4 (s : State) (i k : Nat) : poly4 (pa s (pS i)) k = pa s (pS (i + k)) := by
  unfold poly4
  rw [pa_sc_add, show oP i + 1024 * k = oP (i + k) by simp only [oP]; omega_using []]

theorem seed_eq {p : Params} {D : Nat} {σ : State} {e : Nat} {s : State} (h : GS p D SL σ e 8 s) {k : Nat}
    (hk : k < 8) : seed4 s.mem (pa s (sc oRS8)) k = seedE p σ (e + k) := by
  unfold seed4
  rw [pa_sc_add]; exact h.done k hk

/-- What the call of a group needs of the layout. -/
def callChk (p : Params) (e : Nat) : Bool :=
  let w3 : List (Ptr × Nat) := [(pS (aBase p + e), 8192), (r8P p, 9216)]
  decide (e + 8 ≤ p.k * p.ℓ) && stChkF p w3 && stChkF p [] && rs8Chk p w3 32 && famChk (sgBF p) w3 (aBase p) e &&
    rej8Chk (sgBF p) (sgF p) (pS (aBase p + e)) (r8P p)

/-- What the call of group `e` leaves. -/
abbrev R8Post (D : Nat) (a w : Ptr) (s s' : State) : Prop :=
  PPostB D s s' [(a, 8192), (w, 9216)] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
    ((s'.gpr .rax).setWidth 32 = 1 → ∀ k < 8, Reduced s'.mem (poly4 (pa s a) k)) ∧
    (((s'.gpr .rax).setWidth 32 = 1 ∧ ∀ k < 8, ∃ b : Bounds,
        rejNTTPoly b.rejNTT (seed4 s.mem (pa s (sc oRS8)) k) = some (polyAt s'.mem (poly4 (pa s a) k))) ∨
      ((s'.gpr .rax).setWidth 32 = 0 ∧ ∃ k < 8,
        rejNTTPoly minBounds.rejNTT (seed4 s.mem (pa s (sc oRS8)) k) = none)) ∧
    ((s'.gpr .rax).setWidth 32 = 1 → ∀ k < 8,
      (rejNTTPoly maxBounds.rejNTT (seed4 s.mem (pa s (sc oRS8)) k)).isSome) ∧
    ((s'.gpr .rax).setWidth 32 = 1 ↔ ∀ k < 8, (rejNTTPoly 1008 (seed4 s.mem (pa s (sc oRS8)) k)).isSome)

/-- The call of group `e` is done. -/
def J8 (p : Params) (D : Nat) (SL : List String) (e : Nat) (σ s : State) : Prop :=
  ∃ s₀, GS p D SL σ e 8 s₀ ∧ R8Post D (pS (aBase p + e)) (r8P p) s₀ s

theorem callG_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {e : Nat}
    (hc : callChk p e = true) {s : State} (h : GS p D SL σ e 8 s) :
    WP isa (callV P.viaSlots 3 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) P.rej8 [.ptr (sc oRS8), .ptr (pS (aBase p + e)), .ptr (r8P p)]) s
      fun s' => J8 p D SL e σ s' ∧ s'.gpr .r15 = s.gpr .r15 := by
  simp only [callChk, Bool.and_eq_true] at hc
  exact WP.mono (rej8Call_ok hP (h.ia8.ia.st.layF h.ia8.ia.h9) hc.2) fun s' h' => ⟨⟨s, h, h'⟩, h'.2.1 _ (by decide)⟩

theorem and8_ok {p : Params} {D : Nat} {σ : State} {e : Nat} (hc : callChk p e = true) {s : State}
    (hJ : J8 p D SL e σ s) : WP isa (.block [.alu32 .and .r15 (.reg .rax)]) s (IA8 p D SL σ (e + 8)) := by
  simp only [callChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ce, c3⟩, c0⟩, r3⟩, f3⟩, _⟩ := hc
  have ce := of_decide_eq_true ce
  obtain ⟨s₀, h, hP3, hcs3, hred, hout, hmax, -⟩ := hJ
  have L := (h.ia8.ia.st.layF h.ia8.ia.h9)
  have I1 := h.ia8.step hP3 c3 f3 r3 (hcs3 _ (by decide))
  refine WP.mono_syms (and15_ok s) fun s4 ⟨h15, hm4, k4⟩ hy4 => ?_
  have hP4 : PPostB D s s4 [] := (postB15 k4 hm4 _ hy4).1
  rw [hcs3 _ (by decide)] at h15
  have hr : (s.gpr .rax).setWidth 32 = 1 ∨ (s.gpr .rax).setWidth 32 = 0 := by
    rcases hout with ⟨h1, _⟩ | ⟨h0, _⟩
    exacts [.inl h1, .inr h0]
  have hb4 : s4.gpr .rbx = s₀.gpr .rbx := by rw [hP4.bs _ (by decide), hP3.bs _ (by decide)]
  have epa : ∀ q : Ptr, q.1 = .rbx → pa s4 q = pa s₀ q := fun q hq => by simp only [pa, hq, hb4]
  have hia := h.ia8.ia
  refine ⟨⟨I1.ia.st.stepF I1.ia.h9 hP4 c0, I1.ia.h9, ?_, fun h1 => ?_, fun h0 => ?_⟩, fun k hk => ?_⟩
  · rw [h15]
    rcases hia.r01 with e0 | e0 <;> rcases hr with e1 | e1 <;> rw [e0, e1] <;> decide
  · have hs : s₀.gpr .r15 = 1 ∧ (s.gpr .rax).setWidth 32 = 1 := by
      rw [h15] at h1
      rcases hia.r01 with e0 | e0 <;> rcases hr with e1 | e1 <;> rw [e0, e1] at h1 <;>
        first | exact ⟨e0, e1⟩ | exact absurd h1 (by decide)
    obtain ⟨ok1, fam⟩ := hia.ok hs.1
    have hm := hmax hs.2
    refine ⟨fun e' he' => ?_, fun j hj => ?_⟩
    · by_cases he'' : e' < e
      · exact ok1 e' he''
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ e' = e + k := ⟨e' - e, by omega_using [he'], by omega_using [he'']⟩
        rw [← seed_eq h hk]; exact hm k hk
    · by_cases hj' : j < e
      · exact Fam.of_eq hm4 (hP4.bs _ (by decide)) (Fam.keep L hP3 f3 fam) j hj'
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ j = e + k := ⟨j - e, by omega_using [hj], by omega_using [hj']⟩
        show PolyIs s4.mem (pa s4 (pS (aBase p + (e + k)))) (aVal p σ (e + k))
        rw [hm4, epa _ rfl, ← Nat.add_assoc, ← pa_poly4]
        rcases hout with ⟨_, hb⟩ | ⟨h0, _⟩
        · refine ⟨hred hs.2 k hk, ?_⟩
          have := rej_val (x := seed4 s₀.mem (pa s₀ (sc oRS8)) k) (.inl ⟨hs.2, hb k hk⟩) hs.2 (hm k hk)
          rw [this, seed_eq h hk]; rfl
        · rw [hs.2] at h0; cases h0
  · rw [h15] at h0
    rcases hia.r01 with e0 | e0
    · exact hia.bad e0
    · rcases hr with e1 | e1
      · rw [e0, e1] at h0; exact absurd h0 (by decide)
      · rcases hout with ⟨h1, _⟩ | ⟨_, k, hk, hn⟩
        · rw [e1] at h1; cases h1
        · exact ⟨e + k, by omega_using [hk, ce], by rw [← seed_eq h hk]; exact hn⟩
  · rw [hm4, epa _ rfl, ← hP3.pa (show Reg.rbx ∈ bases by decide)]; exact I1.rs8 k hk

theorem call8_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {e : Nat}
    (hc : callChk p e = true) {s : State} (h : GS p D SL σ e 8 s) :
    WP isa (rej8At P (pS (aBase p + e)) (r8P p)) s (IA8 p D SL σ (e + 8)) := by
  unfold rej8At
  exact WP.seq (WP.mono (callG_ok hP hc h) fun _ h' => and8_ok hc h'.1)

/-- The seeds of a group, from `ρ`. -/
theorem GS.seeds {p : Params} {D : Nat} {σ σ' : State} {e : Nat} {s s' : State} (h : GS p D SL σ e 8 s)
    (h' : GS p D SL σ' e 8 s') (hr : rhoOf p σ = rhoOf p σ') :
    bytesAt s.mem (pa s (sc oRS8)) 272 = bytesAt s'.mem (pa s' (sc oRS8)) 272 :=
  bytes272 fun _ hk => by rw [seed_eq h hk, seed_eq h' hk, seedE, seedE, hr]

/-- What a group needs of the layout. -/
def g8Chk (p : Params) (e : Nat) : Bool :=
  (List.range 8).all (slotChk p e) && callChk p e

theorem g8Chk_le {p : Params} {e : Nat} (h : g8Chk p e = true) : 8 ≤ p.k * p.ℓ := by
  simp only [g8Chk, callChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.le_trans (Nat.le_add_left 8 e) h.2.1.1.1.1.1

theorem sample8_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {e : Nat}
    (hc : g8Chk p e = true) {s : State} (h : IA8 p D SL σ e s) :
    WP isa (sample8 P p e) s (IA8 p D SL σ (e + 8)) := by
  simp only [g8Chk, Bool.and_eq_true] at hc
  unfold sample8
  exact WP.seq (WP.mono (seqR_ok (f := fun j => .block (setSR p e j)) (I := fun j => GS p D SL σ e j) 8 0
    (fun j _ hj s h => WP.mono (slot_ok (by omega_using [hj])
      (List.all_eq_true.mp hc.1 j (List.mem_range.mpr (by omega_using [hj]))) h) fun _ h => h.1) s
    ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun x h => call8_ok hP hc.2 h)

/-! ## The matrix -/

/-- `ρ` to `sc o`. -/
theorem copyRho_ok {p : Params} {D : Nat} {σ : State} {o : Nat}
    (hc : copyChk (sgBF p) (sgF p) (sc o) (.r13, 0) 32 = true) (hst : stChkF p [(sc o, 32)] = true) (hsk : 32 ≤ p.skLen)
    {s : State} (hs : St p D SL σ s) (h9 : σ.gpr .r9 = 0) :
    WP isa (copy (sc o) (.r13, 0) 32) s fun s' => St p D SL σ s' ∧ PPostB D s s' [(sc o, 32)] ∧
      bytesAt s'.mem (pa s' (sc o)) 32 = rhoOf p σ ∧ s'.gpr .r15 = s.gpr .r15 :=
  WP.mono (copy_okB (hs.layF h9) hc) fun _ ⟨hP1, hcs1, hb⟩ => ⟨hs.stepF h9 hP1 hst, hP1,
    by rw [hP1.pa (show Reg.rbx ∈ bases by decide), hb, rhoOf, ← hs.sk, VG.Proof.MlKem.bytesAt_take _ _ hsk], hcs1 _ (by decide)⟩

/-- After `ρ` to the first `j` seeds of `RS8`. -/
structure ICopy (p : Params) (D : Nat) (SL : List String) (σ : State) (j : Nat) (s : State) : Prop where
  st : St p D SL σ s
  h9 : σ.gpr .r9 = 0
  rs8 : ∀ k < j, bytesAt s.mem (pa s (sc (oRS8 + 34 * k))) 32 = rhoOf p σ
  r15 : s.gpr .r15 = 1

/-- What the copy of `ρ` to seed `j` of `RS8` needs of the layout. -/
def cpChk (p : Params) (j : Nat) : Bool :=
  copyChk (sgBF p) (sgF p) (sc (oRS8 + 34 * j)) (.r13, 0) 32 && stChkF p [(sc (oRS8 + 34 * j), 32)] &&
    (List.range j).all fun k => keepB (sgBF p) [(sc (oRS8 + 34 * j), 32)] (sc (oRS8 + 34 * k)) 32

theorem cpR8_ok {p : Params} {D : Nat} {σ : State} {j : Nat} (hc : cpChk p j = true) (hsk : 32 ≤ p.skLen) {s : State}
    (h : ICopy p D SL σ j s) : WP isa (cpR8 j) s (ICopy p D SL σ (j + 1)) := by
  simp only [cpChk, Bool.and_eq_true] at hc
  obtain ⟨⟨hcp, hst⟩, kk⟩ := hc
  refine WP.mono (copyRho_ok hcp hst hsk h.st h.h9) fun s1 ⟨S1, hP1, hb, e15⟩ =>
    ⟨S1, h.h9, fun k hk => ?_, e15.trans h.r15⟩
  rcases (by omega_using [hk] : k < j ∨ k = j) with hk' | rfl
  · exact ((h.st.layF h.h9).keepBytes hP1 (List.all_eq_true.mp kk k (List.mem_range.mpr hk'))).trans (h.rs8 k hk')
  · exact hb

/-- What `ExpandA` needs of the layout. -/
def aChk (p : Params) : Bool :=
  decide (32 ≤ p.skLen) && (List.range 8).all (cpChk p) &&
    ((List.range (p.k * p.ℓ / 8)).all fun g => g8Chk p (8 * g)) && g8Chk p (p.k * p.ℓ - 8)

theorem aChk_ok {p : Params} (h : Ok3 p) : aChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem ICopy.ia8 {p : Params} {D : Nat} {σ s : State} (h : ICopy p D SL σ 8 s) : IA8 p D SL σ 0 s :=
  ⟨⟨h.st, h.h9, .inr h.r15, fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    fun h0 => absurd (h0.symm.trans h.r15) (by decide)⟩, h.rs8⟩

/-- After more entries, also after fewer. -/
theorem IA8.le {p : Params} {D : Nat} {σ : State} {d e : Nat} {s : State} (h : IA8 p D SL σ d s) (he : e ≤ d) :
    IA8 p D SL σ e s :=
  ⟨⟨h.ia.st, h.ia.h9, h.ia.r01, fun h1 => ⟨fun e' he' => (h.ia.ok h1).1 e' (Nat.lt_of_lt_of_le he' he),
    fun j hj => (h.ia.ok h1).2 j (Nat.lt_of_lt_of_le hj he)⟩, h.ia.bad⟩, h.rs8⟩

/-- What the last group of eight entries needs. -/
theorem tail_eq {N n : Nat} (hn : (N % 8 + 7) / 8 = n) (h8 : 8 ≤ N) :
    N - 8 * n ≤ 8 * (N / 8) ∧ N - 8 * n + 8 * n = N ∧ ∀ k < n, N - 8 * n + 8 * k = N - 8 ∧ N - 8 * n + 8 * (k + 1) = N - 8 + 8 := by
  refine ⟨by omega_using [hn, h8], by omega_using [hn, h8], fun k hk => ⟨by omega_using [hn, hk], by omega_using [hn, hk]⟩⟩

theorem expandA_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hc : aChk p = true) {σ s : State}
    (hs : St p D SL σ s) (h9 : σ.gpr .r9 = 0) (h15 : s.gpr .r15 = 1) :
    WP isa (Impl.MlDsa.X86_64.Sign.expandA P p) s (IA p D SL σ (p.k * p.ℓ)) := by
  simp only [aChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hsk, hc8⟩, hg⟩, ht⟩ := hc
  have h8 := g8Chk_le ht
  unfold Impl.MlDsa.X86_64.Sign.expandA
  refine WP.seq (WP.mono (seqR_ok (f := cpR8) (I := ICopy p D SL σ) 8 0
    (fun k _ hk s h => cpR8_ok (hc8 k (by omega_using [hk])) hsk h) s ⟨hs, h9, fun _ h => absurd h (Nat.not_lt_zero _), h15⟩)
    fun s2 h2 => ?_)
  refine WP.seq (WP.mono (seqR_ok (f := fun g => sample8 P p (8 * g)) (I := fun g => IA8 p D SL σ (8 * g)) (p.k * p.ℓ / 8) 0
    (fun g _ hg' s h => sample8_ok hP (hg g (by omega_using [hg'])) h) s2 h2.ia8) fun s3 h3 => ?_)
  rw [Nat.zero_add] at h3
  generalize hn : (p.k * p.ℓ % 8 + 7) / 8 = n
  obtain ⟨t1, t2, t3⟩ := tail_eq hn h8
  refine WP.mono (seqR_ok (f := fun _ => sample8 P p (p.k * p.ℓ - 8)) (I := fun k => IA8 p D SL σ (p.k * p.ℓ - 8 * n + 8 * k)) n 0
    (fun k _ hk s h => ?_) s3 (h3.le t1)) fun s4 h4 => ?_
  · obtain ⟨e1, e2⟩ := t3 k (by omega_using [hk])
    rw [e1] at h; rw [e2]; exact sample8_ok hP ht h
  · rw [Nat.zero_add, t2] at h4; exact h4.ia

/-! ## Whether sampling succeeds

The flag `r15` says exactly whether each entry sampled so far has 256
coefficients in the 1008 bytes the sampler squeezes for it (`Ex`), so that
whether `Â` is kept is a function of `ρ`. -/

/-- `r15` is 1 exactly when each of the first `d` entries of `Â` has 256 coefficients within 1008 bytes. -/
def Ex (p : Params) (σ : State) (d : Nat) (s : State) : Prop :=
  s.gpr .r15 = 1 ↔ ∀ e < d, (rejNTTPoly 1008 (seedE p σ e)).isSome = true

theorem and01 {a : BitVec 64} {b : BitVec 32} (ha : a = 0 ∨ a = 1) (hb : b = 1 ∨ b = 0) :
    BitVec.setWidth 64 (a.setWidth 32 &&& b) = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem sample8_ex {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {e d : Nat}
    (hc : g8Chk p e = true) {s : State} (h : IA8 p D SL σ e s) (hx : Ex p σ d s) (hd : e ≤ d) :
    WP isa (sample8 P p e) s (Ex p σ (max d (e + 8))) := by
  simp only [g8Chk, Bool.and_eq_true] at hc
  unfold sample8
  refine WP.seq (WP.mono (seqR_ok (f := fun j => .block (setSR p e j))
    (I := fun j s' => GS p D SL σ e j s' ∧ s'.gpr .r15 = s.gpr .r15) 8 0
    (fun j _ hj s' h' => WP.mono (slot_ok (by omega_using [hj])
      (List.all_eq_true.mp hc.1 j (List.mem_range.mpr (by omega_using [hj]))) h'.1)
      fun _ h'' => ⟨h''.1, h''.2.trans h'.2⟩) s
    ⟨⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl⟩) fun s₀ h₀ => ?_)
  unfold rej8At
  refine WP.seq (WP.mono (callG_ok hP hc.2 h₀.1) fun s₁ ⟨hJ, e1⟩ => ?_)
  obtain ⟨s₀', hG, -, -, -, hout, -, hex⟩ := hJ
  refine WP.mono (and15_ok s₁) fun s₂ ⟨h15, _⟩ => ?_
  have hr : (s₁.gpr .rax).setWidth 32 = 1 ∨ (s₁.gpr .rax).setWidth 32 = 0 := by
    rcases hout with ⟨h1, _⟩ | ⟨h0, _⟩
    exacts [.inl h1, .inr h0]
  have e15 : s₁.gpr .r15 = s.gpr .r15 := e1.trans h₀.2
  show s₂.gpr .r15 = 1 ↔ _
  rw [h15, and01 (by rw [e15]; exact h.ia.r01) hr, e15, show s.gpr .r15 = 1 ↔ _ from hx, hex]
  constructor
  · rintro ⟨H1, H2⟩ e' he'
    by_cases h' : e' < d
    · exact H1 e' h'
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ e' = e + k := ⟨e' - e, by omega_using [he', h', hd], by omega_using [h', hd]⟩
      rw [← seed_eq hG hk]; exact H2 k hk
  · intro H
    exact ⟨fun e' he' => H e' (by omega_using [he']), fun k hk => by
      rw [seed_eq hG hk]; exact H (e + k) (by omega_using [hk])⟩

theorem expandA_ex {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hc : aChk p = true) {σ s : State}
    (hs : St p D SL σ s) (h9 : σ.gpr .r9 = 0) (h15 : s.gpr .r15 = 1) :
    WP isa (Impl.MlDsa.X86_64.Sign.expandA P p) s (Ex p σ (p.k * p.ℓ)) := by
  simp only [aChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hsk, hc8⟩, hg⟩, ht⟩ := hc
  have h8 := g8Chk_le ht
  unfold Impl.MlDsa.X86_64.Sign.expandA
  refine WP.seq (WP.mono (seqR_ok (f := cpR8) (I := ICopy p D SL σ) 8 0
    (fun k _ hk s h => cpR8_ok (hc8 k (by omega_using [hk])) hsk h) s ⟨hs, h9, fun _ h => absurd h (Nat.not_lt_zero _), h15⟩)
    fun s2 h2 => ?_)
  have x2 : Ex p σ 0 s2 := iff_of_true h2.r15 fun _ h => absurd h (Nat.not_lt_zero _)
  refine WP.seq (WP.mono (seqR_ok (f := fun g => sample8 P p (8 * g))
    (I := fun g s' => IA8 p D SL σ (8 * g) s' ∧ Ex p σ (8 * g) s') (p.k * p.ℓ / 8) 0
    (fun g _ hg' s h => WP.conj (sample8_ok hP (hg g (by omega_using [hg'])) h.1)
      (WP.mono (sample8_ex hP (hg g (by omega_using [hg'])) h.1 h.2 (Nat.le_refl _)) fun s' h' => by
        rw [Nat.max_eq_right (by omega_using []), show 8 * g + 8 = 8 * (g + 1) by omega_using []] at h'; exact h'))
    s2 ⟨h2.ia8, x2⟩) fun s3 h3 => ?_)
  rw [Nat.zero_add] at h3
  generalize hn : (p.k * p.ℓ % 8 + 7) / 8 = n
  have hn1 : n ≤ 1 := by omega_using [hn]
  rcases (by omega_using [hn1] : n = 0 ∨ n = 1) with rfl | rfl
  · have e0 : 8 * (p.k * p.ℓ / 8) = p.k * p.ℓ := by omega_using [hn]
    simp only [seqR]
    rw [e0] at h3
    exact WP.block_nil h3.2
  · simp only [seqR]
    refine WP.seq (WP.mono (sample8_ex hP ht (h3.1.le (by omega_using [h8])) h3.2 (by omega_using [hn, h8]))
      fun s4 h4 => ?_)
    rw [Nat.max_eq_right (by omega_using [hn, h8]), Nat.sub_add_cancel h8] at h4
    exact WP.block_nil h4

/-! ## The matrix, sampled or in the key -/

/-- Each entry of `Â`, from `ρ`, has 256 coefficients within the 1008 bytes the sampler squeezes for it. -/
def AOk (p : Params) (σ : State) : Prop := ∀ e < p.k * p.ℓ, (rejNTTPoly 1008 (seedE p σ e)).isSome = true

/-- Once `Â` is sampled, or with the flag, when it is in the key. -/
structure MX (p : Params) (D : Nat) (SL : List String) (σ s : State) : Prop where
  st : St p D SL σ s
  r01 : s.gpr .r15 = 0 ∨ s.gpr .r15 = 1
  ok : s.gpr .r15 = 1 → IM p D SL σ s
  bad : s.gpr .r15 = 0 → ∃ e' < p.k * p.ℓ, rejNTTPoly minBounds.rejNTT (seedE p σ e') = none
  /-- Only sampling can fail, which needs no flag. -/
  f0 : s.gpr .r15 = 0 → σ.gpr .r9 = 0
  /-- Sampling fails exactly when an entry has fewer than 256 coefficients within 1008 bytes. -/
  ex : s.gpr .r15 = 1 ↔ (σ.gpr .r9 = 0 → AOk p σ)

theorem matrix_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hc : aChk p = true)
    (hk : pkChk p = true) {σ s : State} (hpre : (signKS p D SL).pre σ) (hs : St p D SL σ s) (h15 : s.gpr .r15 = 1) :
    WP isa (Impl.MlDsa.X86_64.Sign.matrix P p) s (MX p D SL σ) := by
  obtain ⟨hin, h0, -⟩ := pkChk_spec hk
  unfold Impl.MlDsa.X86_64.Sign.matrix
  refine WP.seq (WP.mono (testFlag_ok (D := D) hs.top (hs.lay.iR hin)) fun s1 ⟨hP1, hcs, _, hz⟩ => ?_)
  have h1 := hs.step hP1 h0
  have e1 : s1.gpr .r15 = 1 := (hcs _ (by decide)).trans h15
  refine WP.ite (M := isa) (σ.gpr .r9 == 0) hz (fun hb => ?_) fun hb => ?_
  · have h9 : σ.gpr .r9 = 0 := by simpa using hb
    refine WP.mono (WP.conj (expandA_ok hP hc h1 h9 e1) (expandA_ex hP hc h1 h9 e1)) fun s2 ⟨I, X⟩ =>
      ⟨I.st, I.r01, fun h => ?_, I.bad, fun _ => h9, X.trans (imp_iff_right h9).symm⟩
    obtain ⟨ok, fam⟩ := I.ok h
    exact ⟨I.st, ok, fun _ => fam, fun h => absurd h9 h⟩
  · have h9 : σ.gpr .r9 ≠ 0 := by simpa using hb
    refine WP.block_nil ⟨h1, .inr e1, fun _ => ?_, fun h0 => absurd (h0.symm.trans e1) (by decide),
      fun h0 => absurd (h0.symm.trans e1) (by decide), iff_of_true e1 fun h => absurd h h9⟩
    have hK := (hpre.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h9).polys.2
    refine ⟨h1, fun e he => ?_, fun h => absurd h h9, fun _ i hi j hj => h1.polyK hpre h9 hi (by omega_using [hj]) (hK i hi j hj).2⟩
    have hl : 0 < p.ℓ := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at he; exact absurd he (Nat.not_lt_zero _)
    exact (hK (e / p.ℓ) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)) (e % p.ℓ) (Nat.mod_lt _ hl)).1

end VG.Proof.MlDsa.X86_64.Sign

end

end

/-! ### `MlDsa.X86_64.Sign.PhaseC`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on x86-64: the commitment of an iteration

At the head of iteration `t` of the loop (`IL`): what decoding left, `κ = ℓt`
at `KAP`, `814 - t` at `CNT`, and the `t` iterations before rejected (within
`maxBounds`). Then `y[r]` from `ExpandMask(ρ″, κ + r)` and `ŷ[r] = NTT(y[r])`
(`refill_ok`, `mask4_ok`, `maskRest_ok`), `w[i] = NTT⁻¹(∑_j Â[i, j] ŷ[j])` (`rowW_ok`),
`w1Encode(HighBits(w[i]))` at `W1` (`w1R_ok`), and `c̃ = H(μ ‖ w1Encode(w₁),
λ/4)` at `CT` (`commit_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String} {mont : Bool}

open VG.Proof.MlDsa.Arith.Representation hiding row

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep Keep.gpr WP.keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.X86_64.Sample.Lanes (schedOf)

section
variable (p : Params)

/-- `Â[i, j]`, within `maxBounds`. -/
abbrev Am (σ : State) (i j : Nat) : Poly := aF maxBounds.rejNTT (rhoOf p σ) i j

/-- The slots of `h`, `y`, `ŷ` and `w`. -/
abbrev yBase : Nat := 1 + p.k
abbrev yhBase (_ : Params) : Nat := 1
abbrev wBase : Nat := 1 + p.k + p.ℓ
/-- The slots of the last polynomials of `y` of four iterations. -/
abbrev kpBase : Nat := 9 + 3 * p.k + 2 * p.ℓ

/-- `y[r]`, `ŷ[r]`, `w[i]` and `c̃` of the iteration with counter `κ`. -/
abbrev Yv (σ : State) (κ r : Nat) : Poly := toRq (yF p (rppOf p σ) κ r)
abbrev YHv (σ : State) (κ r : Nat) : Poly := yhF p (rppOf p σ) κ r
abbrev Wv (σ : State) (κ i : Nat) : Poly := wF p (Am p σ) (rppOf p σ) κ i
abbrev CTv (σ : State) (κ : Nat) : List Byte := ctF p (Am p σ) (muOf σ) (rppOf p σ) κ

/-- The iterations before `t` were rejected, within `maxBounds`. -/
abbrev RejT (σ : State) (t : Nat) : Prop :=
  Rej p (amat p (Am p σ)) ((List.range p.ℓ).map (S1v p σ)) ((List.range p.k).map (S2v p σ))
    ((List.range p.k).map (T0v p σ)) (muOf σ) (rppOf p σ) maxBounds 0 t

end

theorem aVal_ij {p : Params} {σ : State} {i j : Nat} (hj : j < p.ℓ) : aVal p σ (p.ℓ * i + j) = Am p σ i j := by
  have hl : 0 < p.ℓ := by omega_using [hj]
  have e1 : (p.ℓ * i + j) / p.ℓ = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hj, Nat.zero_add]
  have e2 : (p.ℓ * i + j) % p.ℓ = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  simp only [aVal, e1, e2]

/-! ## The head of an iteration -/

/-- Iteration `t`, whichever of its polynomials `refill` left. -/
structure IL0 (p : Params) (D : Nat) (SL : List String) (σ : State) (t : Nat) (s : State) : Prop where
  k : IK p D SL σ s
  kap : s.mem.readW (pa s (sc oKAP)) 64 = BitVec.ofNat 64 (p.ℓ * t)
  cnt : s.mem.readW (pa s (sc oCNT)) 64 = BitVec.ofNat 64 (814 - t)
  t_lt : t < 814
  rej : RejT p σ t

/-- The output that `aheadR` reads `y[r]` from. -/
abbrev ahP (p : Params) (r : Nat) : Ptr := (.rbx, (r8P p).2 + 680 * (r + 1))

/-- The last polynomials of `y` of iteration `t` and the others `refill` samples with it. -/
abbrev KpT (p : Params) (σ : State) (t : Nat) (s : State) : Prop :=
  p.ℓ % 4 = 1 → Fam s (kpBase p) 4 fun j => Yv p σ (p.ℓ * (4 * (t / 4) + j)) (p.ℓ - 1)

/-- For a variant that samples masks ahead (`withAhead`): `μ` before `W1`, and the output of the seeds of the
masks of iteration `t`. -/
structure AhT (p : Params) (σ : State) (t : Nat) (s : State) : Prop where
  mu : bytesAt s.mem (pa s hMsg) 64 = muOf σ
  out : ∀ r < p.ℓ, bytesAt s.mem (pa s (ahP p r)) (zLen p) = H (rppOf p σ ++ integerToBytes (p.ℓ * t + r) 2) (zLen p)

/-- A piece that writes `ws` keeps `AhT`. -/
def ahChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  keepB (sgB p) ws hMsg 64 && (List.range p.ℓ).all fun r => keepB (sgB p) ws (ahP p r) (zLen p)

theorem AhT.step {p : Params} {D : Nat} {σ s s' : State} {t : Nat} (h : AhT p σ t s) (L : Lay D SL (sgR p) (sgW p) s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : ahChk p ws = true) : AhT p σ t s' := by
  simp only [ahChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  exact ⟨(L.keepBytes hP hc.1).trans h.mu, fun r hr => (L.keepBytes hP (hc.2 r hr)).trans (h.out r hr)⟩

/-- The head of iteration `t`: every fourth one has yet to sample the last polynomials of `y`. -/
structure HL (p : Params) (D : Nat) (SL : List String) (σ : State) (t : Nat) (s : State) : Prop
    extends IL0 p D SL σ t s where
  kp : aheadSL SL = false → t % 4 ≠ 0 → KpT p σ t s
  ah : aheadSL SL = true → AhT p σ t s

/-- Iteration `t`, once `refill` ran. -/
structure IL (p : Params) (D : Nat) (SL : List String) (σ : State) (t : Nat) (s : State) : Prop
    extends IL0 p D SL σ t s where
  kp : aheadSL SL = false → KpT p σ t s
  mu : aheadSL SL = true → bytesAt s.mem (pa s hMsg) 64 = muOf σ

/-- A piece that writes `ws` keeps what decoding left (but `KAP` and `CNT`). -/
def ik0Chk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  idChk p ws p.ℓ p.k && keepB (sgB p) ws (sc oMS) 64

/-- … and the last polynomials of `y` of four iterations. -/
def ikChk (p : Params) (ws : List (Ptr × Nat)) : Bool := ik0Chk p ws && famChk (sgB p) ws (kpBase p) 4

/-- A piece that writes `ws` keeps `IL0`. -/
def il0Chk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  ik0Chk p ws && keepB (sgB p) ws (sc oKAP) 8 && keepB (sgB p) ws (sc oCNT) 8

/-- A piece that writes `ws` keeps `IL`. -/
def ilChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  il0Chk p ws && famChk (sgB p) ws (kpBase p) 4 && keepB (sgB p) ws hMsg 64

theorem IK.step0 {p : Params} {D : Nat} {σ s s' : State} (h : IK p D SL σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : ik0Chk p ws = true) : IK p D SL σ s' := by
  simp only [ik0Chk, Bool.and_eq_true] at hc
  exact ⟨h.d.step hP hc.1, (h.d.im.st.lay.keepBytes hP hc.2).trans h.rpp⟩

theorem IK.step {p : Params} {D : Nat} {σ s s' : State} (h : IK p D SL σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : ikChk p ws = true) : IK p D SL σ s' :=
  h.step0 hP ((Bool.and_eq_true _ _).mp hc).1

theorem KpT.step {p : Params} {D : Nat} {σ s s' : State} {t : Nat} (L : Lay D SL (sgR p) (sgW p) s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : famChk (sgB p) ws (kpBase p) 4 = true)
    (h : KpT p σ t s) : KpT p σ t s' := fun hl => Fam.keep L hP hc (h hl)

theorem IL0.step {p : Params} {D : Nat} {σ s s' : State} {t : Nat} (h : IL0 p D SL σ t s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : il0Chk p ws = true) : IL0 p D SL σ t s' := by
  simp only [il0Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have L := h.k.d.im.st.lay
  exact ⟨h.k.step0 hP h1, (L.keepW hP h2).trans h.kap, (L.keepW hP h3).trans h.cnt, h.t_lt, h.rej⟩

theorem IL.step {p : Params} {D : Nat} {σ s s' : State} {t : Nat} (h : IL p D SL σ t s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : ilChk p ws = true) : IL p D SL σ t s' := by
  simp only [ilChk, Bool.and_eq_true] at hc
  exact ⟨h.toIL0.step hP hc.1.1, fun hn => (h.kp hn).step h.k.d.im.st.lay hP hc.1.2,
    fun hy => (h.k.d.im.st.lay.keepBytes hP hc.2).trans (h.mu hy)⟩

/-- A piece that writes `ws` keeps `HL`. -/
def hlChk (p : Params) (ws : List (Ptr × Nat)) : Bool := ilChk p ws && ahChk p ws

theorem HL.step {p : Params} {D : Nat} {σ s s' : State} {t : Nat} (h : HL p D SL σ t s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : hlChk p ws = true) : HL p D SL σ t s' := by
  simp only [hlChk, ilChk, Bool.and_eq_true] at hc
  have L := h.k.d.im.st.lay
  exact ⟨h.toIL0.step hP hc.1.1.1, fun hn ht => (h.kp hn ht).step L hP hc.1.1.2, fun hy => (h.ah hy).step L hP hc.2⟩

theorem IL0.st {p : Params} {D : Nat} {σ s : State} {t : Nat} (h : IL0 p D SL σ t s) : St p D SL σ s := h.k.d.im.st

theorem IL.st {p : Params} {D : Nat} {σ s : State} {t : Nat} (h : IL p D SL σ t s) : St p D SL σ s := h.k.d.im.st

/-! ## `κ + r` -/

theorem setKap_ok (o r : Nat) (hr : r < 2 ^ 31) (s : State)
    (h1 : InRegions (s.rd ++ s.wr) (pa s (sc oKAP)) 8) (h2 : InRegions s.wr (pa s (sc o)) 1)
    (h3 : InRegions s.wr (pa s (sc (o + 1))) 1) :
    WP isa (.block (setKap o r)) s fun s' =>
      s'.mem = (s.mem.writeW (pa s (sc o))
        ((s.mem.readW (pa s (sc oKAP)) 64 + BitVec.ofNat 64 r).setWidth 8)).writeW
        (pa s (sc (o + 1))) (((s.mem.readW (pa s (sc oKAP)) 64 + BitVec.ofNat 64 r) >>> 8).setWidth 8) ∧
        Keep [.rax] s s' := by
  refine WP.keep [.rax] ?_ (by rfl)
  unfold setKap
  xrun [h1, h2, h3, sx_ofNat hr]

theorem integerToBytes_two (x : Nat) : integerToBytes x 2 = [BitVec.ofNat 8 x, BitVec.ofNat 8 (x / 256)] := by
  simp [integerToBytes, List.range_succ]

theorem kappa_bytes {x : Nat} (hx : x < 2 ^ 16) :
    [(BitVec.ofNat 64 x).setWidth 8, (BitVec.ofNat 64 x >>> 8).setWidth 8] = integerToBytes x 2 := by
  rw [integerToBytes_two]
  congr 1
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega

theorem add_one_ne (a : Addr) : a ≠ a + 1 := by
  intro h
  have := congrArg BitVec.toNat h
  have ha := a.isLt
  rw [BitVec.toNat_add] at this
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [e1] at this
  omega_using [this]

theorem bytes2_write (m : Mem) (a : Addr) (v w : Byte) :
    bytesAt ((m.writeW a v).writeW (a + 1) w) a 2 = [v, w] := by
  show [((m.writeW a v).writeW (a + 1) w) (a + BitVec.ofNat 64 0),
    ((m.writeW a v).writeW (a + 1) w) (a + BitVec.ofNat 64 1)] = _
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have e1 : a + BitVec.ofNat 64 1 = a + 1 := rfl
  rw [e0, e1, VG.Proof.MlKem.writeW8_apply, VG.Proof.MlKem.writeW8_apply, ifn (add_one_ne a), ifp rfl,
    VG.Proof.MlKem.writeW8_apply, ifp rfl]

/-- `κ + r` to `scratch + o`, as the two bytes of `ExpandMask`'s seed. -/
theorem setKap_okB {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay D SL rbs wbs s) {r x : Nat}
    {o : Nat} (hr : r < 2 ^ 31) (hx : x + r < 2 ^ 16) (h1 : inB (rbs ++ wbs) (sc oKAP) 8 = true)
    (h2 : inB wbs (sc o) 2 = true) (hk : s.mem.readW (pa s (sc oKAP)) 64 = BitVec.ofNat 64 x) :
    WP isa (.block (setKap o r)) s fun s' => PPostB D s s' [(sc o, 2)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      bytesAt s'.mem (pa s (sc o)) 2 = integerToBytes (x + r) 2 := by
  have e65 : pa s (sc (o + 1)) = pa s (sc o) + 1 := (pa_sc_add s o 1).symm
  have w2 := L.iW h2
  have c0 : (⟨pa s (sc o), 2⟩ : Region).Contains (pa s (sc o)) 1 := by
    have := contains_offset' (base := pa s (sc o)) (off := 0) (len := 1) (n := 2) (by omega_using []) (by decide)
    rwa [BitVec.add_zero] at this
  have c1 : (⟨pa s (sc o), 2⟩ : Region).Contains (pa s (sc (o + 1))) 1 := by
    rw [e65]; exact contains_offset' (off := 1) (by omega_using []) (by decide)
  have i0 : InRegions s.wr (pa s (sc o)) 1 := by
    have := inRegions_sub (off := 0) (l := 1) w2 (by omega_using []) (by decide)
    rwa [BitVec.add_zero] at this
  have i1 : InRegions s.wr (pa s (sc (o + 1))) 1 := by
    rw [e65]; exact inRegions_sub (off := 1) (l := 1) w2 (by omega_using []) (by decide)
  refine WP.mono_syms (setKap_ok o r hr s (L.iR h1) i0 i1) fun s' ⟨hm, k⟩ hy => ?_
  have hf : Frame [⟨pa s (sc o), 2⟩] s.mem s'.mem := by
    rw [hm]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c0).writeW (List.mem_singleton_self _) _ c1
  refine ⟨(postB_of_keep (D := D) k (by decide) hf hy (L.cW h2)).1, (postB_of_keep (D := D) k (by decide) hf hy (L.cW h2)).2, ?_⟩
  rw [hm, e65, bytes2_write, hk, ofNat64_add, kappa_bytes hx]

/-! ## `y` and `ŷ` -/

/-- The `m` slots from `b` hold the forward transform's output, `f 0, …, f (m - 1)`. -/
def FamH (mont : Bool) (s : State) (b m : Nat) (f : Nat → Poly) : Prop :=
  ∀ j < m, (hat mont).Is s.mem (pa s (pS (b + j))) (f j)

theorem FamH.keep {D : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay D SL rbs wbs s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) {b m : Nat} {f : Nat → Poly}
    (hc : famChk (rbs ++ wbs) ws b m = true) (h : FamH mont s b m f) : FamH mont s' b m f :=
  fun j hj => L.keepForm hP (famChk_one hc hj) (h j hj)

theorem FamH.snoc {s : State} {b m : Nat} {f : Nat → Poly} (h : FamH mont s b m f)
    (h' : (hat mont).Is s.mem (pa s (pS (b + m))) (f m)) : FamH mont s b (m + 1) f := fun j hj => by
  rcases (by omega_using [hj] : j < m ∨ j = m) with hj | rfl
  exacts [h j hj, h']

/-- Iteration `t`, with the first `r` polynomials of `y` and `ŷ`. -/
structure ICm (mont : Bool) (p : Params) (D : Nat) (SL : List String) (σ : State) (t r : Nat) (s : State) : Prop where
  l : IL p D SL σ t s
  y : Fam s (yBase p) r (Yv p σ (p.ℓ * t))
  yh : FamH mont s (yhBase p) r (YHv p σ (p.ℓ * t))

def icmChk (p : Params) (ws : List (Ptr × Nat)) (r : Nat) : Bool :=
  ilChk p ws && famChk (sgB p) ws (yBase p) r && famChk (sgB p) ws (yhBase p) r

theorem ICm.step {p : Params} {D : Nat} {σ s s' : State} {t r : Nat} (h : ICm mont p D SL σ t r s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : icmChk p ws r = true) : ICm mont p D SL σ t r s' := by
  simp only [icmChk, Bool.and_eq_true] at hc
  have L := h.l.st.lay
  exact ⟨h.l.step hP hc.1.1, Fam.keep L hP hc.1.2 h.y, FamH.keep L hP hc.2 h.yh⟩

/-! ## `y` and `ŷ`, four at a time -/

/-- Iteration `t`, with the first `ry` polynomials of `y` and the first `r` of `ŷ`. -/
structure ICy (mont : Bool) (p : Params) (D : Nat) (SL : List String) (σ : State) (t ry r : Nat) (s : State) : Prop where
  l : IL p D SL σ t s
  y : Fam s (yBase p) ry (Yv p σ (p.ℓ * t))
  yh : FamH mont s (yhBase p) r (YHv p σ (p.ℓ * t))

def icyChk (p : Params) (ws : List (Ptr × Nat)) (ry r : Nat) : Bool :=
  ilChk p ws && famChk (sgB p) ws (yBase p) ry && famChk (sgB p) ws (yhBase p) r

theorem ICy.step {p : Params} {D : Nat} {σ s s' : State} {t ry r : Nat} (h : ICy mont p D SL σ t ry r s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : icyChk p ws ry r = true) : ICy mont p D SL σ t ry r s' := by
  simp only [icyChk, Bool.and_eq_true] at hc
  have L := h.l.st.lay
  exact ⟨h.l.step hP hc.1.1, Fam.keep L hP hc.1.2 h.y, FamH.keep L hP hc.2 h.yh⟩

/-- What `ŷ[r]` needs of the layout, with `ry` polynomials of `y`. -/
def yhChk (p : Params) (ry r : Nat) : Bool :=
  let y := pS (yBase p + r)
  let yh := pS (yhBase p + r)
  fromChk (sgB p) (sgW p) yh y && icyChk p [(yh, 1024), (sc oPS, 1024)] ry r

/-- `ŷ[r]`, and that only it and the working space change. -/
theorem yhR_okF {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {t ry r : Nat}
    (hc : yhChk p ry r = true) (hr : r < ry) {s : State} (h : ICy P.montgomery p D SL σ t ry r s) :
    WP isa (yhR P p r) s fun s' =>
      ICy P.montgomery p D SL σ t ry (r + 1) s' ∧ PPostB D s s' [(pS (yhBase p + r), 1024), (sc oPS, 1024)] := by
  simp only [yhChk, Bool.and_eq_true] at hc
  obtain hy := h.y r hr
  refine WP.mono (nttAt_ok hP.nttFrom hP.sl.nttFrom h.l.st.lay hc.1 hy.1) fun s4 ⟨hP4, _, hq4⟩ => ?_
  have I4 := h.step hP4 hc.2
  refine ⟨⟨I4.l, I4.y, FamH.snoc I4.yh ?_⟩, hP4⟩
  rw [hP4.pa (pS_bases _)]
  have e : Form.canonical.val s.mem (pa s (pS (yBase p + r))) = _ := hy.2
  rw [e] at hq4
  exact hq4

theorem yhR_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {t ry r : Nat}
    (hc : yhChk p ry r = true) (hr : r < ry) {s : State} (h : ICy P.montgomery p D SL σ t ry r s) :
    WP isa (yhR P p r) s (ICy P.montgomery p D SL σ t ry (r + 1)) :=
  WP.mono (yhR_okF hP hc hr h) fun _ h => h.1

/-- Iteration `t`, with the first `4g` polynomials of `y` and `ŷ`, and the first `k` seeds at `o`. -/
structure SD (mont : Bool) (p : Params) (D : Nat) (SL : List String) (σ : State) (t o g k : Nat) (s : State) : Prop where
  m : ICm mont p D SL σ t (4 * g) s
  sd : ∀ j < k, bytesAt s.mem (pa s (sc (o + 66 * j))) 66 =
    rppOf p σ ++ integerToBytes (p.ℓ * t + (4 * g + j)) 2

/-- What seed `k` at `o` needs of the layout. -/
def ms4Chk (p : Params) (o g k : Nat) : Bool :=
  let w1 : List (Ptr × Nat) := [(sc (o + 66 * k), 64)]
  let w2 : List (Ptr × Nat) := [(sc (o + 66 * k + 64), 2)]
  copyChk (sgB p) (sgW p) (sc (o + 66 * k)) (sc oMS) 64 && icmChk p w1 (4 * g) && icmChk p w2 (4 * g) &&
    inB (sgB p) (sc oKAP) 8 && inB (sgW p) (sc (o + 66 * k + 64)) 2 &&
    keepB (sgB p) w2 (sc (o + 66 * k)) 64 &&
    (List.range k).all (fun j => keepB (sgB p) w1 (sc (o + 66 * j)) 66 &&
      keepB (sgB p) w2 (sc (o + 66 * j)) 66) &&
    decide (p.ℓ * 813 + (4 * g + k) < 2 ^ 16) && decide (4 * g + k < 2 ^ 31)

theorem ms4_ok {p : Params} {D : Nat} {σ : State} {t o g k : Nat} (hc : ms4Chk p o g k = true) {s : State}
    (h : SD mont p D SL σ t o g k s) : WP isa (cpM4 o g k) s (SD mont p D SL σ t o g (k + 1)) := by
  simp only [ms4Chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨cc, c1⟩, c2⟩, k1⟩, w2⟩, k12⟩, kd⟩, hx⟩, hr⟩ := hc
  have ht := h.m.l.t_lt
  have hx' : p.ℓ * t + (4 * g + k) < 2 ^ 16 := by
    have := Nat.mul_le_mul_left p.ℓ (show t ≤ 813 by omega_using [ht]); omega_using [hx, this]
  unfold cpM4
  refine WP.seq (WP.mono (copy_okB h.m.l.st.lay cc) fun s1 ⟨hP1, _, hb1⟩ => ?_)
  have I1 := h.m.step hP1 c1
  refine WP.mono (setKap_okB I1.l.st.lay hr hx' k1 w2 I1.l.kap) fun s2 ⟨hP2, _, hb2⟩ => ?_
  have I2 := I1.step hP2 c2
  refine ⟨I2, fun j hj => ?_⟩
  rcases (by omega_using [hj] : j < k ∨ j = k) with hj' | rfl
  · have kk := List.all_eq_true.mp kd j (List.mem_range.mpr hj')
    simp only [Bool.and_eq_true] at kk
    rw [I1.l.st.lay.keepBytes hP2 kk.2, h.m.l.st.lay.keepBytes hP1 kk.1]
    exact h.sd j hj'
  · rw [VG.Proof.MlKem.bytesAt_add _ _ 64 2, pa_sc_add, I1.l.st.lay.keepBytes hP2 k12, hP1.pa (sc_bases _), hb1,
      h.m.l.k.rpp, hP2.pa (sc_bases _), hb2]

/-- What `y[4g], …, y[4g + 3]` and their `ŷ` need of the layout. -/
def m4Chk (p : Params) (g : Nat) : Bool :=
  (List.range 4).all (ms4Chk p oMS4 g) && mask4Chk (sgB p) (sgW p) (yP p (4 * g)) (r8P p) &&
    icmChk p [(yP p (4 * g), 4096), (r8P p, 8192)] (4 * g) &&
    (List.range 4).all (fun r => yhChk p (4 * g + 4) (4 * g + r)) && decide (p.γ₁ = 2 ^ 17 ∨ p.γ₁ = 2 ^ 19)

theorem m4Chk_spec {p : Params} {g : Nat} (hc : m4Chk p g = true) :
    (∀ k < 4, ms4Chk p oMS4 g k = true) ∧ mask4Chk (sgB p) (sgW p) (yP p (4 * g)) (r8P p) = true ∧
      icmChk p [(yP p (4 * g), 4096), (r8P p, 8192)] (4 * g) = true ∧
      (∀ r, 4 * g ≤ r → r < 4 * g + 4 → yhChk p (4 * g + 4) r = true) ∧ (p.γ₁ = 2 ^ 17 ∨ p.γ₁ = 2 ^ 19) := by
  simp only [m4Chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hcp, cm⟩, c2⟩, hyh⟩, hγ⟩ := hc
  refine ⟨hcp, cm, c2, fun r h1 h2 => ?_, hγ⟩
  have := hyh (r - 4 * g) (by omega_using [h2])
  rwa [show 4 * g + (r - 4 * g) = r by omega_using [h1]] at this

/-- The call of `vg_mldsa_expand_mask_poly4`, from the four seeds of `MS4`. -/
theorem m4call_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ha : P.ahead p.ℓ = none)
    (hsl : P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1) {σ : State} {t g : Nat}
    (hγ : p.γ₁ = 2 ^ 17 ∨ p.γ₁ = 2 ^ 19) (cm : mask4Chk (sgB p) (sgW p) (yP p (4 * g)) (r8P p) = true)
    (c2 : icmChk p [(yP p (4 * g), 4096), (r8P p, 8192)] (4 * g) = true) {s : State} (h : SD P.montgomery p D SL σ t oMS4 g 4 s) :
    WP isa (mask4At P p.ℓ p.γ₁ (yP p (4 * g)) (r8P p)) s (ICy P.montgomery p D SL σ t (4 * g + 4) (4 * g)) := by
  refine WP.mono (mask4Call_ok hP ha hsl h.m.l.st.lay hγ cm) fun s2 ⟨hP2, _, hq2⟩ => ?_
  have I2 := h.m.step hP2 c2
  refine ⟨I2.l, fun j hj => ?_, I2.yh⟩
  rcases (by omega_using [] : j < 4 * g ∨ 4 * g ≤ j) with hj' | hj'
  · exact I2.y j hj'
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ j = 4 * g + k := ⟨j - 4 * g, by omega_using [hj], by omega_using [hj']⟩
    have hq := hq2 k hk
    rw [seed66, pa_sc_add, h.sd k hk] at hq
    show PolyIs s2.mem (pa s2 (pS (yBase p + (4 * g + k)))) _
    rw [hP2.pa (pS_bases _), ← Nat.add_assoc, ← pa_poly4]
    exact hq

theorem mask4_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ha : P.ahead p.ℓ = none)
    (hsl : P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1) {σ : State} {t g : Nat}
    (hc : m4Chk p g = true) {s : State} (h : ICm P.montgomery p D SL σ t (4 * g) s) :
    WP isa (mask4 P p g) s (ICm P.montgomery p D SL σ t (4 * (g + 1))) := by
  obtain ⟨hcp, cm, c2, hyh, hγ⟩ := m4Chk_spec hc
  unfold mask4
  refine WP.seq (WP.mono (seqR_ok (I := fun k => SD P.montgomery p D SL σ t oMS4 g k) 4 0
    (fun k _ hk s hs => ms4_ok (hcp k (by omega_using [hk])) hs) s ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun s1 hs1 => ?_)
  rw [Nat.zero_add] at hs1
  refine WP.seq (WP.mono (m4call_ok hP ha hsl hγ cm c2 hs1) fun s2 hs2 => ?_)
  exact WP.mono (seqR_ok (I := fun r => ICy P.montgomery p D SL σ t (4 * g + 4) r) 4 (4 * g)
    (fun r h1 hr s hs => yhR_ok hP (hyh r h1 hr) (by omega_using [hr]) hs) s2 hs2)
    fun s3 hs3 => ⟨hs3.l, hs3.y, hs3.yh⟩

/-! ## `y` and `ŷ`, eight at a time -/

/-- What `y` and `ŷ`, eight at a time, need of the layout. -/
def m8Chk (p : Params) : Bool :=
  (List.range 8).all (ms4Chk p oMS8 0) && mask8Chk (sgB p) (sgW p) (yP p 0) (r8P p) &&
    icmChk p [(yP p 0, 8192), (r8P p, 7840)] 0 && (List.range p.ℓ).all (fun r => yhChk p p.ℓ r) &&
    decide (p.γ₁ = 2 ^ 17 ∨ p.γ₁ = 2 ^ 19) && decide (p.ℓ ≤ 8)

theorem m8Chk_spec {p : Params} (hc : m8Chk p = true) :
    (∀ k < 8, ms4Chk p oMS8 0 k = true) ∧ mask8Chk (sgB p) (sgW p) (yP p 0) (r8P p) = true ∧
      icmChk p [(yP p 0, 8192), (r8P p, 7840)] 0 = true ∧ (∀ r < p.ℓ, yhChk p p.ℓ r = true) ∧
      (p.γ₁ = 2 ^ 17 ∨ p.γ₁ = 2 ^ 19) ∧ p.ℓ ≤ 8 := by
  simp only [m8Chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hcp, cm⟩, c2⟩, hyh⟩, hγ⟩, hl⟩ := hc
  exact ⟨hcp, cm, c2, hyh, hγ, hl⟩

/-- The call of `vg_mldsa_expand_mask_poly8`, from the eight seeds of `MS8`. -/
theorem m8call_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ha : P.ahead p.ℓ = none)
    (hsl : P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8).1) {σ : State} {t : Nat}
    (hγ : p.γ₁ = 2 ^ 17 ∨ p.γ₁ = 2 ^ 19) (cm : mask8Chk (sgB p) (sgW p) (yP p 0) (r8P p) = true)
    (c2 : icmChk p [(yP p 0, 8192), (r8P p, 7840)] 0 = true) (hl : p.ℓ ≤ 8) {s : State} (h : SD P.montgomery p D SL σ t oMS8 0 8 s) :
    WP isa (mask8At P p.ℓ p.γ₁ (yP p 0) (r8P p)) s (ICy P.montgomery p D SL σ t p.ℓ 0) := by
  refine WP.mono (mask8Call_ok hP ha hsl h.m.l.st.lay hγ cm) fun s2 ⟨hP2, _, hq2⟩ => ?_
  have I2 := h.m.step hP2 c2
  refine ⟨I2.l, fun j hj => ?_, I2.yh⟩
  have hj8 : j < 8 := by omega_using [hj, hl]
  have hq := hq2 j hj8
  rw [seed66, pa_sc_add, h.sd j hj8, Nat.mul_zero, Nat.zero_add] at hq
  show PolyIs s2.mem (pa s2 (pS (yBase p + j))) _
  rw [hP2.pa (pS_bases _), ← pa_poly4]
  exact hq

theorem mask8_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ha : P.ahead p.ℓ = none)
    (hsl : P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8).1) {σ : State} {t : Nat}
    (hc : m8Chk p = true) {s : State} (h : ICm P.montgomery p D SL σ t 0 s) :
    WP isa (mask8 P p) s (ICm P.montgomery p D SL σ t p.ℓ) := by
  obtain ⟨hcp, cm, c2, hyh, hγ, hl⟩ := m8Chk_spec hc
  unfold mask8
  refine WP.seq (WP.mono (seqR_ok (I := fun k => SD P.montgomery p D SL σ t oMS8 0 k) 8 0
    (fun k _ hk s hs => ms4_ok (hcp k (by omega_using [hk])) hs) s ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun s1 hs1 => ?_)
  rw [Nat.zero_add] at hs1
  refine WP.seq (WP.mono (m8call_ok hP ha hsl hγ cm c2 hl hs1) fun s2 hs2 => ?_)
  exact WP.mono (seqR_ok (I := fun r => ICy P.montgomery p D SL σ t p.ℓ r) p.ℓ 0
    (fun r _ hr s hs => yhR_ok hP (hyh r (by omega_using [hr])) (by omega_using [hr]) hs) s2 hs2)
    fun s3 hs3 => by rw [Nat.zero_add] at hs3; exact ⟨hs3.l, hs3.y, hs3.yh⟩

/-! ## The last polynomials of `y` of four iterations -/

/-- The first `k` seeds of `MS4`, for the last polynomials of `y` of the iterations from `t`. -/
structure SK (p : Params) (D : Nat) (SL : List String) (σ : State) (t k : Nat) (s : State) : Prop where
  l : IL0 p D SL σ t s
  sd : ∀ j < k, bytesAt s.mem (pa s (sc (oMS4 + 66 * j))) 66 =
    rppOf p σ ++ integerToBytes (p.ℓ * t + (p.ℓ - 1 + p.ℓ * j)) 2

/-- What seed `k` of `MS4` needs of the layout. -/
def skChk (p : Params) (k : Nat) : Bool :=
  let w1 : List (Ptr × Nat) := [(sc (oMS4 + 66 * k), 64)]
  let w2 : List (Ptr × Nat) := [(sc (oMS4 + 66 * k + 64), 2)]
  copyChk (sgB p) (sgW p) (sc (oMS4 + 66 * k)) (sc oMS) 64 && il0Chk p w1 && il0Chk p w2 &&
    inB (sgB p) (sc oKAP) 8 && inB (sgW p) (sc (oMS4 + 66 * k + 64)) 2 &&
    keepB (sgB p) w2 (sc (oMS4 + 66 * k)) 64 &&
    (List.range k).all (fun j => keepB (sgB p) w1 (sc (oMS4 + 66 * j)) 66 &&
      keepB (sgB p) w2 (sc (oMS4 + 66 * j)) 66) &&
    decide (p.ℓ * 813 + (p.ℓ - 1 + p.ℓ * k) < 2 ^ 16)

theorem cpK_ok {p : Params} {D : Nat} {σ : State} {t k : Nat} (hc : skChk p k = true) {s : State}
    (h : SK p D SL σ t k s) : WP isa (cpK p k) s (SK p D SL σ t (k + 1)) := by
  simp only [skChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨cc, c1⟩, c2⟩, k1⟩, w2⟩, k12⟩, kd⟩, hx⟩ := hc
  have ht := h.l.t_lt
  have hx' : p.ℓ * t + (p.ℓ - 1 + p.ℓ * k) < 2 ^ 16 := by
    have := Nat.mul_le_mul_left p.ℓ (show t ≤ 813 by omega_using [ht]); omega_using [hx, this]
  unfold cpK
  refine WP.seq (WP.mono (copy_okB h.l.st.lay cc) fun s1 ⟨hP1, _, hb1⟩ => ?_)
  have I1 := h.l.step hP1 c1
  refine WP.mono (setKap_okB I1.st.lay (by omega_using [hx']) hx' k1 w2 I1.kap) fun s2 ⟨hP2, _, hb2⟩ => ?_
  refine ⟨I1.step hP2 c2, fun j hj => ?_⟩
  rcases (by omega_using [hj] : j < k ∨ j = k) with hj' | rfl
  · have kk := List.all_eq_true.mp kd j (List.mem_range.mpr hj')
    simp only [Bool.and_eq_true] at kk
    rw [I1.st.lay.keepBytes hP2 kk.2, h.l.st.lay.keepBytes hP1 kk.1]
    exact h.sd j hj'
  · rw [VG.Proof.MlKem.bytesAt_add _ _ 64 2, pa_sc_add, I1.st.lay.keepBytes hP2 k12, hP1.pa (sc_bases _), hb1,
      h.l.k.rpp, hP2.pa (sc_bases _), hb2]

/-- What `refill` needs of the layout. -/
def rfChk (p : Params) : Bool :=
  (List.range 4).all (skChk p) && mask4Chk (sgB p) (sgW p) (kpP p 0) (r8P p) &&
    il0Chk p [(kpP p 0, 4096), (r8P p, 8192)] && ilChk p [] && inB (sgB p) (sc oKAP) 8 &&
    decide (p.γ₁ = 2 ^ 17 ∨ p.γ₁ = 2 ^ 19)

theorem and_three (x : Nat) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x &&& 3 = BitVec.ofNat 64 (x % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)]
  exact Nat.and_two_pow_sub_one_eq_mod x 2

theorem mod4_mul {l t : Nat} (hl : l % 4 = 1) : l * t % 4 = t % 4 := by
  rw [Nat.mul_mod, hl, Nat.one_mul, Nat.mod_mod]

/-- `κ mod 4`, which is `t mod 4`. -/
theorem kapMod_ok {p : Params} {D : Nat} {σ : State} {t : Nat} (hl : p.ℓ % 4 = 1) (hl' : p.ℓ < 2 ^ 31) (hi : inB (sgB p) (sc oKAP) 8 = true)
    {s : State} (h : IL0 p D SL σ t s) :
    WP isa (.block [.mov .rax (.mem (VG.Impl.MlKem.X86_64.at_ .rbx oKAP)), .alu .and .rax (.imm 3)]) s fun s' =>
      PPostB D s s' [] ∧ s'.zf = some (t % 4 == 0) := by
  have L := h.st.lay
  refine WP.mono_syms (WP.keep [.rax] (Q := fun s' => s'.mem = s.mem ∧
      s'.zf = some (s.mem.readW (pa s (sc oKAP)) 64 &&& 3 == 0)) (by xrun [L.iR hi]) (by rfl))
    fun s1 ⟨⟨hm, hz⟩, k⟩ hy => ?_
  have hf : Frame [] s.mem s1.mem := by rw [hm]; exact Frame.refl _ _
  refine ⟨(postB_of_keep (D := D) k (by decide) hf hy Covers.nil).1, ?_⟩
  have ht := h.t_lt
  have hb : p.ℓ * t < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hl') (Nat.le_of_lt ht); omega_using [this]
  rw [hz, h.kap, and_three _ hb, mod4_mul hl, VG.Proof.MlKem.X86_64.ofNat64_beq_zero (by omega_using [])]
  rfl

/-- The call of `refill`. -/
theorem kpCall_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ha : P.ahead p.ℓ = none)
    (hsl : P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1) {σ : State} {t : Nat}
    (ho : aheadSL SL = false) (hc : rfChk p = true) (ht : t % 4 = 0) {s : State} (h : SK p D SL σ t 4 s) :
    WP isa (mask4At P p.ℓ p.γ₁ (kpP p 0) (r8P p)) s (IL p D SL σ t) := by
  simp only [rfChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨_, cm⟩, c2⟩, _⟩, _⟩, hγ⟩ := hc
  refine WP.mono (mask4Call_ok hP ha hsl h.l.st.lay hγ cm) fun s2 ⟨hP2, _, hq2⟩ =>
    ⟨h.l.step hP2 c2, fun _ hl k hk => ?_, fun hy => absurd (ho.symm.trans hy) (by decide)⟩
  have hq := hq2 k hk
  rw [seed66, pa_sc_add, h.sd k hk] at hq
  show PolyIs s2.mem (pa s2 (pS (kpBase p + k))) (toRq (yF p (rppOf p σ) (p.ℓ * (4 * (t / 4) + k)) (p.ℓ - 1)))
  rw [hP2.pa (pS_bases _), show 4 * (t / 4) + k = t + k by omega_using [ht], yF,
    show p.ℓ * (t + k) + (p.ℓ - 1) = p.ℓ * t + (p.ℓ - 1 + p.ℓ * k) by rw [Nat.mul_add]; omega_using [], ← pa_poly4]
  exact hq

theorem refill_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) (ha : P.ahead p.ℓ = none) {σ : State} {t : Nat}
    (hc : rfChk p = true) (hl' : p.ℓ < 2 ^ 31) {s : State} (h : HL p D SL σ t s) : WP isa (refill P p) s (IL p D SL σ t) := by
  have hc' := hc
  simp only [rfChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
  obtain ⟨⟨⟨⟨⟨hk, _⟩, _⟩, c0⟩, hi⟩, _⟩ := hc'
  unfold refill
  cases e : p.ℓ % 4 == 1
  · exact WP.block_nil ⟨h.toIL0, fun _ hl => absurd (beq_iff_eq.mpr hl) (by rw [e]; decide),
      fun hy => absurd ((hd.off ha).symm.trans hy) (by decide)⟩
  · refine WP.seq (WP.mono (kapMod_ok (beq_iff_eq.mp e) hl' hi h.toIL0) fun s1 ⟨hP1, hz⟩ => ?_)
    simp only [ilChk, Bool.and_eq_true] at c0
    have I1 := h.toIL0.step hP1 c0.1.1
    refine WP.ite (t % 4 == 0) hz (fun ht => ?_) fun ht => ?_
    · refine WP.seq (WP.mono (seqR_ok (I := fun k => SK p D SL σ t k) 4 0
        (fun k _ hk' s hs => cpK_ok (hk k (by omega_using [hk'])) hs) s1 ⟨I1, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        fun s2 hs2 => ?_)
      rw [Nat.zero_add] at hs2
      exact kpCall_ok hP ha (DotSl.mask4 hd (by have := beq_iff_eq.mp e; omega_using [this])) (hd.off ha) hc (beq_iff_eq.mp ht) hs2
    · exact WP.block_nil ⟨I1, fun hn => (h.kp hn (beq_eq_false_iff_ne.mp ht)).step h.st.lay hP1 c0.1.2,
        fun hy => absurd ((hd.off ha).symm.trans hy) (by decide)⟩

/-- `y`, `ŷ`, and in `rax` where the last polynomial of `y` is, but for the offset of the first of them. -/
structure IKa (mont : Bool) (p : Params) (D : Nat) (SL : List String) (σ : State) (t : Nat) (s : State) : Prop where
  m : ICm mont p D SL σ t (p.ℓ - 1) s
  ax : s.gpr .rax = s.gpr .rbx + BitVec.ofNat 64 (1024 * (t % 4))

/-- What `kept` needs of the layout. -/
def kpChk (p : Params) : Bool :=
  let y := yP p (p.ℓ - 1)
  (List.range 4).all (fun j => copyChk (sgB p) (sgW p) y (pS (kpBase p + j)) 1024) && icmChk p [] (p.ℓ - 1) &&
    icmChk p [(y, 1024)] (p.ℓ - 1) && yhChk p p.ℓ (p.ℓ - 1) && inB (sgB p) (sc oKAP) 8 && decide (0 < p.ℓ)

theorem kpAddr_ok {p : Params} {D : Nat} {σ : State} {t : Nat} (hl : p.ℓ % 4 = 1) (hl' : p.ℓ < 2 ^ 31) (hc : kpChk p = true)
    {s : State} (h : ICm mont p D SL σ t (p.ℓ - 1) s) :
    WP isa (.block [.mov .rax (.mem (VG.Impl.MlKem.X86_64.at_ .rbx oKAP)), .alu .and .rax (.imm 3), .shift .shl .rax 10,
      .alu .add .rax (.reg .rbx)]) s (IKa mont p D SL σ t) := by
  simp only [kpChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, c0⟩, _⟩, _⟩, hi⟩, _⟩ := hc
  have L := h.l.st.lay
  refine WP.mono_syms (WP.keep [.rax] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rax = ((s.mem.readW (pa s (sc oKAP)) 64 &&& 3) <<< 10) + s.gpr .rbx) (by xrun [L.iR hi]) (by rfl))
    fun s1 ⟨⟨hm, hx⟩, k⟩ hy => ?_
  have hf : Frame [] s.mem s1.mem := by rw [hm]; exact Frame.refl _ _
  have hP : PPostB D s s1 [] := (postB_of_keep (D := D) k (by decide) hf hy Covers.nil).1
  refine ⟨h.step hP c0, ?_⟩
  have ht := h.l.t_lt
  have hb : p.ℓ * t < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hl') (Nat.le_of_lt ht); omega_using [this]
  rw [hx, h.l.kap, and_three _ hb, mod4_mul hl, k.gpr (by decide), BitVec.add_comm,
    (by decide : ∀ x < 4, BitVec.ofNat 64 x <<< 10 = BitVec.ofNat 64 (1024 * x)) _ (Nat.mod_lt t (by decide))]

theorem kpCopy_ok {p : Params} {D : Nat} {σ : State} {t : Nat} (ho : aheadSL SL = false) (hl : p.ℓ % 4 = 1) (hc : kpChk p = true)
    {s : State} (h : IKa mont p D SL σ t s) :
    WP isa (copy (yP p (p.ℓ - 1)) (.rax, (kpP p 0).2) 1024) s (ICy mont p D SL σ t p.ℓ (p.ℓ - 1)) := by
  simp only [kpChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨cc, _⟩, c1⟩, _⟩, _⟩, hl0⟩ := hc
  have h4 : t % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨w, i, d, h0, hn, od, _, _⟩ := copyChk_spec (cc _ h4)
  obtain ⟨_, _, _, _, _, _, os, _⟩ := copyChk_spec (cc 0 (by decide))
  have L := h.m.l.st.lay
  have e : pa s (.rax, (kpP p 0).2) = pa s (pS (kpBase p + t % 4)) := by
    show s.gpr .rax + BitVec.ofNat 64 (oP (kpBase p)) = s.gpr .rbx + BitVec.ofNat 64 (oP (kpBase p + t % 4))
    rw [h.ax, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 1024 * (t % 4) + oP (kpBase p) = oP (kpBase p + t % 4) by
      simp only [oP]; omega_using []]
  refine WP.mono_syms (copy_ok (yP p (p.ℓ - 1)) (.rax, (kpP p 0).2) 1024 h0 hn od os (show Reg.rax ≠ Reg.rdi by decide) s
    (by rw [e]; exact L.iR i) (L.iW w) (by rw [e]; exact L.disj d)) fun s' ⟨hb, hf, k⟩ hy => ?_
  have hP : PPostB D s s' [(yP p (p.ℓ - 1), 1024)] := (postB_of_keep (D := D) k (by decide) hf hy (L.cW w)).1
  have I := h.m.step hP c1
  have hy := Fam.snoc I.y (f := Yv p σ (p.ℓ * t)) (by
    show PolyIs s'.mem (pa s' (pS (yBase p + (p.ℓ - 1)))) _
    rw [hP.pa (pS_bases _)]
    rw [e] at hb
    have : Pl s (kpBase p + t % 4) (Yv p σ (p.ℓ * (4 * (t / 4) + t % 4)) (p.ℓ - 1)) := h.m.l.kp ho hl _ h4
    rw [Nat.div_add_mod] at this
    exact polyIs_of_bytes hb this)
  rw [Nat.sub_add_cancel hl0] at hy
  exact ⟨I.l, hy, I.yh⟩

theorem kept_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {t : Nat} (ho : aheadSL SL = false)
    (hl : p.ℓ % 4 = 1) (hl' : p.ℓ < 2 ^ 31) (hc : kpChk p = true) {s : State} (h : ICm P.montgomery p D SL σ t (p.ℓ - 1) s) :
    WP isa (kept P p) s (ICm P.montgomery p D SL σ t p.ℓ) := by
  have hc' := hc
  simp only [kpChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨_, cy⟩, _⟩, hl0⟩ := hc'
  unfold kept
  refine WP.seq (WP.mono (kpAddr_ok hl hl' hc h) fun s1 h1 => WP.seq (WP.mono (kpCopy_ok ho hl hc h1) fun s2 h2 =>
    WP.mono (yhR_ok hP cy (by omega_using [hl0]) h2) fun s3 h3 => ?_))
  rw [Nat.sub_add_cancel hl0] at h3
  exact ⟨h3.l, h3.y, h3.yh⟩

/-- What `y` and `ŷ` need of the layout. -/
def restChk (p : Params) : Bool :=
  decide (p.ℓ < 2 ^ 31) && (bif p.ℓ % 4 == 3 then m8Chk p else
    ((List.range (p.ℓ / 4)).all (m4Chk p) && (bif p.ℓ % 4 == 1 then kpChk p else p.ℓ % 4 == 0)))

theorem restChk_lt {p : Params} (hc : restChk p = true) : p.ℓ < 2 ^ 31 :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1

theorem maskRest_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) (ho : aheadSL SL = false) {p : Params} {σ : State} {t : Nat}
    (hl' : p.ℓ < 2 ^ 31) (hc : (bif p.ℓ % 4 == 1 then kpChk p else p.ℓ % 4 == 0) = true) {s : State}
    (h : ICm P.montgomery p D SL σ t (4 * (p.ℓ / 4)) s) : WP isa (maskRest P p) s (ICm P.montgomery p D SL σ t p.ℓ) := by
  unfold maskRest
  cases e1 : p.ℓ % 4 == 1
  · rw [e1, Bool.cond_false] at hc
    rw [Bool.cond_false]
    refine WP.block_nil ?_
    rwa [show 4 * (p.ℓ / 4) = p.ℓ by have := beq_iff_eq.mp hc; omega_using [this]] at h
  · rw [e1, Bool.cond_true] at hc
    rw [Bool.cond_true]
    have hl := beq_iff_eq.mp e1
    rw [show 4 * (p.ℓ / 4) = p.ℓ - 1 by omega_using [hl]] at h
    exact kept_ok hP ho hl hl' hc h

theorem maskY_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) (ha : P.ahead p.ℓ = none) {σ : State} {t : Nat}
    (hc : restChk p = true) {s : State} (h : ICm P.montgomery p D SL σ t 0 s) : WP isa (maskY P p) s (ICm P.montgomery p D SL σ t p.ℓ) := by
  unfold maskY
  simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hl', hc⟩ := hc
  cases e : p.ℓ % 4 == 3
  · rw [Bool.cond_false]
    rw [e, Bool.cond_false] at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hm4, hrest⟩ := hc
    have hl3 := beq_eq_false_iff_ne.mp e
    refine WP.seq (WP.mono (seqR_ok (I := fun g => ICm P.montgomery p D SL σ t (4 * g)) (p.ℓ / 4) 0
      (fun g _ hg s hs => mask4_ok hP ha (DotSl.mask4 hd hl3) (hm4 g (by omega_using [hg])) hs) s h) fun s0 hs0 => ?_)
    rw [Nat.zero_add] at hs0
    exact maskRest_ok hP (hd.off ha) hl' hrest hs0
  · rw [Bool.cond_true]
    rw [e, Bool.cond_true] at hc
    exact mask8_ok hP ha (DotSl.mask8 hd (beq_iff_eq.mp e)) hc h

/-! ## Masks sampled ahead -/

/-- `SHAKE256` of `B` from its bytes. -/
theorem bytesAt_H {m : Mem} {a : Addr} {B : List Byte} {n : Nat}
    (h : ∀ q < n, m (a + BitVec.ofNat 64 q) = VG.Proof.Sha3.Seed66.sByte B q) : bytesAt m a n = H B n := by
  have hl : (H B n).length = n := VG.Proof.Sha3.length_squeeze (by decide) (by decide) _ _
  refine List.ext_getElem (by rw [hl, VG.Proof.MlKem.bytesAt_length]) fun i h1 h2 => ?_
  have e := VG.Proof.MlDsa.X86_64.Mask4.H_getD B (hl ▸ h2)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e
  rw [e, ← h i (hl ▸ h2)]
  simp only [bytesAt, List.getElem_map, List.getElem_range]

/-- The word at `AH` says whether the variant samples masks ahead. -/
theorem testAhead_ok {D : Nat} {σ s : State} (ht : Top σ s) (hσ : σ.gpr .r10 = if aheadSL SL then 1 else 0)
    (hin : InRegions (s.rd ++ s.wr) (pa s (sc oAH)) 8) :
    WP isa (.block [.mov .rax (.mem (VG.Impl.MlKem.X86_64.at_ .rbx oAH)), .alu .test .rax (.reg .rax)]) s fun s' =>
      PPostB D s s' [] ∧ s'.zf = some (!aheadSL SL) := by
  have e := ht.ah
  simp only [pa] at hin e
  refine WP.mono_syms (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun s' => s'.mem = s.mem ∧
      s'.zf = some (s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 oAH) 64 &&&
        s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 oAH) 64 == 0)) (by xrun [hin]) (by decide))
    fun s' ⟨⟨hm, hz⟩, k⟩ hy => ⟨(postB_of_keep (D := D) k (by decide) (W := []) (by rw [hm]; exact Frame.refl _ _) hy
      Covers.nil).1, ?_⟩
  rw [hz, e, BitVec.and_self, hσ]
  cases aheadSL SL <;> rfl

theorem withAhead_ok {P : Prims} {D : Nat} {p : Params} (hd : DotSl P p SL) (hin : inB (sgB p) (sc oAH) 8 = true)
    {a b : Prog isa} {σ s : State} (hpre : (signKS p D SL).pre σ) (hs : St p D SL σ s) {Q : State → Prop}
    (ha : aheadSL SL = true → (P.ahead p.ℓ).isSome = true → ∀ s', PPostB D s s' [] → WP isa a s' Q)
    (hb : aheadSL SL = false → P.ahead p.ℓ = none → ∀ s', PPostB D s s' [] → WP isa b s' Q) :
    WP isa (withAhead P p.ℓ a b) s Q := by
  have h2 := hd.2.1
  unfold withAhead
  cases hv : P.viaSlots
  · rw [ifn (by decide)]
    cases e : aheadSL SL
    · rw [e] at h2
      rw [ifn (by rw [h2]; decide)]
      exact hb e (by simpa using h2) s (PostB.refl _ _ _)
    · rw [e] at h2
      rw [ifp h2]
      exact ha e h2 s (PostB.refl _ _ _)
  · rw [ifp rfl]
    have hne : SL ≠ [] := by
      rintro rfl
      exact absurd (hd.1 hv).2.1 (by simp)
    refine WP.seq (WP.mono (testAhead_ok (D := D) hs.top (hpre.2.2.2.2 hne) (hs.lay.iR hin)) fun s1 ⟨hP1, hz⟩ => ?_)
    refine WP.ite (M := isa) (aheadSL SL) (show s1.zf.map (!·) = _ by rw [hz, Option.map_some, Bool.not_not])
      (fun e => ha e (h2.trans e) s1 hP1) fun e => hb e (by rw [e] at h2; simpa using h2) s1 hP1

/-- What `y[r]` from its output needs of the layout. -/
def aheadRChk (p : Params) (r : Nat) : Bool :=
  rwChk (sgB p) (sgW p) (ahP p r) (zLen p) (yP p r) 1024 && icyChk p [(yP p r, 1024)] r r && yhChk p (r + 1) r &&
    ahChk p [(yP p r, 1024)] && ahChk p [(pS (yhBase p + r), 1024), (sc oPS, 1024)] &&
    decide ((p.γ₁ - 1, p.γ₁) ∈ bitPackParams) && decide (zLen p = 32 * bitlen (p.γ₁ - 1 + p.γ₁))

theorem aheadRChk_spec {p : Params} {r : Nat} (hc : aheadRChk p r = true) :
    rwChk (sgB p) (sgW p) (ahP p r) (zLen p) (yP p r) 1024 = true ∧ icyChk p [(yP p r, 1024)] r r = true ∧
      yhChk p (r + 1) r = true ∧ ahChk p [(yP p r, 1024)] = true ∧
      ahChk p [(pS (yhBase p + r), 1024), (sc oPS, 1024)] = true ∧
      (p.γ₁ - 1, p.γ₁) ∈ bitPackParams ∧ zLen p = 32 * bitlen (p.γ₁ - 1 + p.γ₁) := by
  simpa only [aheadRChk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc

/-- `y` and `ŷ` before `r`, and the output for all. -/
abbrev IAr (mont : Bool) (p : Params) (D : Nat) (SL : List String) (σ : State) (t r : Nat) (s : State) : Prop :=
  ICy mont p D SL σ t r r s ∧ AhT p σ t s

theorem aheadBup_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {t r : Nat}
    (hc : aheadRChk p r = true) (hr : r < p.ℓ) {s : State} (h : IAr P.montgomery p D SL σ t r s) :
    WP isa (bitUnpackAt P (ahP p r) (zLen p) (p.γ₁ - 1) p.γ₁ (yP p r)) s fun s' =>
      ICy P.montgomery p D SL σ t (r + 1) r s' ∧ AhT p σ t s' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := aheadRChk_spec hc
  refine WP.mono (bupAt_ok hP h.1.l.st.lay c6 c7 c1) fun s1 ⟨hP1, _, hq⟩ => ?_
  have I := h.1.step hP1 c2
  refine ⟨⟨I.l, Fam.snoc I.y ?_, I.yh⟩, h.2.step h.1.l.st.lay hP1 c4⟩
  show PolyIs s1.mem (pa s1 (pS (yBase p + r))) _
  rw [hP1.pa (pS_bases _)]
  rw [h.2.out r hr] at hq
  exact hq

theorem aheadR_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {t r : Nat}
    (hc : aheadRChk p r = true) (hr : r < p.ℓ) {s : State} (h : IAr P.montgomery p D SL σ t r s) :
    WP isa (aheadR P p r) s (IAr P.montgomery p D SL σ t (r + 1)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := aheadRChk_spec hc
  unfold aheadR
  refine WP.seq (WP.mono (aheadBup_ok hP hc hr h) fun s1 h1 => ?_)
  exact WP.mono (yhR_okF hP c3 (Nat.lt_succ_self r) h1.1) fun s2 ⟨h2, hP2⟩ => ⟨h2, h1.2.step h1.1.l.st.lay hP2 c5⟩

theorem HL.ar {p : Params} {D : Nat} {σ : State} {t : Nat} {s : State} (h : HL p D SL σ t s) (hy : aheadSL SL = true) :
    IAr mont p D SL σ t 0 s :=
  ⟨⟨⟨h.toIL0, fun hn => absurd (hn.symm.trans hy) (by decide), fun hy => (h.ah hy).mu⟩,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩, h.ah hy⟩

theorem aheadY_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {t : Nat}
    (hc : ∀ r < p.ℓ, aheadRChk p r = true) {s : State} (h : IAr P.montgomery p D SL σ t 0 s) :
    WP isa (seqR (aheadR P p) 0 p.ℓ) s (ICm P.montgomery p D SL σ t p.ℓ) :=
  WP.mono (seqR_ok (I := fun r => IAr P.montgomery p D SL σ t r) p.ℓ 0
    (fun r _ hr s hs => aheadR_ok hP (hc r (by omega_using [hr])) (by omega_using [hr]) hs) s h) fun s hs => by
      rw [Nat.zero_add] at hs; exact ⟨hs.1.l, hs.1.y, hs.1.yh⟩

/-- What the call writes. -/
abbrev ahW (p : Params) : List (Ptr × Nat) := [(r8P p, 6528), (sc 0, 200), (((r8P p).1, (r8P p).2 + 6528), 4648)]

/-- What the call needs of the layout. -/
def ahcChk (p : Params) : Bool :=
  aheadChk (sgB p) (sgW p) (136 * (schedOf p.ℓ).blocks) hMsg (r8P p) && keepB (sgB p) (ahW p) hMsg 64 && decide (p.ℓ ≤ (schedOf p.ℓ).masks) && decide (zLen p ≤ 680) &&
    decide (p.ℓ * 814 + 7 ≤ 2 ^ 16)

theorem ahcChk_spec {p : Params} (hc : ahcChk p = true) :
    aheadChk (sgB p) (sgW p) (136 * (schedOf p.ℓ).blocks) hMsg (r8P p) = true ∧ keepB (sgB p) (ahW p) hMsg 64 = true ∧ p.ℓ ≤ (schedOf p.ℓ).masks ∧ zLen p ≤ 680 ∧
      p.ℓ * 814 + 7 ≤ 2 ^ 16 := by
  simpa only [ahcChk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc

theorem ahKN {p : Params} (hc : ahcChk p = true) {t : Nat} (ht : t ≤ 814) {x : BitVec 64} (h : x = BitVec.ofNat 64 (p.ℓ * t)) :
    x.toNat = p.ℓ * t ∧ x.toNat + 7 ≤ 2 ^ 16 := by
  have h1 := (ahcChk_spec hc).2.2.2.2
  have h2 := Nat.mul_le_mul_left p.ℓ ht
  have : x.toNat = p.ℓ * t := by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h1, h2])]
  exact ⟨this, by omega_using [this, h1, h2]⟩

/-- The call: the output for the masks of attempt `t`, whose `κ` is at `KN`, and the hash of the padded
message if there is one, and the state that the challenge's sampler starts from, if it does. -/
theorem ahead_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {b : Beside} {p : Params} (hd : DotSl P p SL)
    (ha : (P.ahead p.ℓ).isSome = true) (hc : ahcChk p = true) {σ s : State} {t : Nat} (ht : t ≤ 814)
    (L : Lay D SL (sgR p) (sgW p) s) (hr : bytesAt s.mem (pa s (sc oMS)) 64 = rppOf p σ)
    (hm : bytesAt s.mem (pa s hMsg) 64 = muOf σ) (hk : s.mem.readW (pa s (sc oKN)) 64 = BitVec.ofNat 64 (p.ℓ * t)) :
    WP isa (aheadAt P b p.ℓ hMsg (r8P p)) s fun s' => PPostB D s s' (ahW p) ∧ AhT p σ t s' ∧
      (b = .hash → VG.Spec.Sha3.stateAt s'.mem (pa s (sc 0)) =
        VG.Spec.Sha3.absorb 136 (bytesAt s.mem (pa s hMsg) (136 * (schedOf p.ℓ).blocks))) ∧
      ((P.ballOf p.ℓ).isSome = true → b = .hash → VG.Spec.Sha3.stateAt s'.mem (pa s ((r8P p).1, (r8P p).2 + 4080)) =
        VG.Proof.MlKem.padded 136 VG.Spec.Sha3.shakeSuffix (VG.Spec.Sha3.squeeze 136
          (VG.Spec.Sha3.absorb 136 (bytesAt s.mem (pa s hMsg) (136 * (schedOf p.ℓ).blocks))) 48)) := by
  obtain ⟨c1, c2, h7, hz, _⟩ := ahcChk_spec hc
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨k1, k2⟩ := ahKN hc ht hk
  refine WP.mono (aheadCall_ok hP e (fun hv => (hd.1 hv).2.1) L c1 k2) fun s' ⟨hP1, _, ho, hS⟩ =>
    ⟨hP1, ⟨(L.keepBytes hP1 c2).trans hm, fun r hr' => ?_⟩, hS⟩
  rw [hP1.pa (show Reg.rbx ∈ bases by decide), ← pa_sc_add s (oP _) (680 * (r + 1))]
  refine bytesAt_H fun q hq => ?_
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine (ho r (by omega_using [hr', h7]) q (by omega_using [hq, hz])).trans ?_
  rw [hr, k1, Sample.Ahead.seedK, integerToBytes_two]

/-! ## `w` -/

/-- Iteration `t`, with `y` and the first `i` polynomials of `w`. -/
structure ICw (p : Params) (D : Nat) (SL : List String) (σ : State) (t i : Nat) (s : State) : Prop where
  l : IL p D SL σ t s
  y : Fam s (yBase p) p.ℓ (Yv p σ (p.ℓ * t))
  w : Fam s (wBase p) i (Wv p σ (p.ℓ * t))

/-- With `ŷ` too. -/
structure ICv (mont : Bool) (p : Params) (D : Nat) (SL : List String) (σ : State) (t i : Nat) (s : State) : Prop
    extends ICw p D SL σ t i s where
  yh : FamH mont s (yhBase p) p.ℓ (YHv p σ (p.ℓ * t))

def icwChk (p : Params) (ws : List (Ptr × Nat)) (i : Nat) : Bool :=
  icmChk p ws p.ℓ && famChk (sgB p) ws (wBase p) i

theorem ICw.step {p : Params} {D : Nat} {σ s s' : State} {t i : Nat} (h : ICw p D SL σ t i s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : icwChk p ws i = true) : ICw p D SL σ t i s' := by
  simp only [icwChk, Bool.and_eq_true] at hc
  simp only [icmChk, Bool.and_eq_true] at hc
  have L := h.l.st.lay
  exact ⟨h.l.step hP hc.1.1.1, Fam.keep L hP hc.1.1.2 h.y, Fam.keep L hP hc.2 h.w⟩

theorem ICv.step {p : Params} {D : Nat} {σ s s' : State} {t i : Nat} (h : ICv mont p D SL σ t i s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : icwChk p ws i = true) : ICv mont p D SL σ t i s' := by
  refine ⟨h.toICw.step hP hc, ?_⟩
  simp only [icwChk, icmChk, Bool.and_eq_true] at hc
  exact FamH.keep h.l.st.lay hP hc.1.2 h.yh

theorem aP_ij (p : Params) (i j : Nat) : aP p i j = pS (aBase p + (p.ℓ * i + j)) := by
  show pS (13 + 3 * p.k + 2 * p.ℓ + p.ℓ * i + j) = _
  rw [Nat.add_assoc (13 + 3 * p.k + 2 * p.ℓ)]

theorem famP_aP (p : Params) (i j : Nat) : famP (aP p i 0) j = aP p i j := by
  simp only [famP, aP, pS, sc, oP, Prod.mk.injEq, true_and]; omega_using []

theorem famP_yhP (p : Params) (j : Nat) : famP (yhP p 0) j = yhP p j := by
  simp only [famP, yhP, pS, sc, oP, Prod.mk.injEq, true_and]; omega_using []

theorem famP_rowP (p : Params) (i j : Nat) : famP (rowP p i 1) j = rowP p i (1 + j) := by
  simp only [famP, rowP, Prod.mk.injEq, true_and]; omega_using []

/-- What `w[i]` needs of the layout. -/
def wChk (p : Params) (i : Nat) : Bool :=
  let w := pS (wBase p + i)
  dotChk (sgBF p) (sgF p) w (aP p i 0) (yhP p 0) p.ℓ && dotChk (sgRP p ++ sgW p) (sgW p) w (rowP p i 1) (yhP p 0) p.ℓ &&
    icwChk p [(w, 1024)] i && ipChk (sgB p) (sgW p) w &&
    icwChk p [(w, 1024), (sc oPS, 1024)] i && decide (p.ℓ = 4 ∨ p.ℓ = 5 ∨ p.ℓ = 7) &&
    inB (sgB p) (sc oFL) 8 && icwChk p [] i

/-- `Â[i, j]`, reduced, for `j < ℓ`, without the flag. -/
theorem rowA {p : Params} {D : Nat} {σ : State} {t i : Nat} (hi : i < p.k) {s : State} (I : ICw p D SL σ t i s)
    (h9 : σ.gpr .r9 = 0) {j : Nat} (hj : j < p.ℓ) : PolyIs s.mem (pa s (aP p i j)) (Am p σ i j) := by
  have := I.l.k.d.im.A h9 (p.ℓ * i + j) (by
    have := Nat.mul_le_mul_left p.ℓ (show i + 1 ≤ p.k from hi)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p.ℓ p.k] at this; omega_using [hj, this])
  rw [aVal_ij hj] at this
  rw [aP_ij]; exact this

/-- `∑_j Â[i, j] ŷ[j]`, from the working space or from the key. -/
theorem rowDot_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) {σ : State} {t i : Nat}
    (hc : wChk p i = true) (hi : i < p.k) {s : State} (h : ICv P.montgomery p D SL σ t i s) :
    WP isa (rowDot P p i) s fun s' => ICv P.montgomery p D SL σ t i s' ∧ (∃ ws, PPostB D s s' ws) ∧
      (sum P.montgomery).Is s'.mem (pa s' (wP p i)) (encode P.montgomery
        (dotNTT (Am p σ i) (YHv p σ (p.ℓ * t)) p.ℓ)) := by
  simp only [wChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨cd, ck⟩, c1⟩, ci⟩, c2⟩, hl⟩, cF⟩, c0⟩ := hc
  unfold rowDot
  refine WP.seq (WP.mono (testFlag_ok (D := D) h.l.st.top (h.l.st.lay.iR cF)) fun s1 ⟨hP1, _, _, hz⟩ => ?_)
  have h1 := h.step hP1 c0
  have ry : ∀ j < p.ℓ, (hat P.montgomery).Is s1.mem (pa s1 (famP (yhP p 0) j)) (YHv p σ (p.ℓ * t) j) := fun j hj => by
    rw [famP_yhP]; exact h1.yh j hj
  refine WP.ite (M := isa) (σ.gpr .r9 == 0) hz (fun hb => ?_) fun hb => ?_
  · have h9 : σ.gpr .r9 = 0 := by simpa using hb
    have ra : ∀ j < p.ℓ, PolyIs s1.mem (pa s1 (famP (aP p i 0) j)) (Am p σ i j) := fun j hj => by
      rw [famP_aP]; exact rowA hi h1.toICw h9 hj
    refine WP.mono (dotAt_ok (hP.dot p.ℓ hl) (DotSl.dot hd) (h1.l.st.layF h9) cd
      (fun j hj => (row_of j (ra j hj)).1) fun j hj => (ry j hj).1) fun s2 ⟨hP2, _, hq2⟩ => ⟨h1.step hP2 c1, ⟨_, PPostB.trans hP1 hP2 (fun w hw => by rw [List.mem_singleton] at hw; subst hw; exact pS_bases _)
      (fun _ h => absurd h List.not_mem_nil) fun _ h => h⟩, ?_⟩
    rw [VG.Proof.MlDsa.Arith.dotNTT_congr (fun j hj => (row_of j (ra j hj)).2) fun j hj => (ry j hj).2] at hq2
    rw [hP2.pa (pS_bases _)]; exact hq2
  · have h9 : σ.gpr .r9 ≠ 0 := by simpa using hb
    have ra : ∀ j < p.ℓ, PolyIs s1.mem (pa s1 (famP (rowP p i 1) j)) (Am p σ i j) := fun j hj => by
      rw [famP_rowP]; exact h1.l.k.d.im.K h9 i hi j hj
    refine WP.mono (dotAt_ok (hP.dot p.ℓ hl) (DotSl.dot hd) (h1.l.st.layK h9) ck
      (fun j hj => (row_of j (ra j hj)).1) fun j hj => (ry j hj).1) fun s2 ⟨hP2, _, hq2⟩ => ⟨h1.step hP2 c1, ⟨_, PPostB.trans hP1 hP2 (fun w hw => by rw [List.mem_singleton] at hw; subst hw; exact pS_bases _)
      (fun _ h => absurd h List.not_mem_nil) fun _ h => h⟩, ?_⟩
    rw [VG.Proof.MlDsa.Arith.dotNTT_congr (fun j hj => (row_of j (ra j hj)).2) fun j hj => (ry j hj).2] at hq2
    rw [hP2.pa (pS_bases _)]; exact hq2

theorem rowW_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) {σ : State} {t i : Nat}
    (hc : wChk p i = true) (hi : i < p.k) {s : State} (h : ICv P.montgomery p D SL σ t i s) :
    WP isa (rowW P p i) s (ICv P.montgomery p D SL σ t (i + 1)) := by
  unfold rowW
  refine WP.seq (WP.mono (rowDot_ok hP hd hc hi h) fun s2 ⟨I2, _, hq2⟩ => ?_)
  simp only [wChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ci⟩, c2⟩, _⟩, _⟩, _⟩ := hc
  refine WP.mono (ipAt_ok hP.invNtt hP.sl.invNtt I2.l.st.lay ci hq2.1) fun s3 ⟨hP3, _, hq3⟩ => ?_
  have I3 := I2.step hP3 c2
  refine ⟨⟨I3.l, I3.y, Fam.snoc I3.w ?_⟩, I3.yh⟩
  show PolyIs _ _ _
  rw [hP3.pa (pS_bases _)]
  rw [hq2.2, inverse_encode] at hq3
  exact hq3

/-! ## `w₁` and `c̃` -/

/-- The encodings of the first `i` polynomials of `w₁`. -/
abbrev w1Enc (p : Params) (σ : State) (κ i : Nat) : List Byte :=
  (List.range i).flatMap fun j => simpleBitPack (w1F p (Am p σ) (rppOf p σ) κ j) (w1Max p)

/-- Iteration `t`, with `y`, `ŷ`, `w`, and the encodings of the first `i` polynomials of `w₁` at `W1`. -/
structure ICh (p : Params) (D : Nat) (SL : List String) (σ : State) (t i : Nat) (s : State) : Prop where
  c : ICw p D SL σ t p.k s
  w1 : bytesAt s.mem (pa s (sc oW1)) (w1Len p * i) = w1Enc p σ (p.ℓ * t) i

/-- What `w1Encode(w₁[i])` needs of the layout. -/
def hChk (p : Params) (i : Nat) : Bool :=
  let w := pS (wBase p + i)
  let o := sc (oW1 + w1Len p * i)
  rwChk (sgB p) (sgW p) w 1024 o (w1Len p) && icwChk p [(o, w1Len p)] p.k &&
    keepB (sgB p) [(o, w1Len p)] (sc oW1) (w1Len p * i) && decide (p.γ₂ ∈ gamma2s)

theorem w1R_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {σ : State} {t i : Nat}
    (hc : hChk p i = true) (hi : i < p.k) {s : State} (h : ICh p D SL σ t i s) :
    WP isa (w1R P p i) s (ICh p D SL σ t (i + 1)) := by
  simp only [hChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c, k⟩, e⟩, hγ⟩ := hc
  unfold w1R
  refine WP.mono (highPackAt_ok hP h.c.l.st.lay hγ rfl c (h.c.w i hi).1) fun s1 ⟨hP1, _, hq1⟩ => ?_
  refine ⟨h.c.step hP1 k, ?_⟩
  have b1 : bytesAt s1.mem (pa s1 (sc oW1)) (w1Len p * i) = w1Enc p σ (p.ℓ * t) i := by
    rw [h.c.l.st.lay.keepBytes hP1 e, h.w1]
  have b2 : bytesAt s1.mem (pa s1 (sc (oW1 + w1Len p * i))) (w1Len p) =
      simpleBitPack (w1F p (Am p σ) (rppOf p σ) (p.ℓ * t) i) (w1Max p) := by
    rw [hP1.pa (sc_bases _), hq1, (h.c.w i hi).2]
    rfl
  rw [Nat.mul_succ, VG.Proof.MlKem.bytesAt_add, pa_sc_add, b1, b2, w1Enc, w1Enc, List.range_succ,
    List.flatMap_append, List.flatMap_singleton]

/-- The commitment of iteration `t`: `y`, `ŷ`, `w`, and `c̃` at `CT`. -/
structure IC (p : Params) (D : Nat) (SL : List String) (σ : State) (t : Nat) (s : State) : Prop where
  c : ICw p D SL σ t p.k s
  ct : bytesAt s.mem (pa s (sc oCT)) (cLen p) = CTv p σ (p.ℓ * t)
  /-- The output for the masks of the next attempt. -/
  nx : aheadSL SL = true → AhT p σ (t + 1) s
  /-- The state that the challenge's sampler starts from, if it does. -/
  bs : ballSL SL = true → VG.Spec.Sha3.stateAt s.mem (pa s (ballW p)) =
    VG.Proof.MlKem.padded 136 VG.Spec.Sha3.shakeSuffix (CTv p σ (p.ℓ * t))

/-- What the last squeeze writes. -/
abbrev kSW (p : Params) : List (Ptr × Nat) := [(sc 0, 200), (sc oCT, cLen p), (sc 200, 640)]

/-! ### The padding of the message -/

/-- The bytes of `hashPad`, `n` of them. -/
abbrev padB (n j : Nat) : Byte := if j = 0 then 0x1f else if j = n - 1 then 0x80 else 0

/-- An 8-byte store at `a + 8 r`. -/
theorem store8r {m : Mem} {a : Addr} {r : Nat} (hr : r < 17) {v : BitVec 64} {f : Nat → Byte}
    (h : ∀ j < 8 * r, m (a + BitVec.ofNat 64 j) = f j) (hv : ∀ k < 8, v.extractLsb' (8 * k) 8 = f (8 * r + k)) :
    ∀ j < 8 * (r + 1), (m.writeW (a + BitVec.ofNat 64 (8 * r)) v) (a + BitVec.ofNat 64 j) = f j := fun j hj => by
  by_cases hd : j < 8 * r
  · refine (SmallBits.writeW_byte_off _ _ _ _ ?_).trans (h j hd)
    rw [VG.Offset.sub_toNat' a (by omega_using [hr]) (by omega_using [hr, hd]), ite_eq_right (by omega_using [hd])]
    omega_using [hr, hd]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 8 * r + k := ⟨j - 8 * r, by omega_using [hd]⟩
    have hk : k < 8 := by omega_using [hj]
    rw [← hv k hk, ← SmallBits.writeW_byte m (a + BitVec.ofNat 64 (8 * r)) v hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem word0 : ∀ k < 8, (BitVec.ofNat 64 0x1f).extractLsb' (8 * k) 8 = if 8 * 0 + k = 0 then (0x1f : Byte) else 0 := by
  decide

theorem storeRax_ok (p : Ptr) (s : State) (hw : InRegions s.wr (pa s p) 8) :
    WP isa (.block [.store (Impl.MlKem.X86_64.at_ p.1 p.2) .rax]) s fun s' =>
      s'.mem = s.mem.writeW (pa s p) (s.gpr .rax) ∧ Keep [] s s' :=
  WP.keep [] (by xrun [hw]) (by rfl)

theorem zeroRax_ok (s : State) :
    WP isa (.block [Impl.MlKem.X86_64.loadImm .rax 0]) s fun s' => (s'.mem = s.mem ∧ s'.gpr .rax = 0) ∧ Keep [.rax] s s' := by
  rw [show Impl.MlKem.X86_64.loadImm .rax 0 = .alu32 .xor .rax (.reg .rax) from rfl]
  exact WP.keep [.rax] (by xrun [BitVec.xor_self]) (by rfl)

/-- After the first word and `r` zero words of `hashPad`. -/
structure HP (p : Params) (n : Nat) (s : State) (r : Nat) (s' : State) : Prop where
  k : Keep [.rax] s s'
  f : Frame [⟨pa s (padP p 0), n⟩] s.mem s'.mem
  b : ∀ j < 8 * (r + 1), s'.mem (pa s (padP p 0) + BitVec.ofNat 64 j) = if j = 0 then 0x1f else 0

theorem padP_pa {p : Params} {s s' : State} (h : s'.gpr .rbx = s.gpr .rbx) (o : Nat) :
    pa s' (padP p o) = pa s (padP p 0) + BitVec.ofNat 64 o := by
  rw [pa_sc_add]; exact congrArg (· + _) h

theorem hashPad_ok {p : Params} {D : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay D SL rbs wbs s)
    (hc : inB wbs (padP p 0) (padLen p) = true) (h8 : padLen p % 8 = 0) (h16 : 16 ≤ padLen p) :
    WP isa (.block (hashPad p)) s fun s' => PPostB D s s' [(padP p 0, padLen p)] ∧
      bytesAt s'.mem (pa s (padP p 0)) (padLen p) = (List.range (padLen p)).map (padB (padLen p)) := by
  have hw := L.iW hc
  have hn : padLen p ≤ 136 := Nat.sub_le _ _
  unfold hashPad
  generalize padLen p = n at *
  have hin : ∀ {t : State} (o l : Nat), t.wr = s.wr → o + l ≤ n → InRegions t.wr (pa s (padP p 0) + BitVec.ofNat 64 o) l :=
    fun _ _ ht h => ht ▸ VG.Proof.MlDsa.X86_64.Arith.inRegions_off hw h (by omega_using [hn])
  have hct : ∀ (o l : Nat), o + l ≤ n → (⟨pa s (padP p 0), n⟩ : Region).Contains (pa s (padP p 0) + BitVec.ofNat 64 o) l :=
    fun _ _ h => contains_offset' h (by omega_using [hn])
  refine WP.mono_syms (Q := fun s' => Keep [.rax] s s' ∧ Frame [⟨pa s (padP p 0), n⟩] s.mem s'.mem ∧
    ∀ j < n, s'.mem (pa s (padP p 0) + BitVec.ofNat 64 j) = padB n j) ?_ fun s' ⟨k, hf, hb⟩ hy =>
      ⟨(postB_of_keep (D := D) k (by decide) hf hy (L.cW hc)).1, List.map_congr_left fun j hj => hb j (List.mem_range.mp hj)⟩
  rw [WP.block_append_iff, WP.block_append_iff]
  have e0 := padP_pa (p := p) (s := s) (s' := s) rfl 0
  refine WP.mono (setQ_ok (padP p 0) 0x1f (show Reg.rbx ≠ .rax by decide) (by decide) s (by rw [e0]; exact hin 0 8 rfl (by omega_using [h16])))
    fun s1 ⟨hm1, k1⟩ => ?_
  rw [e0] at hm1
  have hb1 := store8r (m := s.mem) (a := pa s (padP p 0)) (r := 0) (v := BitVec.ofNat 64 0x1f)
    (f := fun j => if j = 0 then (0x1f : Byte) else 0) (by decide) (fun _ h => absurd h (Nat.not_lt_zero _)) word0
  have H1 : HP p n s 0 s1 := ⟨k1, by rw [hm1]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hct 0 8 (by omega_using [h16])),
    by rw [hm1]; exact hb1⟩
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zeroRax_ok s1) fun s2 ⟨⟨hm2, h0⟩, k2⟩ => ?_
  have H2 : HP p n s 0 s2 := ⟨(k1.trans k2).mono (by decide), hm2 ▸ H1.f, hm2 ▸ H1.b⟩
  refine WP.mono (wp_range_flatMap (M := isa) (N := n / 8 - 1) (fun r t => HP p n s r t ∧ t.gpr .rax = 0) (fun r t hr ⟨H, hz⟩ => ?_)
    (n / 8 - 1) (Nat.le_refl _) s2 ⟨H2, h0⟩) fun s3 ⟨H3, _⟩ => ?_
  · have e := padP_pa (p := p) (H.k.gpr (show Reg.rbx ∉ _ by decide)) (8 * (r + 1))
    refine WP.mono (storeRax_ok (padP p (8 * (r + 1))) t (by rw [e]; exact hin _ 8 H.k.2.2 (by omega_using [hr, h8])))
      fun t' ⟨hm, k⟩ => ⟨⟨(H.k.trans k).mono (by decide), ?_, ?_⟩, (k.gpr (by decide)).trans hz⟩
    · rw [hm, e]; exact H.f.writeW (List.mem_singleton_self _) _ (hct _ 8 (by omega_using [hr, h8]))
    · rw [hm, e, hz]
      refine store8r (f := fun j => if j = 0 then (0x1f : Byte) else 0) (by omega_using [hr, hn]) H.b fun k hk => ?_
      rw [ite_eq_right (by omega_using [])]
      exact BitVec.extractLsb'_zero
  · have e := padP_pa (p := p) (H3.k.gpr (show Reg.rbx ∉ _ by decide)) (n - 1)
    refine WP.mono (VG.Proof.MlKem.X86_64.setB_ok (padP p (n - 1)) 0x80 (show Reg.rbx ≠ .rax by decide) (by decide) s3
      (by show InRegions s3.wr (pa s3 (padP p (n - 1))) 1; rw [e]; exact hin (n - 1) 1 H3.k.2.2 (by omega_using [h16])))
      fun s4 ⟨hm0, k⟩ => ?_
    have hm : s4.mem = s3.mem.writeW (pa s3 (padP p (n - 1))) (BitVec.ofNat 8 0x80) := hm0
    refine ⟨(H3.k.trans k).mono (by decide), ?_, fun j hj => ?_⟩
    · rw [hm, e]; exact H3.f.writeW (List.mem_singleton_self _) _ (hct _ 1 (by omega_using [h16]))
    · rw [hm, e, VG.Proof.MlKem.writeW8_apply]
      by_cases hl : j = n - 1
      · subst hl; rw [ite_eq_left rfl, padB, ite_eq_right (by omega_using [h16]), ite_eq_left rfl]; rfl
      · rw [ite_eq_right (VG.Offset.add_ofNat_ne _ (by omega_using [hj, hn]) (by omega_using [hn]) hl), H3.b j (by omega_using [hj, h8, h16])]
        simp only [padB, ite_eq_right hl]

/-- A piece that writes `ws` keeps `ICw` in a variant that samples masks ahead, which keeps no polynomials of `y` for
later iterations (`KpT`): the call writes over their place. -/
def icwaChk (p : Params) (ws : List (Ptr × Nat)) (i : Nat) : Bool :=
  il0Chk p ws && keepB (sgB p) ws hMsg 64 && famChk (sgB p) ws (yBase p) p.ℓ &&
    famChk (sgB p) ws (wBase p) i

theorem ICw.stepA {p : Params} {D : Nat} {σ s s' : State} {t i : Nat} (hy : aheadSL SL = true) (h : ICw p D SL σ t i s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : icwaChk p ws i = true) : ICw p D SL σ t i s' := by
  simp only [icwaChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c5⟩ := hc
  have L := h.l.st.lay
  exact ⟨⟨h.l.toIL0.step hP c1, fun hn => absurd (hy.symm.trans hn) (by decide), fun h' => (L.keepBytes hP c2).trans (h.l.mu h')⟩,
    Fam.keep L hP c3 h.y, Fam.keep L hP c5 h.w⟩

/-- What `aheadHash` needs of the layout. -/
def ahhChk (p : Params) : Bool :=
  ahcChk p && inB (sgB p) (sc oKAP) 8 && inB (sgW p) (sc oKN) 8 && icwChk p [(sc oKN, 8)] p.k && icwaChk p (ahW p) p.k &&
    icwChk p (kSW p) p.k && keepB (sgB p) [(sc oKN, 8)] hMsg (hLen p) && ahChk p (kSW p) && kChk (sgB p) (sgW p) &&
    ksqzChk (sgB p) (sgW p) (sc oCT) (cLen p) && decide (p.ℓ < 2 ^ 31) && inB (sgW p) (padP p 0) (padLen p) &&
    icwChk p [(padP p 0, padLen p)] p.k && keepB (sgB p) [(padP p 0, padLen p)] hMsg (hLen p) &&
    keepB (sgB p) [(padP p 0, padLen p)] (sc oKN) 8 && decide (136 * (schedOf p.ℓ).blocks = hLen p + padLen p) &&
    decide (padLen p % 8 = 0) && decide (16 ≤ padLen p) &&
    decide ((List.range (padLen p)).map (padB (padLen p)) = VG.Spec.Sha3.padding 136 (BitVec.ofNat 8 0x1f) (hLen p)) && blockOk [.rbx] (hashPad p) &&
    keepB (sgB p) (kSW p) (ballW p) 200

theorem ahhChk_spec {p : Params} (hc : ahhChk p = true) :
    ahcChk p = true ∧ inB (sgB p) (sc oKAP) 8 = true ∧ inB (sgW p) (sc oKN) 8 = true ∧
      icwChk p [(sc oKN, 8)] p.k = true ∧ icwaChk p (ahW p) p.k = true ∧ icwChk p (kSW p) p.k = true ∧
      keepB (sgB p) [(sc oKN, 8)] hMsg (hLen p) = true ∧ ahChk p (kSW p) = true ∧ kChk (sgB p) (sgW p) = true ∧
      ksqzChk (sgB p) (sgW p) (sc oCT) (cLen p) = true ∧ p.ℓ < 2 ^ 31 ∧ inB (sgW p) (padP p 0) (padLen p) = true ∧
      icwChk p [(padP p 0, padLen p)] p.k = true ∧ keepB (sgB p) [(padP p 0, padLen p)] hMsg (hLen p) = true ∧
      keepB (sgB p) [(padP p 0, padLen p)] (sc oKN) 8 = true ∧ 136 * (schedOf p.ℓ).blocks = hLen p + padLen p ∧
      padLen p % 8 = 0 ∧ 16 ≤ padLen p ∧
      (List.range (padLen p)).map (padB (padLen p)) = VG.Spec.Sha3.padding 136 (BitVec.ofNat 8 0x1f) (hLen p) ∧ blockOk [.rbx] (hashPad p) = true ∧
      keepB (sgB p) (kSW p) (ballW p) 200 = true := by
  simpa only [ahhChk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc

/-- `KN ← κ + ℓ`. -/
theorem setKN_ok {p : Params} {D : Nat} (hl : p.ℓ < 2 ^ 31) (h1 : inB (sgB p) (sc oKAP) 8 = true)
    (h2 : inB (sgW p) (sc oKN) 8 = true) {s : State} (L : Lay D SL (sgR p) (sgW p) s) :
    WP isa (.block [.mov .rax (.mem (VG.Impl.MlKem.X86_64.at_ .rbx oKAP)), .alu .add .rax (.imm (BitVec.ofNat 32 p.ℓ)),
      .store (VG.Impl.MlKem.X86_64.at_ .rbx oKN) .rax]) s fun s' => PPostB D s s' [(sc oKN, 8)] ∧
        s'.mem.readW (pa s' (sc oKN)) 64 = s.mem.readW (pa s (sc oKAP)) 64 + BitVec.ofNat 64 p.ℓ := by
  have i1 := L.iR h1
  have i2 := L.iW h2
  refine WP.mono_syms (WP.keep [.rax] (Q := fun s' => s'.mem = s.mem.writeW (pa s (sc oKN))
      (s.mem.readW (pa s (sc oKAP)) 64 + BitVec.ofNat 64 p.ℓ)) (by xrun [i1, i2, sx_ofNat hl]) (by rfl))
    fun s1 ⟨hm, k⟩ hy => ?_
  have hf : Frame [⟨pa s (sc oKN), 8⟩] s.mem s1.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hP1 : PPostB D s s1 [(sc oKN, 8)] := (postB_of_keep (D := D) k (by decide) hf hy (L.cW h2)).1
  exact ⟨hP1, by rw [hP1.pa (sc_bases _), hm]; exact Mem.readW_writeW_self64 _ _ _⟩

theorem aheadHash_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL)
    (ha : (P.ahead p.ℓ).isSome = true) (hy : aheadSL SL = true) (hc : ahhChk p = true) {σ : State} {t : Nat} {s : State}
    (h : ICh p D SL σ t p.k s) : WP isa (aheadHash P p) s (IC p D SL σ t) := by
  obtain ⟨ca, i1, i2, w1, w2, w4, k1, a4, ck, cq, hl, d1, d2, d3, d4, d5, b2, b3, b4, b5, b6⟩ := ahhChk_spec hc
  have L := h.c.l.st.lay
  have hmsg : bytesAt s.mem (pa s hMsg) (hLen p) = muOf σ ++ w1Enc p σ (p.ℓ * t) p.k := by
    rw [VG.Proof.MlKem.bytesAt_add, pa_sc_add, h.c.l.mu hy, Nat.mul_comm p.k]
    exact congrArg _ h.w1
  unfold aheadHash
  refine WP.seq (WP.mono (setKN_ok hl i1 i2 L) fun s1 ⟨hP1, hk⟩ => ?_)
  have I1 := h.c.step hP1 w1
  have L1 := I1.l.st.lay
  have m1 := (L.keepBytes hP1 k1).trans hmsg
  rw [h.c.l.kap, ofNat64_add, ← Nat.mul_succ] at hk
  have hlen : (muOf σ ++ w1Enc p σ (p.ℓ * t) p.k).length = hLen p := by
    rw [← hmsg, VG.Proof.MlKem.bytesAt_length]
  refine WP.seq (WP.mono (hashPad_ok L1 d1 b2 b3) fun s2 ⟨hP2, hpad⟩ => ?_)
  have I2 := I1.step hP2 d2
  have L2 := I2.l.st.lay
  have m2 := (L1.keepBytes hP2 d3).trans m1
  refine WP.seq (WP.mono (ahead_ok hP hd ha ca (show t + 1 ≤ 814 from h.c.l.t_lt) L2 I2.l.k.rpp (I2.l.mu hy)
    ((L1.keepW hP2 d4).trans hk)) fun s3 ⟨hP3, hA3, hS, hB⟩ => ?_)
  have hS := hS rfl
  have I3 := I2.stepA hy hP3 w2
  rw [← hP2.pa (show Reg.rbx ∈ bases by decide)] at hpad
  have e : pa s2 hMsg + BitVec.ofNat 64 (hLen p) = pa s2 (padP p 0) := by
    rw [pa_sc_add]; exact congrArg (fun n => pa s2 (sc n)) (show oW1 - 64 + (64 + p.k * w1Len p) = oW1 + p.k * w1Len p by unfold oW1; omega_arith)
  rw [d5, VG.Proof.MlKem.bytesAt_add, m2, e, hpad, b4, ← hlen] at hS hB
  have hct : VG.Spec.Sha3.squeeze 136 (VG.Spec.Sha3.absorb 136 ((muOf σ ++ w1Enc p σ (p.ℓ * t) p.k) ++
      VG.Spec.Sha3.padding 136 (BitVec.ofNat 8 0x1f) (muOf σ ++ w1Enc p σ (p.ℓ * t) p.k).length)) (cLen p) = CTv p σ (p.ℓ * t) := by
    rw [← squeezeFrom_zero]
    refine (H_eq _ _).symm.trans ?_
    simp only [CTv, ctF, w1Encode, List.flatMap_map]
  refine WP.mono (ksqz_ok hP.kok I3.l.st.lay hP.hD ck cq (by decide)) fun s5 ⟨hP5, _, hb⟩ => ⟨I3.step hP5 w4, ?_, fun _ =>
    hA3.step I3.l.st.lay hP5 a4, fun hbs => ?_⟩
  rotate_left
  · obtain ⟨hb1, _, h5, h48⟩ := hd.ofState hbs
    rw [stateAt_of_bytes (I3.l.st.lay.keepBytes hP5 b6), ← hct, h48, hP3.pa (keepB_cs b6)]
    rw [show ballW p = ((r8P p).1, (r8P p).2 + 4080) from ite_eq_left h5]
    exact hB hb1 rfl
  rw [hP5.pa (sc_bases _), hb, hP3.pa (show Reg.rbx ∈ bases by decide), hS]
  exact (squeezeFrom_zero _ _ _).trans hct

/-- What the commitment needs of the layout. -/
def cChk (p : Params) : Bool :=
  rfChk p && restChk p && (List.range p.k).all (wChk p) && (List.range p.k).all (hChk p) &&
    shakeChk (sgB p) (sgW p) [((.r12, 0), 64), (sc oW1, p.k * w1Len p)] (sc oCT) (cLen p) &&
    icwChk p [(sc 0, 200), (sc 200, 640), (sc oCT, cLen p)] p.k && ahhChk p && (List.range p.ℓ).all (aheadRChk p) &&
    inB (sgB p) (sc oAH) 8 && icwChk p [] p.k && hlChk p [] &&
    keepB (sgB p) [] (sc oW1) (w1Len p * p.k)

theorem cChk_ok {p : Params} (h : Ok3 p) : cChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- `cChk`, taken apart. -/
structure CChk (p : Params) : Prop where
  rf : rfChk p = true
  rest : restChk p = true
  w : ∀ i < p.k, wChk p i = true
  h : ∀ i < p.k, hChk p i = true
  shake : shakeChk (sgB p) (sgW p) [((.r12, 0), 64), (sc oW1, p.k * w1Len p)] (sc oCT) (cLen p) = true
  keep : icwChk p [(sc 0, 200), (sc 200, 640), (sc oCT, cLen p)] p.k = true
  ahh : ahhChk p = true
  ahr : ∀ r < p.ℓ, aheadRChk p r = true
  ah : inB (sgB p) (sc oAH) 8 = true
  nil : icwChk p [] p.k = true
  hl : hlChk p [] = true
  nil' : keepB (sgB p) [] (sc oW1) (w1Len p * p.k) = true

theorem cChk_spec {p : Params} (hc : cChk p = true) : CChk p := by
  simp only [cChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem ICh.nil {p : Params} {D : Nat} {σ s s' : State} {t : Nat} (h : ICh p D SL σ t p.k s) (hP : PPostB D s s' [])
    (cs : CChk p) : ICh p D SL σ t p.k s' :=
  ⟨h.c.step hP cs.nil, (h.c.l.st.lay.keepBytes hP cs.nil').trans h.w1⟩

theorem ctShake_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) (ho : aheadSL SL = false) (hc : cChk p = true) {σ : State} {t : Nat}
    {s : State} (h : ICh p D SL σ t p.k s) :
    WP isa (shakeAt P [((.r12, 0), 64), (sc oW1, p.k * w1Len p)] (sc oCT) (cLen p)) s (IC p D SL σ t) := by
  have cs := cChk_spec hc
  have hs := cs.shake
  refine WP.mono (shake_ok hP.kok (sgB_bases p) hP.hD hs h.c.l.st.lay) fun s4 ⟨hP4, _, hb⟩ => ⟨h.c.step hP4 cs.keep, ?_,
    fun hy => absurd (ho.symm.trans hy) (by decide), fun hb => absurd (ho.symm.trans (hd.ofState hb).2.1) (by decide)⟩
  rw [hP4.pa (by decide), hb]
  simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Nat.mul_comm p.k, h.w1, h.c.l.st.mu]
  simp only [CTv, ctF, w1Encode, List.flatMap_map]

/-- What `aheadInit` needs of the layout. -/
def ahiChk (p : Params) : Bool :=
  ahcChk p && copyChk (sgB p) (sgW p) hMsg (.r12, 0) 64 && inB (sgW p) (sc oKN) 8 && il0Chk p [(hMsg, 64)] &&
    il0Chk p [(sc oKN, 8)] && il0Chk p (ahW p) && keepB (sgB p) [(sc oKN, 8)] hMsg 64

theorem ahiChk_ok {p : Params} (h : Ok3 p) : ahiChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem ahiChk_spec {p : Params} (hc : ahiChk p = true) :
    ahcChk p = true ∧ copyChk (sgB p) (sgW p) hMsg (.r12, 0) 64 = true ∧ inB (sgW p) (sc oKN) 8 = true ∧
      il0Chk p [(hMsg, 64)] = true ∧ il0Chk p [(sc oKN, 8)] = true ∧ il0Chk p (ahW p) = true ∧
      keepB (sgB p) [(sc oKN, 8)] hMsg 64 = true := by
  simpa only [ahiChk, Bool.and_eq_true, and_assoc] using hc

theorem aheadInit_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL)
    (ha : (P.ahead p.ℓ).isSome = true) (hc : ahiChk p = true) {σ s : State} (h : IL0 p D SL σ 0 s) :
    WP isa (aheadInit P p) s fun s' => IL0 p D SL σ 0 s' ∧ AhT p σ 0 s' := by
  obtain ⟨ca, cc, i2, w1, w2, w3, k2⟩ := ahiChk_spec hc
  unfold aheadInit
  refine WP.seq (WP.mono (copy_okB h.st.lay cc) fun s1 ⟨hP1, _, hb⟩ => ?_)
  have I1 := h.step hP1 w1
  refine WP.seq (WP.mono (setQ_okB I1.st.lay (show Reg.rbx ≠ .rax by decide) (by decide) i2) fun s2 ⟨hP2, _, hm⟩ => ?_)
  have I2 := I1.step hP2 w2
  refine WP.mono (ahead_ok hP hd ha ca (Nat.zero_le _) I2.st.lay I2.k.rpp ?_ ?_) fun s3 ⟨hP3, hA, _⟩ => ⟨I2.step hP3 w3, hA⟩
  · rw [I1.st.lay.keepBytes hP2 k2, hP1.pa (sc_bases _), hb]; exact h.st.mu
  · rw [hP2.pa (sc_bases _), hm]; exact Mem.readW_writeW_self64 _ _ _

theorem commit_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) (hc : cChk p = true)
    {σ : State} (hpre : (signKS p D SL).pre σ) {t : Nat} {s : State} (h : HL p D SL σ t s) :
    WP isa (commit P p) s (IC p D SL σ t) := by
  have cs := cChk_spec hc
  unfold commit
  refine WP.seq (WP.mono (withAhead_ok (Q := ICm P.montgomery p D SL σ t p.ℓ) hd cs.ah hpre h.st
    (fun hy _ s0 hP0 => aheadY_ok hP cs.ahr ((h.step hP0 cs.hl).ar hy)) fun _ ha s0 hP0 =>
      WP.seq (WP.mono (refill_ok hP hd ha cs.rf (restChk_lt cs.rest) (h.step hP0 cs.hl)) fun s h => maskY_ok hP hd ha cs.rest
        ⟨h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩)) fun s1 hs1 => ?_)
  refine WP.seq (WP.mono (seqR_ok (I := fun i => ICv P.montgomery p D SL σ t i) p.k 0
    (fun i _ hi s hs => rowW_ok hP hd (cs.w i (by omega_using [hi])) (by omega_using [hi]) hs) s1
    ⟨⟨hs1.l, hs1.y, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hs1.yh⟩) fun s2 hs2 => ?_)
  rw [Nat.zero_add] at hs2
  refine WP.seq (WP.mono (seqR_ok (I := fun i => ICh p D SL σ t i) p.k 0
    (fun i _ hi s hs => w1R_ok hP (cs.h i (by omega_using [hi])) (by omega_using [hi]) hs) s2
    ⟨hs2.toICw, by simp [w1Enc]; rfl⟩) fun s3 hs3 => ?_)
  rw [Nat.zero_add] at hs3
  exact withAhead_ok hd cs.ah hpre hs3.c.l.st (fun hy ha _ hP0 => aheadHash_ok hP hd ha hy cs.ahh (hs3.nil hP0 cs))
    fun ho _ _ hP0 => ctShake_ok hP hd ho hc (hs3.nil hP0 cs)

end VG.Proof.MlDsa.X86_64.Sign

end

end

/-!
# ML-DSA signing on x86-64: the commitment leaks only the pointers

Each piece of the commitment leaks only its pointers, given that its inputs
are reduced (and the coefficients of `HighBits(w[i])` bounded): `yhR_trL`,
`rowW_trL`, `w1R_trL`; so two runs agree on what the commitment leaks
(`commit_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String} {mont : Bool}

open VG.Proof.MlDsa.Arith.Representation hiding row

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep Keep.gpr WP.keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.X86_64.Sample.Lanes (schedOf)

section
variable {p : Params} {D : Nat} {SL : List String}

theorem lrel_rbx {x y : State} (h : LRel D SL (sgR p) (sgW p) x y) : ∀ r ∈ [Reg.rbx], x.gpr r = y.gpr r := by
  intro r hr
  simp only [List.mem_singleton] at hr; subst hr
  exact h.regs (.rbx, wsLen p) (by simp [sgR, sgW])

end

/-! ## `y` and `ŷ`, four at a time -/

theorem ms4_trL {D : Nat} {SL : List String} {p : Params} {o g k : Nat} (hc : ms4Chk p o g k = true) :
    RelCT isa (LRel D SL (sgR p) (sgW p)) (cpM4 o g k) fun _ _ => True := by
  simp only [ms4Chk, Bool.and_eq_true] at hc
  have cc := hc.1.1.1.1.1.1.1.1
  have hcc := copyChk_spec cc
  unfold cpM4
  exact RelCT.mono (seqL (p := p) (I := fun _ => True) (J := fun _ => True)
    (RelCT.mono (copy_tr hcc.2.2.2.1 hcc.2.2.2.2.1 hcc.2.2.2.2.2.1 hcc.2.2.2.2.2.2.1 hcc.2.2.2.2.2.2.2
      fun x y h => ⟨lrel_rbx h.1 _ (List.mem_singleton_self _), lrel_rbx h.1 _ (List.mem_singleton_self _)⟩)
      (fun _ _ h => h) fun _ _ h => h)
    (fun x L _ => WP.mono (copy_okB L cc) fun _ ⟨hP', _⟩ => ⟨⟨_, hP'⟩, trivial⟩)
    (block_tr rfl fun x y h => lrel_rbx h.1))
    (fun _ _ h => ⟨h, trivial, trivial⟩) fun _ _ h => h

theorem yhR_trL {P : Prims} {D : Nat} {SL : List String} (hP : PrimsOk P D SL) {p : Params} {t ry r : Nat} (hc : yhChk p ry r = true)
    (hr : r < ry) :
    RelCT isa (fun x y => LRel D SL (sgR p) (sgW p) x y ∧ (∃ σ, ICy P.montgomery p D SL σ t ry r x) ∧ ∃ σ, ICy P.montgomery p D SL σ t ry r y)
      (yhR P p r) fun _ _ => True := by
  simp only [yhChk, Bool.and_eq_true] at hc
  exact RelCT.mono (nttAt_tr hP.nttFrom hP.sl.nttFrom hc.1) (fun _ _ ⟨L, ⟨_, I₁⟩, ⟨_, I₂⟩⟩ => ⟨L, (I₁.y r hr).1, (I₂.y r hr).1⟩) fun _ _ h => h

theorem mask4_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ha : P.ahead p.ℓ = none)
    (hsl : P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1) {g : Nat} (hc : m4Chk p g = true)
    {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t (4 * g) s) (mask4 P p g)
      (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t (4 * (g + 1)) s) := by
  obtain ⟨hcp, cm, c2, hyh, hγ⟩ := m4Chk_spec hc
  unfold mask4
  refine RelCT.seq (R := RS p D SL E fun σ s => SD P.montgomery p D SL σ t oMS4 g 4 s) ?_
    (RelCT.seq (R := RS p D SL E fun σ s => ICy P.montgomery p D SL σ t (4 * g + 4) (4 * g) s) ?_ ?_)
  · refine RelCT.mono (seqR_tr (R := fun k => RS p D SL E fun σ s => SD P.montgomery p D SL σ t oMS4 g k s) 4 0 fun k _ hk =>
      liftT (fun _ _ h => h.m.l.st) (fun _ _ _ h => ms4_ok (hcp k (by omega_using [hk])) h) (ms4_trL (hcp k (by omega_using [hk]))))
      (fun x y h => h.mono (fun _ _ h => h) fun _ _ h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      fun x y h => by rwa [Nat.zero_add] at h
  · exact liftT (fun _ _ h => h.m.l.st) (fun _ _ _ h => m4call_ok hP ha hsl hγ cm c2 h) (mask4Call_tr hP ha hsl hγ cm)
  · exact RelCT.mono (seqR_tr (R := fun r => RS p D SL E fun σ s => ICy P.montgomery p D SL σ t (4 * g + 4) r s) 4 (4 * g)
      fun r h1 hr => liftL (T := fun s => ∃ σ, ICy P.montgomery p D SL σ t (4 * g + 4) r s) (fun σ s h => ⟨h.l.st, σ, h⟩)
        (fun _ _ _ h => yhR_ok hP (hyh r h1 hr) (by omega_using [hr]) h) (yhR_trL hP (hyh r h1 hr) (by omega_using [hr])))
      (fun x y h => h) fun x y h => h.mono (fun _ _ h => h) fun _ _ h => ⟨h.l, h.y, h.yh⟩

/-! ## `y` and `ŷ`, eight at a time -/

theorem mask8_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ha : P.ahead p.ℓ = none)
    (hsl : P.viaSlots = true → SL[4]? = some (P.orAhead p.ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8).1) (hc : m8Chk p = true)
    {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t 0 s) (mask8 P p) (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t p.ℓ s) := by
  obtain ⟨hcp, cm, c2, hyh, hγ, hl⟩ := m8Chk_spec hc
  unfold mask8
  refine RelCT.seq (R := RS p D SL E fun σ s => SD P.montgomery p D SL σ t oMS8 0 8 s) ?_
    (RelCT.seq (R := RS p D SL E fun σ s => ICy P.montgomery p D SL σ t p.ℓ 0 s) ?_ ?_)
  · refine RelCT.mono (seqR_tr (R := fun k => RS p D SL E fun σ s => SD P.montgomery p D SL σ t oMS8 0 k s) 8 0 fun k _ hk =>
      liftT (fun _ _ h => h.m.l.st) (fun _ _ _ h => ms4_ok (hcp k (by omega_using [hk])) h) (ms4_trL (hcp k (by omega_using [hk]))))
      (fun x y h => h.mono (fun _ _ h => h) fun _ _ h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      fun x y h => by rwa [Nat.zero_add] at h
  · exact liftT (fun _ _ h => h.m.l.st) (fun _ _ _ h => m8call_ok hP ha hsl hγ cm c2 hl h) (mask8Call_tr hP ha hsl hγ cm)
  · exact RelCT.mono (seqR_tr (R := fun r => RS p D SL E fun σ s => ICy P.montgomery p D SL σ t p.ℓ r s) p.ℓ 0
      fun r _ hr => liftL (T := fun s => ∃ σ, ICy P.montgomery p D SL σ t p.ℓ r s) (fun σ s h => ⟨h.l.st, σ, h⟩)
        (fun _ _ _ h => yhR_ok hP (hyh r (by omega_using [hr])) (by omega_using [hr]) h)
        (yhR_trL hP (hyh r (by omega_using [hr])) (by omega_using [hr])))
      (fun x y h => h) fun x y h => h.mono (fun _ _ h => h) fun _ _ h => by
        rw [Nat.zero_add] at h; exact ⟨h.l, h.y, h.yh⟩

/-! ## The last polynomials of `y` of four iterations -/

theorem cpK_trL {D : Nat} {SL : List String} {p : Params} {k : Nat} (hc : skChk p k = true) :
    RelCT isa (LRel D SL (sgR p) (sgW p)) (cpK p k) fun _ _ => True := by
  simp only [skChk, Bool.and_eq_true] at hc
  have cc := hc.1.1.1.1.1.1.1
  have hcc := copyChk_spec cc
  unfold cpK
  exact RelCT.mono (seqL (p := p) (I := fun _ => True) (J := fun _ => True)
    (RelCT.mono (copy_tr hcc.2.2.2.1 hcc.2.2.2.2.1 hcc.2.2.2.2.2.1 hcc.2.2.2.2.2.2.1 hcc.2.2.2.2.2.2.2
      fun x y h => ⟨lrel_rbx h.1 _ (List.mem_singleton_self _), lrel_rbx h.1 _ (List.mem_singleton_self _)⟩)
      (fun _ _ h => h) fun _ _ h => h)
    (fun x L _ => WP.mono (copy_okB L cc) fun _ ⟨hP', _⟩ => ⟨⟨_, hP'⟩, trivial⟩)
    (block_tr rfl fun x y h => lrel_rbx h.1))
    (fun _ _ h => ⟨h, trivial, trivial⟩) fun _ _ h => h

/-- A fact both runs show before `c`. -/
theorem relOf {φ : Prop} {P Q : State → State → Prop} {c : Prog isa} (g : ∀ x y, P x y → φ)
    (h : φ → RelCT isa P c Q) : RelCT isa P c Q := fun _ _ _ _ _ _ hr => h (g _ _ hr) _ _ _ _ _ _ hr

theorem refill_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) (ha : P.ahead p.ℓ = none) (hc : rfChk p = true)
    (hl' : p.ℓ < 2 ^ 31)
    {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => HL p D SL σ t s) (refill P p) (RS p D SL E fun σ s => IL p D SL σ t s) := by
  have hc' := hc
  simp only [rfChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨hk, cm⟩, _⟩, c0⟩, hi⟩, hγ⟩ := hc'
  have hrf := fun {σ s} (h : HL p D SL σ t s) => refill_ok hP hd ha hc hl' h
  unfold refill at hrf ⊢
  cases e : p.ℓ % 4 == 1
  · rw [e, Bool.cond_false] at hrf
    exact liftT (fun _ _ h => h.st) (fun _ _ _ h => hrf h) (block_tr (rs := []) rfl fun _ _ _ _ h => absurd h List.not_mem_nil)
  · simp only [ilChk, Bool.and_eq_true] at c0
    have hsl := DotSl.mask4 hd (by have := beq_iff_eq.mp e; omega_using [this])
    refine RelCT.seq (R := RS p D SL E fun σ s => HL p D SL σ t s ∧ s.zf = some (t % 4 == 0))
      (liftT (fun _ _ h => h.st) (fun _ _ _ h => WP.mono (kapMod_ok (beq_iff_eq.mp e) hl' hi h.toIL0) fun s1 ⟨hP1, hz⟩ =>
        ⟨⟨h.toIL0.step hP1 c0.1.1, fun hn ht => (h.kp hn ht).step h.st.lay hP1 c0.1.2,
          fun hy => absurd ((hd.off ha).symm.trans hy) (by decide)⟩, hz⟩)
        (block_tr rfl fun x y h => lrel_rbx h)) ?_
    have hev : ∀ s : State, isa.eval .e s = s.zf := fun _ => rfl
    refine RelCT.ite ?_ ?_ ?_
    · rintro x y ⟨_, _, _, _, _, _, ⟨_, z₁⟩, ⟨_, z₂⟩⟩
      rw [hev, hev, z₁, z₂]
    · refine relOf (φ := t % 4 = 0) (fun x y ⟨⟨_, _, _, _, _, _, ⟨_, z₁⟩, _⟩, hb⟩ => ?_) fun ht => ?_
      · rw [hev, z₁] at hb
        exact beq_iff_eq.mp (Option.some.inj hb)
      · refine RelCT.seq (R := RS p D SL E fun σ s => SK p D SL σ t 4 s) ?_
          (liftT (fun _ _ h => h.l.st) (fun _ _ _ h => kpCall_ok hP ha hsl (hd.off ha) hc ht h) (mask4Call_tr hP ha hsl hγ cm))
        exact RelCT.mono (seqR_tr (R := fun k => RS p D SL E fun σ s => SK p D SL σ t k s) 4 0 fun k _ hk' =>
          liftT (fun _ _ h => h.l.st) (fun _ _ _ h => cpK_ok (hk k (by omega_using [hk'])) h)
            (cpK_trL (hk k (by omega_using [hk']))))
          (fun x y h => h.1.mono (fun _ _ h => h) fun _ _ h => ⟨h.1.toIL0, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
          fun x y h => by rwa [Nat.zero_add] at h
    · refine RelCT.mono (liftT (I := fun σ s => IL p D SL σ t s) (J := fun σ s => IL p D SL σ t s) (fun _ _ h => h.st)
        (fun _ _ _ h => WP.block_nil h) (block_tr (rs := []) rfl fun _ _ _ _ h => absurd h List.not_mem_nil))
        (fun x y ⟨h, hb⟩ => ?_) fun _ _ h => h
      have ht : t % 4 ≠ 0 := by
        obtain ⟨_, _, _, _, _, _, ⟨_, z₁⟩, _⟩ := h
        rw [hev, z₁] at hb
        exact beq_eq_false_iff_ne.mp (Option.some.inj hb)
      exact h.mono (fun _ _ h => h) fun _ _ h => ⟨h.1.toIL0, fun hn => h.1.kp hn ht,
        fun hy => absurd ((hd.off ha).symm.trans hy) (by decide)⟩

theorem kept_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (ho : aheadSL SL = false) (hl : p.ℓ % 4 = 1)
    (hl' : p.ℓ < 2 ^ 31) (hc : kpChk p = true) {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t (p.ℓ - 1) s) (kept P p) (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t p.ℓ s) := by
  have hc' := hc
  simp only [kpChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨cc, _⟩, _⟩, cy⟩, _⟩, hl0⟩ := hc'
  obtain ⟨_, _, _, h0, hn, od, os, _⟩ := copyChk_spec (cc 0 (by decide))
  unfold kept
  refine RelCT.seq (R := RS p D SL E fun σ s => IKa P.montgomery p D SL σ t s)
    (liftT (fun _ _ h => h.l.st) (fun _ _ _ h => kpAddr_ok hl hl' hc h) (block_tr rfl fun x y h => lrel_rbx h)) ?_
  refine RelCT.seq (R := RS p D SL E fun σ s => ICy P.montgomery p D SL σ t p.ℓ (p.ℓ - 1) s)
    (liftL (T := fun s => s.gpr .rax = s.gpr .rbx + BitVec.ofNat 64 (1024 * (t % 4))) (fun _ _ h => ⟨h.m.l.st, h.ax⟩)
      (fun _ _ _ h => kpCopy_ok ho hl hc h) (copy_tr (src := (.rax, (kpP p 0).2)) h0 hn od os (show Reg.rax ≠ Reg.rdi by decide) fun x y ⟨h, a₁, a₂⟩ =>
        have hb := lrel_rbx h _ (List.mem_singleton_self _)
        ⟨hb, by rw [a₁, a₂, hb]⟩)) ?_
  exact RelCT.mono (liftL (T := fun s => ∃ σ, ICy P.montgomery p D SL σ t p.ℓ (p.ℓ - 1) s) (fun σ s h => ⟨h.l.st, σ, h⟩)
      (fun _ _ _ h => yhR_ok hP cy (by omega_using [hl0]) h) (yhR_trL hP cy (by omega_using [hl0])))
      (fun x y h => h) fun x y h => h.mono (fun _ _ h => h) fun _ _ h => by
        rw [Nat.sub_add_cancel hl0] at h; exact ⟨h.l, h.y, h.yh⟩

theorem maskRest_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) (ho : aheadSL SL = false) {p : Params} (hl' : p.ℓ < 2 ^ 31)
    (hc : (bif p.ℓ % 4 == 1 then kpChk p else p.ℓ % 4 == 0) = true) {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t (4 * (p.ℓ / 4)) s) (maskRest P p)
      (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t p.ℓ s) := by
  unfold maskRest
  cases e1 : p.ℓ % 4 == 1
  · rw [e1, Bool.cond_false] at hc
    rw [Bool.cond_false, show 4 * (p.ℓ / 4) = p.ℓ by have := beq_iff_eq.mp hc; omega_using [this]]
    exact liftT (fun _ _ h => h.l.st) (fun _ _ _ h => WP.block_nil h)
      (block_tr (rs := []) rfl fun _ _ _ _ h => absurd h List.not_mem_nil)
  · rw [e1, Bool.cond_true] at hc
    have hl := beq_iff_eq.mp e1
    rw [Bool.cond_true, show 4 * (p.ℓ / 4) = p.ℓ - 1 by omega_using [hl]]
    exact kept_tr hP ho hl hl' hc

theorem maskY_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) (ha : P.ahead p.ℓ = none) (hc : restChk p = true)
    {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t 0 s) (maskY P p) (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t p.ℓ s) := by
  unfold maskY
  simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hl', hc⟩ := hc
  cases e : p.ℓ % 4 == 3
  · rw [Bool.cond_false]
    rw [e, Bool.cond_false] at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hm4, hrest⟩ := hc
    have hl3 := beq_eq_false_iff_ne.mp e
    refine RelCT.seq (R := RS p D SL E fun σ s => ICm P.montgomery p D SL σ t (4 * (p.ℓ / 4)) s) ?_ (maskRest_tr hP (hd.off ha) hl' hrest)
    exact RelCT.mono (seqR_tr (R := fun g => RS p D SL E fun σ s => ICm P.montgomery p D SL σ t (4 * g) s) (p.ℓ / 4) 0 fun g _ hg =>
      mask4_tr hP ha (DotSl.mask4 hd hl3) (hm4 g (by omega_using [hg])))
      (fun x y h => h) fun x y h => by rwa [Nat.zero_add] at h
  · rw [Bool.cond_true]
    rw [e, Bool.cond_true] at hc
    exact mask8_tr hP ha (DotSl.mask8 hd (beq_iff_eq.mp e)) hc

/-! ## `w` -/

/-- `w[i]` from runs in iteration `t` with `y`, `ŷ` and the first `i` polynomials of `w`: both read `Â` from the key,
or neither. -/
theorem rowW_trR {P : Prims} {D : Nat} {SL : List String} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) {t i : Nat} (hc : wChk p i = true)
    (hi : i < p.k) {E : State → State → Prop} :
    RelCT isa (RS p D SL E fun σ s => ICv P.montgomery p D SL σ t i s) (rowW P p i) fun _ _ => True := by
  have hc' := hc
  simp only [wChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨cd, ck⟩, _⟩, ci⟩, _⟩, hl⟩, cF⟩, c0⟩ := hc'
  unfold rowW
  refine RelCT.seq (R := RS p D SL E fun σ s => St p D SL σ s ∧ (sum P.montgomery).Ok s.mem (pa s (wP p i)))
    (liftR (fun σ s _ h => WP.mono (rowDot_ok hP hd hc hi h) fun _ h => ⟨h.1.l.st, h.2.2.1⟩) ?_)
    (RelCT.mono (ipAt_tr hP.invNtt hP.sl.invNtt ci) (fun x y ⟨_, _, _, _, hpub, _, h₁, h₂⟩ =>
      ⟨lrel_of hpub h₁.1 h₂.1, h₁.2, h₂.2⟩) fun _ _ h => h)
  unfold rowDot
  refine RelCT.seq (R := RS p D SL E fun σ s => ICv P.montgomery p D SL σ t i s ∧ s.zf = some (σ.gpr .r9 == 0))
    (liftR (fun σ s _ h => WP.mono (testFlag_ok (D := D) h.l.st.top (h.l.st.lay.iR cF))
        fun s1 ⟨hP1, _, _, hz⟩ => ⟨h.step hP1 c0, hz⟩)
      (block_tr (rs := [.rbx]) rfl fun x y h r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (h.lrel fun _ _ h => h.l.st).regs (.rbx, wsLen p) (by simp [sgR, sgW]))) ?_
  have hat : ∀ {σ s}, ICv P.montgomery p D SL σ t i s → ∀ j < p.ℓ, (hat P.montgomery).Ok s.mem (pa s (famP (yhP p 0) j)) :=
    fun I j hj => by rw [famP_yhP]; exact (I.yh j hj).1
  refine RelCT.ite (fun x y ⟨σ₁, σ₂, _, _, hpub, _, h₁, h₂⟩ => ?_) ?_ ?_
  · show x.zf = y.zf
    rw [h₁.2, h₂.2, hpub.1.2.2.2.2.2.2.2]
  · refine RelCT.mono (dotAt_tr (hP.dot p.ℓ hl) (DotSl.dot hd) cd) (fun x y ⟨⟨σ₁, σ₂, _, _, hpub, _, h₁, h₂⟩, hb⟩ => ?_) fun _ _ h => h
    have hb' : x.zf = some true := hb
    have f₁ : σ₁.gpr .r9 = 0 := by rw [h₁.2] at hb'; simpa using hb'
    have f₂ : σ₂.gpr .r9 = 0 := hpub.1.2.2.2.2.2.2.2 ▸ f₁
    exact ⟨(lrel_of hpub h₁.1.l.st h₂.1.l.st).lays (h₁.1.l.st.layF f₁) (h₂.1.l.st.layF f₂) (regsF p),
      ⟨fun j hj => by rw [famP_aP]; exact (row_of j (rowA hi h₁.1.toICw f₁ hj)).1, hat h₁.1⟩,
      ⟨fun j hj => by rw [famP_aP]; exact (row_of j (rowA hi h₂.1.toICw f₂ hj)).1, hat h₂.1⟩⟩
  · refine RelCT.mono (dotAt_tr (hP.dot p.ℓ hl) (DotSl.dot hd) ck) (fun x y ⟨⟨σ₁, σ₂, _, _, hpub, _, h₁, h₂⟩, hb⟩ => ?_) fun _ _ h => h
    have hb' : x.zf = some false := hb
    have f₁ : σ₁.gpr .r9 ≠ 0 := by rw [h₁.2] at hb'; simpa using hb'
    have f₂ : σ₂.gpr .r9 ≠ 0 := hpub.1.2.2.2.2.2.2.2 ▸ f₁
    exact ⟨(lrel_of hpub h₁.1.l.st h₂.1.l.st).lays (h₁.1.l.st.layK f₁) (h₂.1.l.st.layK f₂) (regsK p),
      ⟨fun j hj => by rw [famP_rowP]; exact (row_of j (h₁.1.l.k.d.im.K f₁ i hi j hj)).1, hat h₁.1⟩,
      ⟨fun j hj => by rw [famP_rowP]; exact (row_of j (h₂.1.l.k.d.im.K f₂ i hi j hj)).1, hat h₂.1⟩⟩

/-! ## `w₁` -/

theorem w1R_trL {P : Prims} {D : Nat} {SL : List String} (hP : PrimsOk P D SL) {p : Params} {t i : Nat} (hc : hChk p i = true)
    (hi : i < p.k) :
    RelCT isa (fun x y => LRel D SL (sgR p) (sgW p) x y ∧ (∃ σ, ICh p D SL σ t i x) ∧ ∃ σ, ICh p D SL σ t i y) (w1R P p i)
      fun _ _ => True := by
  simp only [hChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c, _⟩, _⟩, hγ⟩ := hc
  exact RelCT.mono (highPackAt_tr hP hγ rfl c) (fun x y ⟨R, ⟨_, I₁⟩, ⟨_, I₂⟩⟩ => ⟨R, (I₁.c.w i hi).1, (I₂.c.w i hi).1⟩)
    fun _ _ h => h

/-! ## The commitment -/

theorem withAhead_tr {P : Prims} {D : Nat} {p : Params} (hd : DotSl P p SL) (hin : inB (sgB p) (sc oAH) 8 = true)
    {a b : Prog isa} {E I J : State → State → Prop} (hI : ∀ σ s, I σ s → St p D SL σ s)
    (hn : ∀ σ s s', I σ s → PPostB D s s' [] → I σ s')
    (ha : aheadSL SL = true → (P.ahead p.ℓ).isSome = true → RelCT isa (RS p D SL E I) a (RS p D SL E J))
    (hb : aheadSL SL = false → P.ahead p.ℓ = none → RelCT isa (RS p D SL E I) b (RS p D SL E J)) :
    RelCT isa (RS p D SL E I) (withAhead P p.ℓ a b) (RS p D SL E J) := by
  have h2 := hd.2.1
  unfold withAhead
  cases hv : P.viaSlots
  · rw [ifn (by decide)]
    cases e : aheadSL SL
    · rw [e] at h2
      rw [ifn (by rw [h2]; decide)]
      exact hb e (by simpa using h2)
    · rw [e] at h2
      rw [ifp h2]
      exact ha e h2
  · rw [ifp rfl]
    have hne : SL ≠ [] := by
      rintro rfl
      exact absurd (hd.1 hv).2.1 (by simp)
    refine RelCT.seq (R := RS p D SL E fun σ s => I σ s ∧ s.zf = some (!aheadSL SL))
      (liftT hI (fun σ s hpre h => WP.mono (testAhead_ok (D := D) (hI _ _ h).top (hpre.2.2.2.2 hne) ((hI _ _ h).lay.iR hin))
        fun s1 ⟨hP1, hz⟩ => ⟨hn _ _ _ h hP1, hz⟩) (block_tr rfl fun x y h => lrel_rbx h)) ?_
    have hev : ∀ s : State, isa.eval .ne s = s.zf.map (!·) := fun _ => rfl
    refine RelCT.ite ?_ ?_ ?_
    · rintro x y ⟨_, _, _, _, _, _, ⟨_, z₁⟩, ⟨_, z₂⟩⟩
      rw [hev, hev, z₁, z₂]
    · refine relOf (φ := aheadSL SL = true) (fun x y ⟨⟨_, _, _, _, _, _, ⟨_, z₁⟩, _⟩, hb⟩ => ?_) fun e =>
        RelCT.mono (ha e (h2.trans e)) (fun _ _ h => h.1.mono (fun _ _ h => h) fun _ _ h => h.1) fun _ _ h => h
      rw [hev, z₁, Option.map_some, Bool.not_not] at hb
      exact Option.some.inj hb
    · refine relOf (φ := aheadSL SL = false) (fun x y ⟨⟨_, _, _, _, _, _, ⟨_, z₁⟩, _⟩, hb⟩ => ?_) fun e =>
        RelCT.mono (hb e (by rw [e] at h2; simpa using h2)) (fun _ _ h => h.1.mono (fun _ _ h => h) fun _ _ h => h.1)
          fun _ _ h => h
      rw [hev, z₁, Option.map_some, Bool.not_not] at hb
      exact Option.some.inj hb

theorem aheadY_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hc : ∀ r < p.ℓ, aheadRChk p r = true)
    {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => IAr P.montgomery p D SL σ t 0 s) (seqR (aheadR P p) 0 p.ℓ)
      (RS p D SL E fun σ s => ICm P.montgomery p D SL σ t p.ℓ s) := by
  refine RelCT.mono (seqR_tr (R := fun r => RS p D SL E fun σ s => IAr P.montgomery p D SL σ t r s) p.ℓ 0 fun r _ hr => ?_)
    (fun x y h => h) fun x y h => h.mono (fun _ _ h => h) fun _ _ h => by
      rw [Nat.zero_add] at h; exact ⟨h.1.l, h.1.y, h.1.yh⟩
  have hr' : r < p.ℓ := by omega_using [hr]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := aheadRChk_spec (hc r hr')
  refine RelCT.seq (R := RS p D SL E fun σ s => ICy P.montgomery p D SL σ t (r + 1) r s ∧ AhT p σ t s)
    (liftT (fun _ _ h => h.1.l.st) (fun _ _ _ h => aheadBup_ok hP (hc r hr') hr' h) (bupAt_tr hP c6 c7 c1)) ?_
  exact liftL (T := fun s => ∃ σ, ICy P.montgomery p D SL σ t (r + 1) r s) (fun σ s h => ⟨h.1.l.st, σ, h.1⟩)
    (fun _ _ _ h => WP.mono (yhR_okF hP c3 (Nat.lt_succ_self r) h.1) fun s2 ⟨h2, hP2⟩ =>
      ⟨h2, h.2.step h.1.l.st.lay hP2 c5⟩) (yhR_trL hP c3 (Nat.lt_succ_self r))

/-- The call leaks its pointers. -/
theorem ahead_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {b : Beside} {p : Params} (hd : DotSl P p SL)
    (ha : (P.ahead p.ℓ).isSome = true) (hc : ahcChk p = true) :
    RelCT isa (fun x y => LRel D SL (sgR p) (sgW p) x y ∧ (x.mem.readW (pa x (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16 ∧
      (y.mem.readW (pa y (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16) (aheadAt P b p.ℓ hMsg (r8P p)) fun _ _ => True := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp ha
  exact aheadCall_tr hP e (fun hv => (hd.1 hv).2.1) (ahcChk_spec hc).1

theorem ahead_okL {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {b : Beside} {p : Params} (hd : DotSl P p SL)
    (ha : (P.ahead p.ℓ).isSome = true) (hc : ahcChk p = true) {s : State} (L : Lay D SL (sgR p) (sgW p) s)
    (hk : (s.mem.readW (pa s (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16) :
    WP isa (aheadAt P b p.ℓ hMsg (r8P p)) s fun s' => (∃ W, PostB D s s' W) ∧ True := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp ha
  exact WP.mono (aheadCall_ok hP e (fun hv => (hd.1 hv).2.1) L (ahcChk_spec hc).1 hk) fun _ h => ⟨⟨_, h.1⟩, trivial⟩

theorem aheadHash_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL)
    (ha : (P.ahead p.ℓ).isSome = true) (hy : aheadSL SL = true) (hc : ahhChk p = true) {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => ICh p D SL σ t p.k s) (aheadHash P p) (RS p D SL E fun σ s => IC p D SL σ t s) := by
  obtain ⟨ca, i1, i2, w1, w2, w4, k1, a4, ck, cq, hl, d1, d2, d3, d4, d5, b2, b3, b4, b5, b6⟩ := ahhChk_spec hc
  refine liftL (T := fun s => s.mem.readW (pa s (sc oKAP)) 64 = BitVec.ofNat 64 (p.ℓ * t) ∧ t < 814)
    (fun σ s h => ⟨h.c.l.st, h.c.l.kap, h.c.l.t_lt⟩) (fun _ _ _ h => aheadHash_ok hP hd ha hy hc h) ?_
  unfold aheadHash
  refine seqL (J := fun s => (s.mem.readW (pa s (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16)
    (block_tr rfl fun x y h => lrel_rbx h.1) (fun x L ⟨h1, h2⟩ => WP.mono (setKN_ok hl i1 i2 L) fun x' ⟨hP1, hk⟩ => ?_) ?_
  · rw [h1, ofNat64_add, ← Nat.mul_succ] at hk
    exact ⟨⟨_, hP1⟩, (ahKN ca (show t + 1 ≤ 814 from h2) hk).2⟩
  refine seqL (J := fun s => (s.mem.readW (pa s (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16) (block_tr b5 fun x y h => lrel_rbx h.1)
    (fun x L h => WP.mono (hashPad_ok L d1 b2 b3) fun x' ⟨hP1, _⟩ => ⟨⟨_, hP1⟩, by rw [L.keepW hP1 d4]; exact h⟩) ?_
  refine seqL (J := fun _ => True) (ahead_tr hP hd ha ca) (fun x L h => ahead_okL hP hd ha ca L h) ?_
  exact RelCT.mono (ksqz_tr hP.kok hP.hD ck cq (by decide)) (fun _ _ h => h.1) fun _ _ h => h

theorem aheadInit_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL)
    (ha : (P.ahead p.ℓ).isSome = true) (hc : ahiChk p = true) {E : State → State → Prop} :
    RelCT isa (RS p D SL E fun σ s => IL0 p D SL σ 0 s) (aheadInit P p)
      (RS p D SL E fun σ s => IL0 p D SL σ 0 s ∧ AhT p σ 0 s) := by
  obtain ⟨ca, cc, i2, w1, w2, w3, k2⟩ := ahiChk_spec hc
  have hcc := copyChk_spec cc
  refine liftT (fun _ _ h => h.st) (fun _ _ _ h => aheadInit_ok hP hd ha hc h) ?_
  unfold aheadInit
  refine RelCT.mono (P := fun x y => LRel D SL (sgR p) (sgW p) x y ∧ True ∧ True) ?_ (fun _ _ h => ⟨h, trivial, trivial⟩)
    fun _ _ h => h
  refine seqL (I := fun _ => True) (J := fun _ => True)
    (RelCT.mono (copy_tr hcc.2.2.2.1 hcc.2.2.2.2.1 hcc.2.2.2.2.2.1 hcc.2.2.2.2.2.2.1 hcc.2.2.2.2.2.2.2
      fun x y h => ⟨lrel_rbx h.1 _ (List.mem_singleton_self _), h.1.regs (.r12, 64) (by simp [sgR, sgW])⟩)
      (fun _ _ h => h) fun _ _ h => h)
    (fun x L _ => WP.mono (copy_okB L cc) fun _ ⟨hP', _⟩ => ⟨⟨_, hP'⟩, trivial⟩) ?_
  refine seqL (I := fun _ => True) (J := fun s => (s.mem.readW (pa s (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16)
    (block_tr rfl fun x y h => lrel_rbx h.1)
    (fun x L _ => WP.mono (setQ_okB L (show Reg.rbx ≠ .rax by decide) (by decide) i2) fun _ ⟨hP', _, hm⟩ => ⟨⟨_, hP'⟩, ?_⟩)
    (ahead_tr hP hd ha ca)
  rw [hP'.pa (sc_bases _), hm, Mem.readW_writeW_self64]; decide

theorem commit_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hd : DotSl P p SL) (hc : cChk p = true)
    {E : State → State → Prop} {t : Nat} :
    RelCT isa (RS p D SL E fun σ s => HL p D SL σ t s) (commit P p) (RS p D SL E fun σ s => IC p D SL σ t s) := by
  have cs := cChk_spec hc
  unfold commit
  refine RelCT.seq (R := RS p D SL E fun σ s => ICv P.montgomery p D SL σ t 0 s) ?_ (RelCT.seq (R := RS p D SL E fun σ s => ICh p D SL σ t 0 s)
    ?_ (RelCT.seq (R := RS p D SL E fun σ s => ICh p D SL σ t p.k s) ?_ ?_))
  · refine RelCT.mono (withAhead_tr (J := fun σ s => ICm P.montgomery p D SL σ t p.ℓ s) hd cs.ah (fun _ _ h => h.st)
      (fun _ _ _ h hP0 => h.step hP0 cs.hl)
      (fun hy _ => RelCT.mono (aheadY_tr hP cs.ahr) (fun x y h => h.mono (fun _ _ h => h) fun _ _ h => h.ar hy) fun _ _ h => h)
      fun _ ha => RelCT.seq (refill_tr hP hd ha cs.rf (restChk_lt cs.rest)) (RelCT.mono (maskY_tr hP hd ha cs.rest)
        (fun x y h => h.mono (fun _ _ h => h) fun _ _ h =>
          ⟨h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun _ _ h => h))
      (fun _ _ h => h) fun x y h => h.mono (fun _ _ h => h) fun _ _ h => ⟨⟨h.l, h.y, fun _ h => absurd h (Nat.not_lt_zero _)⟩, h.yh⟩
  · refine RelCT.mono (seqR_tr (R := fun i => RS p D SL E fun σ s => ICv P.montgomery p D SL σ t i s) p.k 0 fun i _ hi =>
      liftR (fun _ _ _ h => rowW_ok hP hd (cs.w i (by omega_using [hi])) (by omega_using [hi]) h)
        (rowW_trR hP hd (cs.w i (by omega_using [hi])) (by omega_using [hi])))
      (fun x y h => h) fun x y h => by rw [Nat.zero_add] at h; exact h.mono (fun _ _ h => h) fun _ _ h =>
        ⟨h.toICw, by simp [w1Enc]; rfl⟩
  · refine RelCT.mono (seqR_tr (R := fun i => RS p D SL E fun σ s => ICh p D SL σ t i s) p.k 0 fun i _ hi =>
      liftL (T := fun s => ∃ σ, ICh p D SL σ t i s) (fun σ s h => ⟨h.c.l.st, σ, h⟩)
        (fun _ _ _ h => w1R_ok hP (cs.h i (by omega_using [hi])) (by omega_using [hi]) h) (w1R_trL hP (cs.h i (by omega_using [hi])) (by omega_using [hi])))
      (fun x y h => h) fun x y h => by rwa [Nat.zero_add] at h
  · exact withAhead_tr hd cs.ah (fun _ _ h => h.c.l.st) (fun _ _ _ h hP0 => h.nil hP0 cs)
      (fun hy ha => aheadHash_tr hP hd ha hy cs.ahh) fun ho _ =>
        liftT (fun _ _ h => h.c.l.st) (fun _ _ _ h => ctShake_ok hP hd ho hc h)
          (RelCT.mono (shake_tr hP.kok (sgB_bases p) hP.hD cs.shake) (fun _ _ h => h) fun _ _ _ => trivial)

end VG.Proof.MlDsa.X86_64.Sign
