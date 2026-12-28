module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Sem
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the words that a step of the chains computes, apart from the machine.

/-!
# SLH-DSA (SHA2) on x86-64: the vector code of a step

`step_vec`: in every lane, the vector code of a step of the chains
compresses the block of the lane's value (`msg`), and captures the value
before it if the digit is the number of steps done.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Spec.Sha256 (Word HashValue Block K W compress)
open VG.Proof.Sha256 (roundKW roundKW_0 roundKW_1 roundKW_2 roundKW_3 roundKW_4 roundKW_5 roundKW_6 roundKW_7)

/-! ## The operations of the code -/

def scheduleOps (t : Nat) : List VOp :=
  [.ssig1 .xmm9 .xmm9, .load .xmm8 ((t + 9) % 16), .add .xmm9 .xmm9 .xmm8, .load .xmm8 ((t + 1) % 16),
    .ssig0 .xmm8 .xmm8, .add .xmm9 .xmm9 .xmm8, .load .xmm8 (t % 16), .add .xmm9 .xmm9 .xmm8, .store (t % 16) .xmm9]

def wordOps (t : Nat) : List VOp :=
  if t < 16 then [.load .xmm9 t] else .load .xmm9 ((t + 14) % 16) :: scheduleOps t

def roundOps (t : Nat) : List VOp :=
  let a := var t 0; let b := var t 1; let c := var t 2; let d := var t 3
  let e := var t 4; let f := var t 5; let g := var t 6; let h := var t 7
  [.add h h .xmm9, .kw .xmm8 t, .add h h .xmm8, .bsig1 .xmm8 e, .add h h .xmm8, .ch .xmm8 e f g, .add h h .xmm8,
    .add d d h, .bsig0 .xmm8 a, .add h h .xmm8, .maj .xmm8 a b c, .add h h .xmm8]

def roundsOps : Nat → List VOp
  | 0 => []
  | n + 1 => roundsOps n ++ (wordOps n ++ roundOps n)

def midOps : List VOp := (List.range 8).map fun k => .midw (var 0 k) k

def finalOps : List VOp :=
  (List.range 4).flatMap fun k => [.midw .xmm8 k, .add (var 0 k) (var 0 k) .xmm8, .store k (var 0 k)]

def joinOps (r : Nat) (hi lo : XReg) : List VOp :=
  [.shl .xmm8 hi, .shr .xmm9 lo, .or .xmm8 .xmm8 .xmm9, .store r .xmm8]

def messageOps : List VOp :=
  (List.range 4).map (fun k => .load (var 0 k) k) ++
  [.shr .xmm8 .xmm0, .shared .xmm9 uHash, .or .xmm8 .xmm8 .xmm9, .store 5 .xmm8] ++
  joinOps 6 .xmm0 .xmm1 ++ joinOps 7 .xmm1 .xmm2 ++ joinOps 8 .xmm2 .xmm3 ++
  [.shl .xmm8 .xmm3, .shared .xmm9 uPad, .or .xmm8 .xmm8 .xmm9, .store 9 .xmm8] ++
  [.shared .xmm8 uW0, .store 0 .xmm8] ++ [.shared .xmm8 uW1, .store 1 .xmm8] ++
  [.shared .xmm8 uW2, .store 2 .xmm8, .load .xmm8 20, .store 3 .xmm8, .load .xmm8 21, .store 4 .xmm8,
    .xor .xmm8 .xmm8 .xmm8] ++
  (List.range 5).map (fun k => .store (10 + k) .xmm8) ++ [.shared .xmm8 uLen, .store 15 .xmm8]

def captureOps : List VOp :=
  [.load .xmm9 22, .shared .xmm8 uStep, .xor .xmm9 .xmm9 .xmm8, .shared .xmm8 uOnes, .add .xmm9 .xmm9 .xmm8, .sar .xmm9 .xmm9] ++
  (List.range 4).flatMap fun k =>
    [.load .xmm8 (16 + k), .xor (var 0 k) (var 0 k) .xmm8, .and (var 0 k) (var 0 k) .xmm9, .xor .xmm8 .xmm8 (var 0 k),
      .store (16 + k) .xmm8]

theorem word_code (V : Vec) (t : Nat) : V.word t = (wordOps t).flatMap (VOp.code V) := by
  unfold Vec.word wordOps Vec.schedule
  by_cases h : t < 16
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [scheduleOps, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append, List.nil_append]

theorem round_code (V : Vec) (t : Nat) : V.round t = (roundOps t).flatMap (VOp.code V) := by
  simp only [Vec.round, roundOps, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append, List.nil_append]

theorem loads_code (V : Vec) : (List.range 4).map (fun k => V.load (var 0 k) (V.row k)) =
    ((List.range 4).map fun k => VOp.load (var 0 k) k).flatMap (VOp.code V) := rfl

theorem zeros_code (V : Vec) : (List.range 5).map (fun k => V.store (V.row (10 + k)) .xmm8) =
    ((List.range 5).map fun k => VOp.store (10 + k) .xmm8).flatMap (VOp.code V) := rfl

theorem mid_code (V : Vec) : V.loadMid = midOps.flatMap (VOp.code V) := rfl

theorem join_code (V : Vec) (r : Nat) (a b : XReg) : V.join r a b = (joinOps r a b).flatMap (VOp.code V) := rfl

theorem message_code (V : Vec) : V.message ++ V.loadMid = (messageOps ++ midOps).flatMap (VOp.code V) := by
  unfold Vec.message messageOps
  simp only [List.flatMap_append, ← loads_code, ← zeros_code, ← mid_code, ← join_code]
  simp only [Vec.share, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append, List.nil_append]

theorem final_code (V : Vec) : V.final ++ V.capture = (finalOps ++ captureOps).flatMap (VOp.code V) := by
  have f : V.final = finalOps.flatMap (VOp.code V) := rfl
  have c : (List.range 4).flatMap (fun k => ([V.load .xmm8 (V.row (16 + k)), V.xor (var 0 k) (var 0 k) .xmm8,
      V.and (var 0 k) (var 0 k) .xmm9, V.xor .xmm8 .xmm8 (var 0 k), V.store (V.row (16 + k)) .xmm8] : List Instr)) =
    ((List.range 4).flatMap fun k => ([.load .xmm8 (16 + k), .xor (var 0 k) (var 0 k) .xmm8, .and (var 0 k) (var 0 k) .xmm9,
      .xor .xmm8 .xmm8 (var 0 k), .store (16 + k) .xmm8] : List VOp)).flatMap (VOp.code V) := rfl
  rw [f, Vec.capture, c, List.flatMap_append, captureOps, List.flatMap_append]
  rfl

theorem message_wf : ∀ o ∈ messageOps ++ midOps, o.Wf := by decide

theorem final_wf : ∀ o ∈ finalOps ++ captureOps, o.Wf := by decide

/-! ## The operations are well formed -/

theorem var_mod (t k : Nat) : var t k = var (t % 8) k := by
  unfold var; congr 1; omega_using []

theorem roundOps_wf {t : Nat} (ht : t < 64) : ∀ o ∈ roundOps t, o.Wf := by
  have h : ∀ c < 8, ∀ o ∈ [VOp.add (var c 7) (var c 7) .xmm9, .add (var c 7) (var c 7) .xmm8, .bsig1 .xmm8 (var c 4),
      .ch .xmm8 (var c 4) (var c 5) (var c 6), .add (var c 3) (var c 3) (var c 7), .bsig0 .xmm8 (var c 0),
      .maj .xmm8 (var c 0) (var c 1) (var c 2)], o.Wf := by decide
  have := h (t % 8) (Nat.mod_lt _ (by decide))
  simp only [← var_mod, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := this
  simp only [roundOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h1, ⟨by decide, ht⟩, h2, h3, h2, h4, h2, h5, h6, h2, h7, h2⟩

theorem wordOps_wf (t : Nat) : ∀ o ∈ wordOps t, o.Wf := by
  unfold wordOps
  by_cases h : t < 16
  · rw [ite_eq_left h]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by decide, by omega_using [h]⟩
  · rw [ite_eq_right h]
    have m : ∀ n, n % 16 < 23 := fun n => Nat.lt_of_lt_of_le (Nat.mod_lt n (by decide)) (by decide)
    simp only [scheduleOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by decide, m _⟩, by decide, ⟨by decide, m _⟩, by decide, ⟨by decide, m _⟩, by decide, by decide, ⟨by decide, m _⟩,
      by decide, by decide, m _⟩

theorem roundsOps_wf : ∀ n ≤ 64, ∀ o ∈ roundsOps n, o.Wf
  | 0, _, _, h => absurd h List.not_mem_nil
  | n + 1, hn, o, h => by
    rcases List.mem_append.mp h with h | h
    · exact roundsOps_wf n (Nat.le_of_succ_le hn) o h
    · rcases List.mem_append.mp h with h | h
      · exact wordOps_wf n o h
      · exact roundOps_wf hn o h

/-! ## The rounds -/

/-- The working variables `v` are in the registers of round `t`. -/
def Vars (L : Lane) (t : Nat) (v : HashValue) : Prop :=
  (L.x (var t 0) = v[0] ∧ L.x (var t 1) = v[1] ∧ L.x (var t 2) = v[2] ∧ L.x (var t 3) = v[3]) ∧
  (L.x (var t 4) = v[4] ∧ L.x (var t 5) = v[5] ∧ L.x (var t 6) = v[6] ∧ L.x (var t 7) = v[7])

theorem var_succ (t k : Nat) (hk : k < 7) : var (t + 1) (k + 1) = var t k := by
  unfold var; congr 1; omega_using [hk]

theorem var_succ_zero (t : Nat) : var (t + 1) 0 = var t 7 := by
  unfold var; congr 1; omega_using []

/-- The registers of the working variables are neither 8 nor 9, and `d` and
`h` are different from the others. -/
theorem round_ne (t : Nat) :
    (∀ k < 8, var t k ≠ .xmm8 ∧ var t k ≠ .xmm9) ∧ (∀ k < 7, var t k ≠ var t 7) ∧ ∀ k < 8, k ≠ 3 → var t k ≠ var t 3 := by
  rw [var_mod t 7, var_mod t 3]
  simp only [var_mod t]
  have := Nat.mod_lt t (show 8 > 0 by decide)
  generalize t % 8 = c at *
  revert c; decide

theorem upd_self {α : Type} [DecidableEq α] (f : α → Word) (a : α) (v : Word) : upd f a v a = v := ite_eq_left rfl
theorem upd_ne {α : Type} [DecidableEq α] (f : α → Word) {a b : α} (v : Word) (h : b ≠ a) : upd f a v b = f b := ite_eq_right h

/-- A term `T` to register 8, and added to `h`. -/
theorem acc (E : Env) (L : Lane) (o : VOp) {T : Word} {h : XReg} (n : h ≠ .xmm8) (e : o.sem E L = ⟨upd L.x .xmm8 T, L.m⟩)
    (os : List VOp) : ∃ L', sem E (o :: .add h h .xmm8 :: os) L = sem E os L' ∧ L'.x h = L.x h + T ∧
      (∀ r, r ≠ .xmm8 → r ≠ h → L'.x r = L.x r) ∧ L'.m = L.m := by
  refine ⟨_, show sem E os ((VOp.add h h .xmm8).sem E (o.sem E L)) = _ from rfl, ?_, fun r h₈ hh => ?_, ?_⟩ <;> rw [e]
  · show upd _ h (upd L.x .xmm8 T h + upd L.x .xmm8 T .xmm8) h = _
    rw [upd_self, upd_self, upd_ne _ _ n]
  · show upd (upd L.x .xmm8 T) h _ r = _
    rw [upd_ne _ _ hh, upd_ne _ _ h₈]
  · rfl

theorem round_sem (E : Env) (L : Lane) (t : Nat) {v : HashValue} (h : Vars L t v) :
    Vars (sem E (roundOps t) L) (t + 1) (roundKW v (K t) (L.x .xmm9)) ∧ (sem E (roundOps t) L).m = L.m := by
  obtain ⟨n, m7, m3⟩ := round_ne t
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have i3 := m3 7 (by decide) (by decide)
  -- `h += Wₜ`
  obtain ⟨L₁, e₁, x₁, o₁, r₁⟩ : ∃ L₁, L₁ = (VOp.add (var t 7) (var t 7) .xmm9).sem E L ∧ L₁.x (var t 7) = v[7] + L.x .xmm9 ∧
      (∀ r, r ≠ var t 7 → L₁.x r = L.x r) ∧ L₁.m = L.m :=
    ⟨_, rfl, (upd_self ..).trans (by rw [h7]), fun r hr => upd_ne _ _ hr, rfl⟩
  have i8 := (n 7 (by decide)).1
  obtain ⟨L₂, e₂, x₂, o₂, r₂⟩ := acc E L₁ (.kw .xmm8 t) i8 rfl
    [.bsig1 .xmm8 (var t 4), .add (var t 7) (var t 7) .xmm8, .ch .xmm8 (var t 4) (var t 5) (var t 6), .add (var t 7) (var t 7) .xmm8,
    .add (var t 3) (var t 3) (var t 7), .bsig0 .xmm8 (var t 0), .add (var t 7) (var t 7) .xmm8,
    .maj .xmm8 (var t 0) (var t 1) (var t 2), .add (var t 7) (var t 7) .xmm8]
  obtain ⟨L₃, e₃, x₃, o₃, r₃⟩ := acc E L₂ (.bsig1 .xmm8 (var t 4)) i8 rfl
    [.ch .xmm8 (var t 4) (var t 5) (var t 6), .add (var t 7) (var t 7) .xmm8,
    .add (var t 3) (var t 3) (var t 7), .bsig0 .xmm8 (var t 0), .add (var t 7) (var t 7) .xmm8,
    .maj .xmm8 (var t 0) (var t 1) (var t 2), .add (var t 7) (var t 7) .xmm8]
  obtain ⟨L₄, e₄, x₄, o₄, r₄⟩ := acc E L₃ (.ch .xmm8 (var t 4) (var t 5) (var t 6)) i8 rfl
    [.add (var t 3) (var t 3) (var t 7), .bsig0 .xmm8 (var t 0), .add (var t 7) (var t 7) .xmm8,
    .maj .xmm8 (var t 0) (var t 1) (var t 2), .add (var t 7) (var t 7) .xmm8]
  -- `d += h`
  obtain ⟨L₅, e₅, x₅, o₅, r₅⟩ : ∃ L₅, L₅ = (VOp.add (var t 3) (var t 3) (var t 7)).sem E L₄ ∧
      L₅.x (var t 3) = L₄.x (var t 3) + L₄.x (var t 7) ∧ (∀ r, r ≠ var t 3 → L₅.x r = L₄.x r) ∧ L₅.m = L₄.m :=
    ⟨_, rfl, upd_self .., fun r hr => upd_ne _ _ hr, rfl⟩
  obtain ⟨L₆, e₆, x₆, o₆, r₆⟩ := acc E L₅ (.bsig0 .xmm8 (var t 0)) i8 rfl
    [.maj .xmm8 (var t 0) (var t 1) (var t 2), .add (var t 7) (var t 7) .xmm8]
  obtain ⟨L₇, e₇, x₇, o₇, r₇⟩ := acc E L₆ (.maj .xmm8 (var t 0) (var t 1) (var t 2)) i8 rfl []
  have e : sem E (roundOps t) L = L₇ := by
    refine Eq.trans ?_ e₇
    refine Eq.trans ?_ (show sem E _ L₅ = _ from e₆)
    rw [e₅]
    refine Eq.trans ?_ (show sem E _ L₃ = _ from e₄)
    refine Eq.trans ?_ (show sem E _ L₂ = _ from e₃)
    refine Eq.trans ?_ (show sem E _ L₁ = _ from e₂)
    rw [e₁]; rfl
  -- a register that the round keeps
  have k4 : ∀ k < 7, L₄.x (var t k) = L.x (var t k) := fun k hk => by
    have a := (n k (by omega_using [hk])).1; have b := m7 k hk
    rw [o₄ _ a b, o₃ _ a b, o₂ _ a b, o₁ _ b]
  have k3 : ∀ k < 7, L₃.x (var t k) = L.x (var t k) := fun k hk => by
    have a := (n k (by omega_using [hk])).1; have b := m7 k hk
    rw [o₃ _ a b, o₂ _ a b, o₁ _ b]
  have k2 : ∀ k < 7, L₂.x (var t k) = L.x (var t k) := fun k hk => by
    have a := (n k (by omega_using [hk])).1; have b := m7 k hk
    rw [o₂ _ a b, o₁ _ b]
  have k6 : ∀ k < 7, k ≠ 3 → L₆.x (var t k) = L.x (var t k) := fun k hk h3 => by
    rw [o₆ _ (n k (by omega_using [hk])).1 (m7 k hk), o₅ _ (m3 k (by omega_using [hk]) h3), k4 k hk]
  have k5 : ∀ k < 7, k ≠ 3 → L₅.x (var t k) = L.x (var t k) := fun k hk h3 => by
    rw [o₅ _ (m3 k (by omega_using [hk]) h3), k4 k hk]
  have k7 : ∀ k < 7, k ≠ 3 → L₇.x (var t k) = L.x (var t k) := fun k hk h3 => by
    rw [o₇ _ (n k (by omega_using [hk])).1 (m7 k hk), k6 k hk h3]
  have t4 : L₄.x (var t 7) = v[7] + Spec.Sha256.bsig1 v[4] + Spec.Sha256.ch v[4] v[5] v[6] + K t + L.x .xmm9 := by
    rw [x₄, x₃, x₂, x₁, k3 4 (by decide), k3 5 (by decide), k3 6 (by decide), k2 4 (by decide), h4, h5, h6]
    ac_rfl
  refine ⟨?_, by rw [e, r₇, r₆, r₅, r₄, r₃, r₂, r₁]⟩
  rw [e]
  unfold Vars
  rw [var_succ_zero, var_succ t 0 (by decide), var_succ t 1 (by decide), var_succ t 2 (by decide), var_succ t 3 (by decide),
    var_succ t 4 (by decide), var_succ t 5 (by decide), var_succ t 6 (by decide),
    k7 0 (by decide) (by decide), k7 1 (by decide) (by decide), k7 2 (by decide) (by decide), k7 4 (by decide) (by decide),
    k7 5 (by decide) (by decide), k7 6 (by decide) (by decide), x₇, k6 0 (by decide) (by decide), k6 1 (by decide) (by decide),
    k6 2 (by decide) (by decide), x₆, k5 0 (by decide) (by decide), o₅ _ i3, o₇ _ (n 3 (by decide)).1 (m7 3 (by decide)),
    o₆ _ (n 3 (by decide)).1 (m7 3 (by decide)), x₅, k4 3 (by decide), t4, h0, h1, h2, h3, h4, h5, h6,
    roundKW_0, roundKW_1, roundKW_2, roundKW_3, roundKW_4, roundKW_5, roundKW_6, roundKW_7]
  exact ⟨⟨by ac_rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The rows hold the last 16 words of the schedule, or the block. -/
def Win (M : Block) (t : Nat) (m : Nat → Word) : Prop := ∀ i, t ≤ i + 16 → (i < t ∨ i < 16) → m (i % 16) = W M i

theorem word_sem (E : Env) (L : Lane) (M : Block) {t : Nat} (h : Win M t L.m) :
    let L' := sem E (wordOps t) L
    L'.x .xmm9 = W M t ∧ Win M (t + 1) L'.m ∧ (∀ r, r ≠ .xmm8 → r ≠ .xmm9 → L'.x r = L.x r) ∧ ∀ r, 16 ≤ r → L'.m r = L.m r := by
  intro L'
  by_cases ht : t < 16
  · have e : L' = ⟨upd L.x .xmm9 (L.m t), L.m⟩ := by
      show sem E (wordOps t) L = _
      rw [wordOps, ite_eq_left ht]; rfl
    rw [e]
    refine ⟨(show upd L.x .xmm9 (L.m t) .xmm9 = _ from upd_self ..).trans ?_, fun i h₁ h₂ => h i (by omega_using [h₁]) (Or.inr (by omega_using [h₂, ht])),
      fun r _ h₉ => upd_ne _ _ h₉, fun _ _ => rfl⟩
    have := h t (by omega_using []) (Or.inr ht)
    rwa [Nat.mod_eq_of_lt ht] at this
  · have e2 := h (t - 2) (by omega_using []) (Or.inl (by omega_using [ht]))
    have e7 := h (t - 7) (by omega_using []) (Or.inl (by omega_using [ht]))
    have e15 := h (t - 15) (by omega_using []) (Or.inl (by omega_using [ht]))
    have e16 := h (t - 16) (by omega_using []) (Or.inl (by omega_using [ht]))
    rw [show (t - 2) % 16 = (t + 14) % 16 by omega_using [ht]] at e2
    rw [show (t - 7) % 16 = (t + 9) % 16 by omega_using [ht]] at e7
    rw [show (t - 15) % 16 = (t + 1) % 16 by omega_using [ht]] at e15
    rw [show (t - 16) % 16 = t % 16 by omega_using [ht]] at e16
    have e : L'.m = upd L.m (t % 16) (W M t) ∧ L'.x .xmm9 = W M t ∧ ∀ r, r ≠ .xmm8 → r ≠ .xmm9 → L'.x r = L.x r := by
      show (sem E (wordOps t) L).m = _ ∧ (sem E (wordOps t) L).x .xmm9 = _ ∧ ∀ r, _ → _ → (sem E (wordOps t) L).x r = _
      have n89 : XReg.xmm9 ≠ .xmm8 := by decide
      rw [wordOps, ite_eq_right ht, Proof.Sha256.W_ge M (Nat.le_of_not_lt ht)]
      simp only [scheduleOps, sem, List.foldl, VOp.sem, upd_self, upd_ne, ne_eq, n89, not_false_eq_true, e2, e7, e15, e16,
        true_and]
      intro r h₈ h₉
      simp only [upd_ne, ne_eq, h₈, h₉, not_false_eq_true]
    obtain ⟨hm, hx, hr⟩ := e
    refine ⟨hx, fun i h₁ h₂ => ?_, hr, fun r h => ?_⟩
    · rw [hm]
      by_cases c : i = t
      · subst c; exact upd_self ..
      · rw [upd_ne _ _ (by omega_using [h₁, h₂, c, ht])]; exact h i (by omega_using [h₁]) (Or.inl (by omega_using [h₂, c, ht]))
    · rw [hm, upd_ne _ _ (by omega_using [h])]

theorem rounds_sem (E : Env) (L : Lane) (M : Block) (H : HashValue) (h : Win M 0 L.m) (hv : Vars L 0 H) :
    ∀ n, let L' := sem E (roundsOps n) L
      Vars L' n (Spec.Sha256.rounds H M n) ∧ Win M n L'.m ∧ ∀ r, 16 ≤ r → L'.m r = L.m r
  | 0 => ⟨hv, h, fun _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨h₁, h₂, h₃⟩ := rounds_sem E L M H h hv n
    intro L'
    have e : L' = sem E (roundOps n) (sem E (wordOps n) (sem E (roundsOps n) L)) := by
      show sem E (roundsOps (n + 1)) L = _
      rw [roundsOps, sem_append, sem_append]
    obtain ⟨w₁, w₂, w₃, w₄⟩ := word_sem E (sem E (roundsOps n) L) M h₂
    have hv' : Vars (sem E (wordOps n) (sem E (roundsOps n) L)) n (Spec.Sha256.rounds H M n) := by
      have ne := (round_ne n).1
      have k : ∀ k < 8, (sem E (wordOps n) (sem E (roundsOps n) L)).x (var n k) = (sem E (roundsOps n) L).x (var n k) :=
        fun k hk => w₃ _ (ne k hk).1 (ne k hk).2
      unfold Vars
      rw [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide),
        k 7 (by decide)]
      exact h₁
    obtain ⟨r₁, r₂⟩ := round_sem E _ n hv'
    rw [e]
    refine ⟨?_, by rw [r₂]; exact w₂, fun r hr => by rw [r₂, w₄ r hr, h₃ r hr]⟩
    rw [Proof.Sha256.rounds_succ, Proof.Sha256.round_eq, ← w₁]; exact r₁

/-! ## The message, and the values after it -/

/-- The block that a lane compresses: `ADRSᶜ ‖ value`, and the padding. -/
def msg (E : Env) (m : Nat → Word) : Block := fun i =>
  [E.sh uW0, E.sh uW1, E.sh uW2, m 20, m 21, m 0 >>> 16 ||| E.sh uHash, m 0 <<< 16 ||| m 1 >>> 16, m 1 <<< 16 ||| m 2 >>> 16,
    m 2 <<< 16 ||| m 3 >>> 16, m 3 <<< 16 ||| E.sh uPad, 0, 0, 0, 0, 0, E.sh uLen].getD i 0

/-- An operation that stores only to rows below `n`. -/
def VOp.Below (n : Nat) : VOp → Prop
  | .store q _ => q < n
  | _ => True

instance (n : Nat) (o : VOp) : Decidable (o.Below n) := by cases o <;> (simp only [VOp.Below]; infer_instance)

theorem sem_keep (E : Env) {n : Nat} : ∀ (os : List VOp), (∀ o ∈ os, o.Below n) → ∀ (L : Lane) {r : Nat}, n ≤ r → (sem E os L).m r = L.m r
  | [], _, _, _, _ => rfl
  | o :: os, h, L, r, hr => by
    refine (sem_keep E os (fun o ho => h o (List.mem_cons_of_mem _ ho)) (o.sem E L) hr).trans ?_
    have ho := h o (List.mem_cons_self ..)
    cases o with
    | store q x => exact upd_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le ho hr))
    | _ => rfl

theorem message_sem (E : Env) (L : Lane) (H : HashValue) (hm : ∀ k, (h : k < 8) → E.mid k = H[k]) :
    let L' := sem E (messageOps ++ midOps) L
    Win (msg E L.m) 0 L'.m ∧ Vars L' 0 H ∧ ∀ r, 16 ≤ r → L'.m r = L.m r := by
  intro L'
  refine ⟨fun i _ h => ?_, ?_, fun r hr => ?_⟩
  · have hi : i < 16 := h.elim (fun h => absurd h (Nat.not_lt_zero _)) id
    rw [Proof.Sha256.W_lt _ hi, Nat.mod_eq_of_lt hi]
    clear h
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl
    | 10, _ => exact BitVec.xor_self (x := L.m 21)
    | 11, _ => exact BitVec.xor_self (x := L.m 21)
    | 12, _ => exact BitVec.xor_self (x := L.m 21)
    | 13, _ => exact BitVec.xor_self (x := L.m 21)
    | 14, _ => exact BitVec.xor_self (x := L.m 21)
    | 15, _ => rfl
    | n + 16, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left ..))
  · exact ⟨⟨hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide)⟩, hm 4 (by decide), hm 5 (by decide),
      hm 6 (by decide), hm 7 (by decide)⟩
  · exact sem_keep E _ (by decide) L hr

/-- The mask of the lanes whose digit `d` is the number `t` of steps done. -/
def mask (E : Env) (m : Nat → Word) : Word := ((m 22 ^^^ E.sh uStep) + E.sh uOnes).sshiftRight 31

theorem final_sem (E : Env) (L : Lane) (H v : HashValue) (hm : ∀ k, (h : k < 8) → E.mid k = H[k]) (hv : Vars L 64 v) :
    let L' := sem E (finalOps ++ captureOps) L
    (∀ k, (h : k < 4) → L'.m k = (Vector.zipWith (· + ·) v H)[k]) ∧
    (∀ k, (h : k < 4) → L'.m (16 + k) = L.m (16 + k) ^^^ (((Vector.zipWith (· + ·) v H)[k] ^^^ L.m (16 + k)) &&& mask E L.m)) ∧
    ∀ r, 20 ≤ r → L'.m r = L.m r := by
  intro L'
  obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := hv
  have v0 : L.x .xmm0 = v[0] := h0
  have v1 : L.x .xmm1 = v[1] := h1
  have v2 : L.x .xmm2 = v[2] := h2
  have v3 : L.x .xmm3 = v[3] := h3
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun r hr => sem_keep E _ (by decide) L hr⟩
  all_goals rw [Vector.getElem_zipWith, ← hm k (by omega_using [hk])]
  · match k, hk with
    | 0, _ => rw [← v0]; rfl
    | 1, _ => rw [← v1]; rfl
    | 2, _ => rw [← v2]; rfl
    | 3, _ => rw [← v3]; rfl
  · match k, hk with
    | 0, _ => rw [← v0]; rfl
    | 1, _ => rw [← v1]; rfl
    | 2, _ => rw [← v2]; rfl
    | 3, _ => rw [← v3]; rfl

/-- The operations of a step. -/
def stepOps : List VOp := (messageOps ++ midOps) ++ roundsOps 64 ++ (finalOps ++ captureOps)

/-- In every lane, a step compresses the block of the value, and captures the
result under the mask. -/
theorem step_sem (E : Env) (L : Lane) (H : HashValue) (hm : ∀ k, (h : k < 8) → E.mid k = H[k]) :
    let L' := sem E stepOps L
    (∀ k, (h : k < 4) → L'.m k = (compress H (msg E L.m))[k]) ∧
    (∀ k, (h : k < 4) → L'.m (16 + k) = L.m (16 + k) ^^^ (((compress H (msg E L.m))[k] ^^^ L.m (16 + k)) &&& mask E L.m)) ∧
    ∀ r, 20 ≤ r → L'.m r = L.m r := by
  intro L'
  have e : L' = sem E (finalOps ++ captureOps) (sem E (roundsOps 64) (sem E (messageOps ++ midOps) L)) := by
    show sem E stepOps L = _
    simp only [stepOps, sem_append]
  obtain ⟨m₁, m₂, m₃⟩ := message_sem E L H hm
  obtain ⟨r₁, -, r₃⟩ := rounds_sem E _ _ H m₁ m₂ 64
  obtain ⟨f₁, f₂, f₃⟩ := final_sem E _ H _ hm r₁
  have k : ∀ r, 16 ≤ r → (sem E (roundsOps 64) (sem E (messageOps ++ midOps) L)).m r = L.m r := fun r hr => by rw [r₃ r hr, m₃ r hr]
  have km : mask E (sem E (roundsOps 64) (sem E (messageOps ++ midOps) L)).m = mask E L.m := by
    unfold mask; rw [k 22 (by decide)]
  rw [e]
  exact ⟨f₁, fun j hj => by rw [f₂ j hj, k _ (Nat.le_add_right ..), km]; rfl, fun r hr => by rw [f₃ r hr, k r (by omega_using [hr])]⟩

theorem rounds_ok {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane} (h : St V E δ s L) :
    ∀ n ≤ 64, WP isa (V.rounds n) s fun s' => Same V s s' ∧ St V E δ s' fun j => sem E (roundsOps n) (L j)
  | 0, _ => WP.block_nil ⟨Same.refl _ _, h⟩
  | n + 1, hn => by
    refine WP.seq (WP.mono (rounds_ok H h n (Nat.le_of_succ_le hn)) fun s₁ ⟨e₁, h₁⟩ => ?_)
    rw [word_code, round_code, ← List.flatMap_append]
    refine WP.mono (run_ok H _ h₁ fun o ho => ?_) fun s₂ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, ?_⟩
    · exact roundsOps_wf (n + 1) hn o (List.mem_append_right _ ho)
    · have e : (fun j => sem E (roundsOps (n + 1)) (L j)) = fun j => sem E (wordOps n ++ roundOps n) (sem E (roundsOps n) (L j)) :=
        funext fun j => by rw [roundsOps, sem_append]
      rw [e]; exact h₂

/-- The vector code of a step, up to the instructions `is` that end its last block. -/
theorem step_vec {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane} (h : St V E δ s L) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ s', Same V s s' → St V E δ s' (fun j => sem E stepOps (L j)) → WP isa (.block is) s' Q) :
    WP isa (.seq (.block (V.message ++ V.loadMid)) (.seq (V.rounds 64) (.block (V.final ++ V.capture ++ is)))) s Q := by
  rw [message_code, final_code]
  refine WP.seq (WP.mono (run_ok H _ h message_wf) fun s₁ ⟨e₁, h₁⟩ => ?_)
  refine WP.seq (WP.mono (rounds_ok H h₁ 64 (Nat.le_refl _)) fun s₂ ⟨e₂, h₂⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (run_ok H _ h₂ final_wf) fun s₃ ⟨e₃, h₃⟩ => k s₃ ((e₁.trans e₂).trans e₃) ?_
  have e : (fun j => sem E stepOps (L j)) =
      fun j => sem E (finalOps ++ captureOps) (sem E (roundsOps 64) (sem E (messageOps ++ midOps) (L j))) :=
    funext fun j => by simp only [stepOps, sem_append]
  rw [e]; exact h₃

end VG.Proof.SlhDsa.X86_64.WotsSha2
