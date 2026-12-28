module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Sem
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsMain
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

open VG VG.X86_64 VG.X86_64.Steps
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

/-- Rounds `a` to `a + 15`. -/
def segOps (a : Nat) : List VOp := (List.range 16).flatMap fun t => wordOps (a + t) ++ roundOps (a + t)

theorem roundsOps_add (a : Nat) : ∀ n, roundsOps (a + n) = roundsOps a ++ (List.range n).flatMap fun t => wordOps (a + t) ++ roundOps (a + t)
  | 0 => (List.append_nil _).symm
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← roundsOps_add a n]; rfl

theorem var_mod (t k : Nat) : var t k = var (t % 8) k := by
  unfold var; congr 1; omega_using []

/-- The code of round `t` computes round `t + 16 j` after `rax` has stepped `j` times. -/
theorem word_code (V : Vec) {j t : Nat} (h : t < 16 → j = 0) : V.word t = (wordOps (16 * j + t)).flatMap (VOp.code V j) := by
  unfold Vec.word wordOps Vec.schedule
  by_cases h' : t < 16
  · rw [h h', Nat.mul_zero, Nat.zero_add, ite_eq_left h', ite_eq_left h']; rfl
  · rw [ite_eq_right h', ite_eq_right (by omega_using [h'])]
    simp only [scheduleOps, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append, List.nil_append,
      Nat.add_assoc, Nat.mul_add_mod]

theorem round_code (V : Vec) (j t : Nat) : V.round t = (roundOps (16 * j + t)).flatMap (VOp.code V j) := by
  have e : ∀ k, var (16 * j + t) k = var t k := fun k => by
    rw [var_mod, var_mod t, show (16 * j + t) % 8 = t % 8 by omega_using []]
  simp only [Vec.round, roundOps, e, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_sub_cancel_left]

theorem seg_code (V : Vec) {j a : Nat} (h : a < 16 → j = 0) : V.rounds16 a = (segOps (16 * j + a)).flatMap (VOp.code V j) := by
  unfold Vec.rounds16 segOps
  rw [List.flatMap_assoc]
  refine congrArg (fun f => (List.range 16).flatMap f) (funext fun t => ?_)
  rw [List.flatMap_append, Nat.add_assoc, ← word_code V fun c => h (Nat.lt_of_le_of_lt (Nat.le_add_right a t) c), ← round_code]

theorem loads_code (V : Vec) : (List.range 4).map (fun k => V.load (var 0 k) (V.row k)) =
    ((List.range 4).map fun k => VOp.load (var 0 k) k).flatMap (VOp.code V 0) := rfl

theorem zeros_code (V : Vec) : (List.range 5).map (fun k => V.store (V.row (10 + k)) .xmm8) =
    ((List.range 5).map fun k => VOp.store (10 + k) .xmm8).flatMap (VOp.code V 0) := rfl

theorem mid_code (V : Vec) : V.loadMid = midOps.flatMap (VOp.code V 0) := rfl

theorem join_code (V : Vec) (r : Nat) (a b : XReg) : V.join r a b = (joinOps r a b).flatMap (VOp.code V 0) := rfl

theorem message_code (V : Vec) : V.message ++ V.loadMid = (messageOps ++ midOps).flatMap (VOp.code V 0) := by
  unfold Vec.message messageOps
  simp only [List.flatMap_append, ← loads_code, ← zeros_code, ← mid_code, ← join_code]
  simp only [Vec.share, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append, List.nil_append]

theorem final_code (V : Vec) : V.final ++ V.capture = (finalOps ++ captureOps).flatMap (VOp.code V 0) := by
  have f : V.final = finalOps.flatMap (VOp.code V 0) := rfl
  have c : (List.range 4).flatMap (fun k => ([V.load .xmm8 (V.row (16 + k)), V.xor (var 0 k) (var 0 k) .xmm8,
      V.and (var 0 k) (var 0 k) .xmm9, V.xor .xmm8 .xmm8 (var 0 k), V.store (V.row (16 + k)) .xmm8] : List Instr)) =
    ((List.range 4).flatMap fun k => ([.load .xmm8 (16 + k), .xor (var 0 k) (var 0 k) .xmm8, .and (var 0 k) (var 0 k) .xmm9,
      .xor .xmm8 .xmm8 (var 0 k), .store (16 + k) .xmm8] : List VOp)).flatMap (VOp.code V 0) := rfl
  rw [f, Vec.capture, c, List.flatMap_append, captureOps, List.flatMap_append]
  rfl

theorem message_wf : ∀ o ∈ messageOps ++ midOps, o.Wf := by decide

def VOp.noK : VOp → Bool
  | .kw .. => false
  | _ => true

theorem nok_of {os : List VOp} (h : os.all VOp.noK = true) : ∀ o ∈ os, ∀ d t, o ≠ .kw d t := by
  rintro o ho d t rfl; exact absurd (List.all_eq_true.mp h _ ho) Bool.false_ne_true

theorem message_nok : ∀ o ∈ messageOps ++ midOps, ∀ d t, o ≠ .kw d t := nok_of rfl
theorem final_nok : ∀ o ∈ finalOps ++ captureOps, ∀ d t, o ≠ .kw d t := nok_of rfl

theorem final_wf : ∀ o ∈ finalOps ++ captureOps, o.Wf := by decide

/-! ## The operations are well formed -/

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

/-- `s'` is `s` but for `rax`, the vector registers, the flags and the rows. -/
structure SameX (V : Vec) (s s' : State) : Prop where
  gpr : ∀ g, g ≠ .rax → s'.gpr g = s.gpr g
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  frame : Frame [⟨s.gpr .r8, 24 * V.rb⟩] s.mem s'.mem

theorem Same.x {V : Vec} {s s' : State} (h : Same V s s') : SameX V s s' := ⟨fun g _ => by rw [h.gpr], h.rd, h.wr, h.syms, h.frame⟩

theorem SameX.trans {V : Vec} {s s' s'' : State} (h : SameX V s s') (h' : SameX V s' s'') : SameX V s s'' :=
  ⟨fun g hg => (h'.gpr g hg).trans (h.gpr g hg), h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms,
    h.frame.trans (by have := h'.frame; rwa [h.gpr _ (by decide)] at this)⟩

/-- A change of `rax` and the flags. -/
structure Rax (s s' : State) : Prop where
  gpr : ∀ g, g ≠ .rax → s'.gpr g = s.gpr g
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  mem : s'.mem = s.mem
  vec : ∀ r j, s'.zdword r j = s.zdword r j

theorem Rax.x {s s' : State} (V : Vec) (h : Rax s s') : SameX V s s' :=
  ⟨h.gpr, h.rd, h.wr, h.syms, by rw [h.mem]; exact Frame.refl _ _⟩

theorem Rax.st {V : Vec} {E : Env} {δ : Nat} {s s' : State} {L : Nat → Lane} (r : Rax s s') (h : St V E δ s L) : St V E δ s' L := by
  have h8 := r.gpr .r8 (by decide); have h9 := r.gpr .r9 (by decide); have hb := r.gpr .rbx (by decide)
  exact ⟨⟨h.hδ, by rw [h8, hb]; exact h.r8, by rw [h9, r.syms]; exact h.r9, by rw [hb, r.wr]; exact h.scr⟩,
    fun q hq j hj => by rw [r.vec]; exact h.x q hq j hj, by rw [h8, r.mem]; exact h.m, by rw [h8, r.mem]; exact h.sh,
    by rw [hb, r.mem]; exact h.mid⟩

theorem segOps_wf {a : Nat} (ha : a + 16 ≤ 64) : ∀ o ∈ segOps a, o.Wf := fun o ho =>
  roundsOps_wf (a + 16) ha o (by rw [roundsOps_add]; exact List.mem_append_right _ ho)

theorem segOps_at {j a : Nat} (ha : 16 * j ≤ a) : ∀ o ∈ segOps a, o.At j := by
  intro o ho
  obtain ⟨t, -, ho⟩ := List.mem_flatMap.mp ho
  rcases List.mem_append.mp ho with ho | ho
  · unfold wordOps scheduleOps at ho
    split at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    · subst ho; trivial
    · rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [roundOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | trivial | exact Nat.le_trans ha (Nat.le_add_right ..)

/-- 16 rounds. -/
theorem seg_ok {V : Vec} (H : Ok V) {E : Env} {δ j a : Nat} (hj : a < 16 → j = 0) (ha : 16 * j + a + 16 ≤ 64) {s : State} {L : Nat → Lane}
    (h : St V E δ s fun i => sem E (roundsOps (16 * j + a)) (L i)) (hx : s.gpr .rax = BitVec.ofNat 64 (16 * V.kb * j)) :
    WP isa (.block (V.rounds16 a)) s fun s' => Same V s s' ∧ St V E δ s' fun i => sem E (roundsOps (16 * j + a + 16)) (L i) := by
  rw [seg_code V hj]
  refine WP.mono (run_ok H _ h (segOps_wf ha) (Or.inl ⟨hx, segOps_at (Nat.le_add_right ..)⟩)) fun s' ⟨e, h'⟩ => ⟨e, ?_⟩
  have e' : (fun i => sem E (roundsOps (16 * j + a + 16)) (L i)) = fun i => sem E (segOps (16 * j + a)) (sem E (roundsOps (16 * j + a)) (L i)) :=
    funext fun i => by rw [roundsOps_add, sem_append]; rfl
  rw [e']; exact h'

theorem wp_addv {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (s.gpr d + v.signExtend 64) → (∀ r j, s'.zdword r j = s.zdword r j) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q := WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) fun _ _ => rfl)

theorem wp_cmpv {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.syms = s.syms →
      s'.zf = some (s.gpr d - v.signExtend 64 == 0) → (∀ r j, s'.zdword r j = s.zdword r j) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .cmp d (.imm v) :: is)) s Q := WP.cons rfl (k _ rfl rfl rfl rfl rfl rfl fun _ _ => rfl)

theorem add_rax {s : State} {V : Vec} (H : Ok V) {j : Nat} (hj : j < 3) (hx : s.gpr .rax = BitVec.ofNat 64 (16 * V.kb * j)) :
    WP isa (.block [.alu .add .rax (.imm (BitVec.ofNat 32 (16 * V.kb))), .alu .cmp .rax (.imm (BitVec.ofNat 32 (48 * V.kb)))]) s
      fun s' => Rax s s' ∧ s'.gpr .rax = BitVec.ofNat 64 (16 * V.kb * (j + 1)) ∧ s'.zf = some (decide (j + 1 = 3)) := by
  obtain ⟨hb₀, hb⟩ := H.hkb
  have e : s.gpr .rax + (BitVec.ofNat 32 (16 * V.kb)).signExtend 64 = BitVec.ofNat 64 (16 * V.kb * (j + 1)) := by
    rw [hx, Wots4.sext_ofNat (by omega_using [hb]), ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  refine wp_addv fun s₁ w₁ v₁ => wp_cmpv fun s₂ g₂ m₂ rd₂ wr₂ sy₂ z₂ v₂ => WP.block_nil ?_
  have x₁ : s₁.gpr .rax = BitVec.ofNat 64 (16 * V.kb * (j + 1)) := w₁.gpr.trans e
  refine ⟨⟨fun g hg => by rw [g₂, w₁.other g hg], rd₂.trans w₁.rd, wr₂.trans w₁.wr, sy₂.trans w₁.syms, m₂.trans w₁.mem,
    fun r j => (v₂ r j).trans (v₁ r j)⟩, by rw [g₂, x₁], ?_⟩
  have hl : 16 * V.kb * (j + 1) ≤ 16 * V.kb * 3 := Nat.mul_le_mul_left _ hj
  rw [z₂, x₁, Wots4.sext_ofNat (by omega_using [hb]), Wots4.zf_eq (by omega_using [hl, hb]) (by omega_using [hb])]
  refine congrArg some (decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]; omega_using []⟩)
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 16 * V.kb by omega_using [hb₀]) (h.trans (by omega_using []))

theorem rounds48_ok {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane}
    (h : St V E δ s fun i => sem E (roundsOps 16) (L i)) (hx : s.gpr .rax = 0) :
    WP isa V.rounds48 s fun s' => SameX V s s' ∧ St V E δ s' fun i => sem E (roundsOps 64) (L i) := by
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ 3 ∧ SameX V s u ∧
    u.gpr .rax = BitVec.ofNat 64 (16 * V.kb * (3 - n)) ∧ St V E δ u fun i => sem E (roundsOps (16 * (3 - n) + 16)) (L i))
    (fun n u hu => ?_) 3 s ⟨by decide, Nat.le_refl _, ⟨fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _⟩, hx, h⟩
  obtain ⟨h₁, h₂, e, hx, hu⟩ := hu
  rw [WP.block_append_iff]
  refine WP.mono (seg_ok H (a := 16) (fun c => absurd c (Nat.lt_irrefl _)) (by omega_using [h₁]) hu hx) fun u₁ ⟨e₁, s₁⟩ => ?_
  refine WP.mono (add_rax H (j := 3 - n) (by omega_using [h₁]) (by rw [e₁.gpr]; exact hx)) fun u₂ ⟨r₂, x₂, z₂⟩ => ?_
  have e₂ := (e.trans e₁.x).trans (r₂.x V)
  have s₂ := r₂.st s₁
  by_cases c : n = 1
  · subst c
    exact Or.inl ⟨by rw [Wots4.eval_ne z₂]; rfl, e₂, s₂⟩
  · refine Or.inr ⟨by rw [Wots4.eval_ne z₂, decide_eq_false (by omega_using [c, h₁, h₂])]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [c, h₁], by omega_using [h₂], e₂, ?_, ?_⟩⟩
    · rw [x₂, show 3 - (n - 1) = 3 - n + 1 by omega_using [c, h₁, h₂]]
    · rw [show 16 * (3 - (n - 1)) + 16 = 16 * (3 - n) + 16 + 16 by omega_using [c, h₁, h₂]]; exact s₂

theorem wp_rax0 {is : List Instr} {s : State} {Q : State → Prop} (k : ∀ s', Rax s s' → s'.gpr .rax = 0 → WP isa (.block is) s' Q) :
    WP isa (.block (.mov32 .rax (.imm 0) :: is)) s Q :=
  WP.cons rfl (k _ (have w := Upd.setReg s .rax ((0 : BitVec 32).setWidth 64)
    ⟨w.other, w.rd, w.wr, w.syms, w.mem, fun _ _ => rfl⟩) (Upd.setReg s .rax ((0 : BitVec 32).setWidth 64)).gpr)

/-- The vector code of a step, up to the instructions `is` that end its last block. -/
theorem step_vec {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane} (h : St V E δ s L) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ s', SameX V s s' → St V E δ s' (fun j => sem E stepOps (L j)) → WP isa (.block is) s' Q) :
    WP isa (.seq (.block (.mov32 .rax (.imm 0) :: (V.message ++ V.loadMid ++ V.rounds16 0))) (.seq V.rounds48
      (.block (V.final ++ V.capture ++ is)))) s Q := by
  rw [message_code, final_code]
  refine WP.seq (wp_rax0 fun s₀ r₀ x₀ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (run_ok H _ (r₀.st h) message_wf (Or.inr message_nok)) fun s₁ ⟨e₁, h₁⟩ => ?_
  have x₁ : s₁.gpr .rax = 0 := by rw [e₁.gpr]; exact x₀
  generalize hM : (fun j => sem E (messageOps ++ midOps) (L j)) = M at h₁
  have h₁' : St V E δ s₁ fun i => sem E (roundsOps (16 * 0 + 0)) (M i) := h₁
  refine WP.mono (seg_ok H (j := 0) (a := 0) (fun _ => rfl) (by decide) h₁' x₁) fun s₂ ⟨e₂, h₂⟩ => ?_
  refine WP.seq (WP.mono (rounds48_ok H h₂ (by rw [e₂.gpr]; exact x₁)) fun s₃ ⟨e₃, h₃⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (run_ok H _ h₃ final_wf (Or.inr final_nok)) fun s₄ ⟨e₄, h₄⟩ =>
    k s₄ ((((r₀.x V).trans e₁.x).trans (e₂.x.trans e₃)).trans e₄.x) ?_
  have e : (fun j => sem E stepOps (L j)) =
      fun j => sem E (finalOps ++ captureOps) (sem E (roundsOps 64) (sem E (messageOps ++ midOps) (L j))) :=
    funext fun j => by simp only [stepOps, sem_append]
  rw [e]; subst hM; exact h₄

end VG.Proof.SlhDsa.X86_64.WotsSha2
