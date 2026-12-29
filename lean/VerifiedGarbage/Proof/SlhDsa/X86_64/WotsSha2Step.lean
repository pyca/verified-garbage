module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Sem
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsMain
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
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

/-- `Wₜ` of a round `t ≥ 16` to row `t mod 16`. -/
def scheduleOps (t : Nat) : List VOp :=
  [.loadw .xmm9 ((t + 14) % 16), .ssig1 .xmm9 .xmm9, .loadw .xmm8 ((t + 9) % 16), .add .xmm9 .xmm9 .xmm8, .loadw .xmm8 ((t + 1) % 16),
    .ssig0 .xmm8 .xmm8, .add .xmm9 .xmm9 .xmm8, .loadw .xmm8 (t % 16), .add .xmm9 .xmm9 .xmm8, .storew (t % 16) .xmm9]

def roundOps (t : Nat) : List VOp :=
  let a := var t 0; let b := var t 1; let c := var t 2; let d := var t 3
  let e := var t 4; let f := var t 5; let g := var t 6; let h := var t 7
  [.loadw .xmm9 (t % 16), .add h h .xmm9, .shared .xmm8 (8 + t % 8), .add h h .xmm8, .bsig1 .xmm8 e, .add h h .xmm8, .ch .xmm8 e f g,
    .add h h .xmm8, .add d d h, .bsig0 .xmm8 a, .add h h .xmm8, .maj .xmm8 a b c, .add h h .xmm8]

/-- Rounds `8 j` to `8 j + 7`. -/
def rounds8Ops (j : Nat) : List VOp := (List.range 8).flatMap fun i => roundOps (8 * j + i)

/-- `W` of the rounds `8 j + 16` to `8 j + 23`. -/
def schedule8Ops (j : Nat) : List VOp := (List.range 8).flatMap fun i => scheduleOps (8 * j + 16 + i)

def midOps : List VOp := (List.range 8).map fun k => .midw (var 0 k) k

def finalOps : List VOp :=
  (List.range 4).flatMap fun k => [.midw .xmm8 k, .add (var 0 k) (var 0 k) .xmm8, .store k (var 0 k)]

def joinOps (r : Nat) (hi lo : XReg) : List VOp :=
  [.shl .xmm8 hi, .shr .xmm9 lo, .or .xmm8 .xmm8 .xmm9, .store r .xmm8]

def messageOps : List VOp :=
  (List.range 4).map (fun k => .load (var 0 k) k) ++
  [.shr .xmm8 .xmm0, .shared .xmm9 uHash, .or .xmm8 .xmm8 .xmm9, .load .xmm9 21, .shl .xmm9 .xmm9,
    .or .xmm8 .xmm8 .xmm9, .store 5 .xmm8] ++
  joinOps 6 .xmm0 .xmm1 ++ joinOps 7 .xmm1 .xmm2 ++ joinOps 8 .xmm2 .xmm3 ++
  [.shl .xmm8 .xmm3, .shared .xmm9 uPad, .or .xmm8 .xmm8 .xmm9, .store 9 .xmm8] ++
  [.shared .xmm8 uW0, .store 0 .xmm8] ++ [.shared .xmm8 uW1, .store 1 .xmm8] ++
  [.shared .xmm8 uW2, .store 2 .xmm8, .load .xmm8 20, .store 3 .xmm8, .load .xmm8 21, .shr .xmm8 .xmm8, .shl .xmm8 .xmm8,
    .store 4 .xmm8, .xor .xmm8 .xmm8 .xmm8] ++
  (List.range 5).map (fun k => .store (10 + k) .xmm8) ++ [.shared .xmm8 uLen, .store 15 .xmm8]

def captureOps : List VOp :=
  [.load .xmm9 22, .shared .xmm8 uStep, .xor .xmm9 .xmm9 .xmm8, .shared .xmm8 uOnes, .add .xmm9 .xmm9 .xmm8, .sar .xmm9 .xmm9] ++
  (List.range 4).flatMap fun k =>
    [.load .xmm8 (16 + k), .xor (var 0 k) (var 0 k) .xmm8, .and (var 0 k) (var 0 k) .xmm9, .xor .xmm8 .xmm8 (var 0 k),
      .store (16 + k) .xmm8]

theorem var_mod (t k : Nat) : var t k = var (t % 8) k := by
  unfold var; congr 1; omega_using []

theorem wrow_congr (V : Vec) {a b : Nat} (h : a % 16 = b % 16) : V.wrow a = V.wrow b := by
  unfold Vec.wrow; rw [h, show a % 8 = b % 8 by omega_using [h]]

/-- The code of round `i` of eight computes round `8 j + i` in the eight rounds from `8 j` on. -/
theorem round_code (V : Vec) (j : Nat) {i : Nat} (hi : i < 8) : V.round i = (roundOps (8 * j + i)).flatMap (VOp.code V j) := by
  have e : ∀ k, var (8 * j + i) k = var i k := fun k => by
    rw [var_mod, var_mod i, show (8 * j + i) % 8 = i % 8 by omega_using []]
  have w : V.wrow i = V.wrow ((8 * j + i) % 16 + 8 * j) := wrow_congr V (by omega_using [])
  simp only [Vec.round, roundOps, e, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append, List.nil_append,
    ← w, show (8 * j + i) % 8 = i by omega_using [hi]]

theorem schedule_code (V : Vec) (j i : Nat) : V.schedule i = (scheduleOps (8 * j + 16 + i)).flatMap (VOp.code V j) := by
  have w : ∀ k, V.wrow ((8 * j + 16 + i + k) % 16 + 8 * j) = V.wrow (i + k) := fun k => wrow_congr V (by omega_using [])
  have w0 := w 0
  simp only [Nat.add_zero] at w0
  simp only [Vec.schedule, scheduleOps, List.flatMap_cons, List.flatMap_nil, VOp.code, List.append_assoc, List.cons_append,
    List.nil_append, w, w0]

theorem flatMap_code {V : Vec} {j : Nat} {f : Nat → List Instr} {g : Nat → List VOp} {n : Nat}
    (h : ∀ i < n, f i = (g i).flatMap (VOp.code V j)) :
    (List.range n).flatMap f = ((List.range n).flatMap g).flatMap (VOp.code V j) := by
  rw [List.flatMap_assoc, List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem rounds8_code (V : Vec) (j : Nat) : (List.range 8).flatMap V.round = (rounds8Ops j).flatMap (VOp.code V j) :=
  flatMap_code fun _ hi => round_code V j hi

theorem schedule8_code (V : Vec) (j : Nat) : (List.range 8).flatMap V.schedule = (schedule8Ops j).flatMap (VOp.code V j) :=
  flatMap_code fun i _ => schedule_code V j i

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

theorem final_code (V : Vec) : V.final = finalOps.flatMap (VOp.code V 0) := rfl

theorem capture_code (V : Vec) : V.capture = captureOps.flatMap (VOp.code V 0) := by
  have c : (List.range 4).flatMap (fun k => ([V.load .xmm8 (V.row (16 + k)), V.xor (var 0 k) (var 0 k) .xmm8,
      V.and (var 0 k) (var 0 k) .xmm9, V.xor .xmm8 .xmm8 (var 0 k), V.store (V.row (16 + k)) .xmm8] : List Instr)) =
    ((List.range 4).flatMap fun k => ([.load .xmm8 (16 + k), .xor (var 0 k) (var 0 k) .xmm8, .and (var 0 k) (var 0 k) .xmm9,
      .xor .xmm8 .xmm8 (var 0 k), .store (16 + k) .xmm8] : List VOp)).flatMap (VOp.code V 0) := rfl
  rw [Vec.capture, c, captureOps, List.flatMap_append]
  rfl

theorem message_wf : ∀ o ∈ messageOps ++ midOps, o.Wf := by decide

theorem message_abs : (messageOps ++ midOps).all VOp.abs = true := rfl

theorem finalOps_wf : ∀ o ∈ finalOps, o.Wf := by decide
theorem captureOps_wf : ∀ o ∈ captureOps, o.Wf := by decide

/-! ## The operations are well formed -/

theorem roundOps_wf (t : Nat) : ∀ o ∈ roundOps t, o.Wf := by
  have h : ∀ c < 8, ∀ o ∈ [VOp.add (var c 7) (var c 7) .xmm9, .add (var c 7) (var c 7) .xmm8, .bsig1 .xmm8 (var c 4),
      .ch .xmm8 (var c 4) (var c 5) (var c 6), .add (var c 3) (var c 3) (var c 7), .bsig0 .xmm8 (var c 0),
      .maj .xmm8 (var c 0) (var c 1) (var c 2)], o.Wf := by decide
  have := h (t % 8) (Nat.mod_lt _ (by decide))
  simp only [← var_mod, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := this
  simp only [roundOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨by decide, Nat.mod_lt _ (by decide)⟩, h1, ⟨by decide, by omega_using []⟩, h2, h3, h2, h4, h2, h5, h6, h2, h7, h2⟩

theorem scheduleOps_wf (t : Nat) : ∀ o ∈ scheduleOps t, o.Wf := by
  have m : ∀ n, n % 16 < 16 := fun n => Nat.mod_lt n (by decide)
  simp only [scheduleOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨by decide, m _⟩, by decide, ⟨by decide, m _⟩, by decide, ⟨by decide, m _⟩, by decide, by decide, ⟨by decide, m _⟩,
    by decide, by decide, m _⟩

theorem flatMap_wf {g : Nat → List VOp} (h : ∀ i, ∀ o ∈ g i, o.Wf) (n : Nat) : ∀ o ∈ (List.range n).flatMap g, o.Wf := fun o ho =>
  let ⟨i, _, hi⟩ := List.mem_flatMap.mp ho; h i o hi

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

theorem round_sem (E : Env) (L₀ : Lane) (t : Nat) (hK : E.sh (8 + t % 8) = K t) {v : HashValue} (hv : Vars L₀ t v) :
    Vars (sem E (roundOps t) L₀) (t + 1) (roundKW v (K t) (L₀.m (t % 16))) ∧ (sem E (roundOps t) L₀).m = L₀.m := by
  obtain ⟨n, m7, m3⟩ := round_ne t
  -- `Wₜ`
  obtain ⟨L, e₀, x₀, o₀, r₀⟩ : ∃ L, L = (VOp.loadw .xmm9 (t % 16)).sem E L₀ ∧ L.x .xmm9 = L₀.m (t % 16) ∧
      (∀ r, r ≠ .xmm9 → L.x r = L₀.x r) ∧ L.m = L₀.m :=
    ⟨_, rfl, (show upd L₀.x .xmm9 (L₀.m (t % 16)) .xmm9 = _ from upd_self ..), fun r hr => upd_ne _ _ hr, rfl⟩
  have h : Vars L t v := by
    have k : ∀ k < 8, L.x (var t k) = L₀.x (var t k) := fun k hk => o₀ _ (n k hk).2
    unfold Vars
    rw [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide),
      k 7 (by decide)]
    exact hv
  rw [← x₀, ← r₀]
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have i3 := m3 7 (by decide) (by decide)
  -- `h += Wₜ`
  obtain ⟨L₁, e₁, x₁, o₁, r₁⟩ : ∃ L₁, L₁ = (VOp.add (var t 7) (var t 7) .xmm9).sem E L ∧ L₁.x (var t 7) = v[7] + L.x .xmm9 ∧
      (∀ r, r ≠ var t 7 → L₁.x r = L.x r) ∧ L₁.m = L.m :=
    ⟨_, rfl, (upd_self ..).trans (by rw [h7]), fun r hr => upd_ne _ _ hr, rfl⟩
  have i8 := (n 7 (by decide)).1
  obtain ⟨L₂, e₂, x₂, o₂, r₂⟩ := acc E L₁ (.shared .xmm8 (8 + t % 8)) (T := K t) i8 (by rw [← hK]; rfl)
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
  have e : sem E (roundOps t) L₀ = L₇ := by
    refine Eq.trans ?_ e₇
    refine Eq.trans ?_ (show sem E _ L₅ = _ from e₆)
    rw [e₅]
    refine Eq.trans ?_ (show sem E _ L₃ = _ from e₄)
    refine Eq.trans ?_ (show sem E _ L₂ = _ from e₃)
    refine Eq.trans ?_ (show sem E _ L₁ = _ from e₂)
    rw [e₁, e₀]; simp only [roundOps, sem, List.foldl_cons]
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

theorem schedule_sem (E : Env) (L : Lane) (M : Block) {t : Nat} (ht : 16 ≤ t) (h : Win M t L.m) :
    let L' := sem E (scheduleOps t) L
    Win M (t + 1) L'.m ∧ (∀ r, r ≠ .xmm8 → r ≠ .xmm9 → L'.x r = L.x r) ∧ ∀ r, 16 ≤ r → L'.m r = L.m r := by
  intro L'
  have e2 := h (t - 2) (by omega_using []) (Or.inl (by omega_using [ht]))
  have e7 := h (t - 7) (by omega_using []) (Or.inl (by omega_using [ht]))
  have e15 := h (t - 15) (by omega_using []) (Or.inl (by omega_using [ht]))
  have e16 := h (t - 16) (by omega_using []) (Or.inl (by omega_using [ht]))
  rw [show (t - 2) % 16 = (t + 14) % 16 by omega_using [ht]] at e2
  rw [show (t - 7) % 16 = (t + 9) % 16 by omega_using [ht]] at e7
  rw [show (t - 15) % 16 = (t + 1) % 16 by omega_using [ht]] at e15
  rw [show (t - 16) % 16 = t % 16 by omega_using [ht]] at e16
  have e : L'.m = upd L.m (t % 16) (W M t) ∧ ∀ r, r ≠ .xmm8 → r ≠ .xmm9 → L'.x r = L.x r := by
    show (sem E (scheduleOps t) L).m = _ ∧ ∀ r, _ → _ → (sem E (scheduleOps t) L).x r = _
    have n89 : XReg.xmm9 ≠ .xmm8 := by decide
    rw [Proof.Sha256.W_ge M ht]
    simp only [scheduleOps, sem, List.foldl, VOp.sem, upd_self, upd_ne, ne_eq, n89, not_false_eq_true, e2, e7, e15, e16,
      true_and]
    intro r h₈ h₉
    simp only [upd_ne, ne_eq, h₈, h₉, not_false_eq_true]
  obtain ⟨hm, hr⟩ := e
  refine ⟨fun i h₁ h₂ => ?_, hr, fun r h => ?_⟩
  · rw [hm]
    by_cases c : i = t
    · subst c; exact upd_self ..
    · rw [upd_ne _ _ (by omega_using [h₁, h₂, c, ht])]; exact h i (by omega_using [h₁]) (Or.inl (by omega_using [h₂, c, ht]))
  · rw [hm, upd_ne _ _ (by omega_using [h])]

/-- Before the rounds from `8 j` on: their words, and the working variables. -/
def Before (H : HashValue) (M : Block) (m₀ : Nat → Word) (j : Nat) (L : Lane) : Prop :=
  Vars L (8 * j) (Spec.Sha256.rounds H M (8 * j)) ∧ Win M (min (8 * j + 16) 64) L.m ∧ ∀ r, 16 ≤ r → L.m r = m₀ r

theorem sem_range (E : Env) (g : Nat → List VOp) (L : Lane) (n : Nat) :
    sem E ((List.range (n + 1)).flatMap g) L = sem E (g n) (sem E ((List.range n).flatMap g) L) := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, sem_append]

theorem rounds8_sem {E : Env} {H : HashValue} {M : Block} {m₀ : Nat → Word} {j : Nat} (hj : j < 8) (hK : ∀ i < 8, E.sh (8 + i) = K (8 * j + i))
    {L : Lane} (h : Before H M m₀ j L) :
    let L' := sem E (rounds8Ops j) L
    Vars L' (8 * (j + 1)) (Spec.Sha256.rounds H M (8 * (j + 1))) ∧ L'.m = L.m := by
  have q : ∀ n ≤ 8, Vars (sem E ((List.range n).flatMap fun i => roundOps (8 * j + i)) L) (8 * j + n)
      (Spec.Sha256.rounds H M (8 * j + n)) ∧ (sem E ((List.range n).flatMap fun i => roundOps (8 * j + i)) L).m = L.m := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨h.1, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨i₁, i₂⟩ := ih (Nat.le_of_succ_le hn)
      rw [sem_range]
      obtain ⟨r₁, r₂⟩ := round_sem E _ (8 * j + n) (by
        rw [show (8 * j + n) % 8 = n by omega_using [hn]]; exact hK n hn) i₁
      refine ⟨?_, r₂.trans i₂⟩
      rw [i₂, h.2.1 (8 * j + n) (by omega_using [hj]) (Or.inl (by omega_using [hj, hn]))] at r₁
      rw [← Nat.add_assoc, Proof.Sha256.rounds_succ, Proof.Sha256.round_eq]
      exact r₁
  exact q 8 (Nat.le_refl _)

theorem schedule8_sem {E : Env} {H : HashValue} {M : Block} {m₀ : Nat → Word} {j : Nat} (hj : j < 6) {L : Lane}
    (hv : Vars L (8 * (j + 1)) (Spec.Sha256.rounds H M (8 * (j + 1)))) (hw : Win M (min (8 * j + 16) 64) L.m)
    (hm : ∀ r, 16 ≤ r → L.m r = m₀ r) : Before H M m₀ (j + 1) (sem E (schedule8Ops j) L) := by
  rw [Nat.min_eq_left (by omega_using [hj])] at hw
  have q : ∀ n, Win M (8 * j + 16 + n) (sem E ((List.range n).flatMap fun i => scheduleOps (8 * j + 16 + i)) L).m ∧
      (∀ r, r ≠ .xmm8 → r ≠ .xmm9 → (sem E ((List.range n).flatMap fun i => scheduleOps (8 * j + 16 + i)) L).x r = L.x r) ∧
      ∀ r, 16 ≤ r → (sem E ((List.range n).flatMap fun i => scheduleOps (8 * j + 16 + i)) L).m r = L.m r := by
    intro n
    induction n with
    | zero => exact ⟨hw, fun _ _ _ => rfl, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      rw [sem_range]
      obtain ⟨r₁, r₂, r₃⟩ := schedule_sem E _ M (by omega_using []) i₁
      exact ⟨r₁, fun r a b => (r₂ r a b).trans (i₂ r a b), fun r a => (r₃ r a).trans (i₃ r a)⟩
  obtain ⟨q₁, q₂, q₃⟩ := q 8
  have ne := (round_ne (8 * (j + 1))).1
  have k := fun k (hk : k < 8) => q₂ _ (ne k hk).1 (ne k hk).2
  refine ⟨?_, by rw [Nat.min_eq_left (by omega_using [hj]), show 8 * (j + 1) + 16 = 8 * j + 16 + 8 by omega_using []]; exact q₁,
    fun r hr => (q₃ r hr).trans (hm r hr)⟩
  unfold Vars schedule8Ops
  rw [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide),
    k 7 (by decide)]
  exact hv

/-! ## The message, and the values after it -/

/-- The block that a lane compresses: `ADRSᶜ ‖ value`, and the padding. -/
def msg (E : Env) (m : Nat → Word) : Block := fun i =>
  [E.sh uW0, E.sh uW1, E.sh uW2, m 20, m 21 >>> 16 <<< 16, m 0 >>> 16 ||| E.sh uHash ||| m 21 <<< 16, m 0 <<< 16 ||| m 1 >>> 16, m 1 <<< 16 ||| m 2 >>> 16,
    m 2 <<< 16 ||| m 3 >>> 16, m 3 <<< 16 ||| E.sh uPad, 0, 0, 0, 0, 0, E.sh uLen].getD i 0

/-- An operation that stores only to rows below `n`. -/
def VOp.Below (n : Nat) : VOp → Prop
  | .store q _ | .storew q _ => q < n
  | _ => True

instance (n : Nat) (o : VOp) : Decidable (o.Below n) := by cases o <;> (simp only [VOp.Below]; infer_instance)

theorem sem_keep (E : Env) {n : Nat} : ∀ (os : List VOp), (∀ o ∈ os, o.Below n) → ∀ (L : Lane) {r : Nat}, n ≤ r → (sem E os L).m r = L.m r
  | [], _, _, _, _ => rfl
  | o :: os, h, L, r, hr => by
    refine (sem_keep E os (fun o ho => h o (List.mem_cons_of_mem _ ho)) (o.sem E L) hr).trans ?_
    have ho := h o (List.mem_cons_self ..)
    cases o with
    | store q x | storew q x => exact upd_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le ho hr))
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
    | 10, _ => exact BitVec.xor_self (x := L.m 21 >>> 16 <<< 16)
    | 11, _ => exact BitVec.xor_self (x := L.m 21 >>> 16 <<< 16)
    | 12, _ => exact BitVec.xor_self (x := L.m 21 >>> 16 <<< 16)
    | 13, _ => exact BitVec.xor_self (x := L.m 21 >>> 16 <<< 16)
    | 14, _ => exact BitVec.xor_self (x := L.m 21 >>> 16 <<< 16)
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

/-- `E'` is `E` but for the constants of the rounds. -/
structure Ag (E E' : Env) : Prop where
  sh : ∀ u < 8, E'.sh u = E.sh u
  mid : ∀ k, E'.mid k = E.mid k

/-- What a step does to a lane: it compresses the block of the value, and
captures the result under the mask. -/
structure Stepped (E : Env) (H : HashValue) (L L' : Lane) : Prop where
  val : ∀ k, (h : k < 4) → L'.m k = (compress H (msg E L.m))[k]
  cap : ∀ k, (h : k < 4) → L'.m (16 + k) = L.m (16 + k) ^^^ (((compress H (msg E L.m))[k] ^^^ L.m (16 + k)) &&& mask E L.m)
  keep : ∀ r, 20 ≤ r → L'.m r = L.m r

theorem step_sem {E E' : Env} (a : Ag E E') {L L₁ : Lane} {H : HashValue} (hm : ∀ k, (h : k < 8) → E.mid k = H[k])
    (h : Before H (msg E L.m) L.m 8 L₁) : Stepped E H L (sem E' (finalOps ++ captureOps) L₁) := by
  obtain ⟨f₁, f₂, f₃⟩ := final_sem E' L₁ H _ (fun k hk => (a.mid k).trans (hm k hk)) h.1
  have k := h.2.2
  have km : mask E' L₁.m = mask E L.m := by
    unfold mask; rw [k 22 (by decide), a.sh uStep (by decide), a.sh uOnes (by decide)]
  exact ⟨f₁, fun j hj => by rw [f₂ j hj, k _ (Nat.le_add_right ..), km]; rfl, fun r hr => by rw [f₃ r hr, k r (by omega_using [hr])]⟩

/-! ## The machine -/

/-- The registers that a step changes, but for `r14`. -/
abbrev tmp : List Reg := [.rax, .rcx, .rdx]

/-- `s'` is `s` but for `tmp`, the vector registers, the flags and the rows. -/
structure SameX (V : Vec) (s s' : State) : Prop where
  gpr : ∀ g, g ∉ tmp → s'.gpr g = s.gpr g
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  frame : Frame [⟨s.gpr .r8, V.sz⟩] s.mem s'.mem

theorem Same.x {V : Vec} {s s' : State} (h : Same V s s') : SameX V s s' := ⟨fun g _ => by rw [h.gpr], h.rd, h.wr, h.syms, h.frame⟩

theorem SameX.trans {V : Vec} {s s' s'' : State} (h : SameX V s s') (h' : SameX V s' s'') : SameX V s s'' :=
  ⟨fun g hg => (h'.gpr g hg).trans (h.gpr g hg), h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms,
    h.frame.trans (by have := h'.frame; rwa [h.gpr _ (by decide)] at this)⟩

/-- `SameX`, but for `r9` too, where the hash puts the address of the
constants. -/
structure SameH (V : Vec) (s s' : State) : Prop where
  gpr : ∀ g, g ∉ .r9 :: tmp → s'.gpr g = s.gpr g
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  frame : Frame [⟨s.gpr .r8, V.sz⟩] s.mem s'.mem

/-- A change of `tmp` and the flags. -/
structure Rax (s s' : State) : Prop where
  gpr : ∀ g, g ∉ tmp → s'.gpr g = s.gpr g
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  mem : s'.mem = s.mem
  vec : ∀ r j, s'.zdword r j = s.zdword r j

theorem Rax.trans {s s' s'' : State} (h : Rax s s') (h' : Rax s' s'') : Rax s s'' :=
  ⟨fun g hg => (h'.gpr g hg).trans (h.gpr g hg), h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms, h'.mem.trans h.mem,
    fun r j => (h'.vec r j).trans (h.vec r j)⟩

theorem Rax.x {s s' : State} (V : Vec) (h : Rax s s') : SameX V s s' :=
  ⟨h.gpr, h.rd, h.wr, h.syms, by rw [h.mem]; exact Frame.refl _ _⟩

theorem Rax.st {V : Vec} {E : Env} {δ : Nat} {s s' : State} {L : Nat → Lane} (r : Rax s s') (h : St V E δ s L) : St V E δ s' L := by
  have h8 := r.gpr .r8 (by decide); have hb := r.gpr .rbx (by decide)
  exact ⟨⟨h.hδ, by rw [h8, hb]; exact h.r8, by rw [hb, r.wr]; exact h.scr⟩,
    fun q hq j hj => by rw [r.vec]; exact h.x q hq j hj, by rw [h8, r.mem]; exact h.m, by rw [h8, r.mem]; exact h.sh,
    by rw [hb, r.mem]; exact h.mid⟩

theorem St.r9 {V : Vec} {E : Env} {δ : Nat} {s s' : State} {L : Nat → Lane} {v : BitVec 64} (h : St V E δ s L) (w : Upd s s' .r9 v)
    (hv : ∀ r j, s'.zdword r j = s.zdword r j) : St V E δ s' L := by
  have h8 := w.other .r8 (by decide); have hb := w.other .rbx (by decide)
  exact ⟨⟨h.hδ, by rw [h8, hb]; exact h.r8, by rw [hb, w.wr]; exact h.scr⟩,
    fun q hq j hj => by rw [hv]; exact h.x q hq j hj, by rw [h8, w.mem]; exact h.m, by rw [h8, w.mem]; exact h.sh,
    by rw [hb, w.mem]; exact h.mid⟩

theorem Rax.upd {s s' : State} {d : Reg} {v : BitVec 64} (w : Upd s s' d v) (hd : d ∈ tmp) (hv : ∀ r j, s'.zdword r j = s.zdword r j) :
    Rax s s' := ⟨fun _ hg => w.other _ fun e => hg (e ▸ hd), w.rd, w.wr, w.syms, w.mem, hv⟩

/-- An instruction that writes a register of `tmp` and the flags. -/
theorem wp_tmp {i : Instr} {d : Reg} {v : BitVec 64} {is : List Instr} {s s₁ : State} {Q : State → Prop} (e : exec i s = some s₁)
    (w : Upd s s₁ d v) (hd : d ∈ tmp) (hv : ∀ r j, s₁.zdword r j = s.zdword r j)
    (k : ∀ s', Rax s s' → Upd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (i :: is)) s Q :=
  WP.cons e (k _ (.upd w hd hv) w)

theorem wp_cmpv {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Rax s s' → s'.gpr = s.gpr → s'.zf = some (s.gpr d - v.signExtend 64 == 0) →
      s'.cf = some (decide ((s.gpr d).toNat < (v.signExtend 64).toNat)) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .cmp d (.imm v) :: is)) s Q :=
  WP.cons rfl (k _ ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ rfl rfl rfl)

theorem half_swap {V : Vec} (H : Ok V) (j : Nat) : BitVec.ofNat 64 (8 * V.rb * (j % 2)) ^^^ (BitVec.ofNat 32 (8 * V.rb)).signExtend 64 =
    BitVec.ofNat 64 (8 * V.rb * ((j + 1) % 2)) := by
  have hb : V.rb = 64 ∨ V.rb = 32 := by have := rowsLen H; omega_using [this]
  rcases (by omega_using [] : j % 2 = 0 ∧ (j + 1) % 2 = 1 ∨ j % 2 = 1 ∧ (j + 1) % 2 = 0) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases hb with hb | hb <;> rw [h, h', hb] <;> decide

theorem turn_ok {V : Vec} (H : Ok V) {s : State} {j : Nat} (hj : j < 8) (h : Half V j s) (hx : s.gpr .rax = BitVec.ofNat 64 (32 * j)) :
    WP isa (.block V.turn) s fun s' => Rax s s' ∧ Half V (j + 1) s' ∧ s'.gpr .rax = BitVec.ofNat 64 (32 * (j + 1)) ∧
      s'.zf = some (decide (j + 1 = 8)) := by
  unfold Vec.turn
  refine wp_tmp rfl (Upd.flags _ _ _ _ _ _) (by decide) (fun _ _ => rfl) fun s₁ r₁ w₁ => ?_
  refine wp_tmp rfl (Upd.flags _ _ _ _ _ _) (by decide) (fun _ _ => rfl) fun s₂ r₂ w₂ => ?_
  refine wp_tmp rfl (Upd.flags _ _ _ _ _ _) (by decide) (fun _ _ => rfl) fun s₃ r₃ w₃ => ?_
  refine wp_cmpv fun s₄ r₄ g₄ z₄ _ => WP.block_nil ?_
  have x₃ : s₃.gpr .rax = BitVec.ofNat 64 (32 * (j + 1)) := by
    rw [w₃.gpr, w₂.other _ (by decide), w₁.other _ (by decide)]
    show s.gpr .rax + _ = _
    rw [hx, show BitVec.signExtend 64 (32 : BitVec 32) = BitVec.ofNat 64 32 from by decide, ← BitVec.ofNat_add]; rfl
  refine ⟨((r₁.trans r₂).trans r₃).trans r₄, ⟨?_, ?_⟩, by rw [g₄, x₃], ?_⟩
  · rw [g₄, w₃.other _ (by decide), w₂.other _ (by decide), w₁.gpr]
    show s.gpr .rcx ^^^ _ = _
    rw [h.1]; exact half_swap H j
  · rw [g₄, w₃.other _ (by decide), w₂.gpr]
    show s₁.gpr .rdx ^^^ _ = _
    rw [w₁.other _ (by decide), h.2]; exact half_swap H (j + 1)
  · rw [z₄, x₃, show BitVec.signExtend 64 (256 : BitVec 32) = BitVec.ofNat 64 256 from by decide,
      Wots4.zf_eq (by omega_using [hj]) (by decide)]
    exact congrArg some (decide_eq_decide.mpr (by omega_using []))

/-- `E` with the constants of the rounds from `8 j` on. -/
def withK (E : Env) (j : Nat) : Env := ⟨fun u => if u < 8 then E.sh u else K (8 * j + (u - 8)), E.mid⟩

theorem withK_ag (E : Env) (j : Nat) : Ag E (withK E j) := ⟨fun _ h => ite_eq_left h, fun _ => rfl⟩

theorem withK_k (E : Env) (j : Nat) : ∀ i < 8, (withK E j).sh (8 + i) = K (8 * j + i) := fun i _ =>
  (ite_eq_right (by omega_using [])).trans (by rw [Nat.add_sub_cancel_left])

theorem constants_st {V : Vec} (H : Ok V) {E E' : Env} (a : Ag E E') {δ j : Nat} (hj : j < 8) {s : State} {L : Nat → Lane}
    (h : St V E' δ s L) (h9 : s.gpr .r9 = s.syms Impl.Sha256.X86_64.ShaNi.kName) (hx : s.gpr .rax = BitVec.ofNat 64 (32 * j)) :
    WP isa (.block V.constants) s fun s' => Same V s s' ∧ St V (withK E j) δ s' L := by
  have hb := rowsLen H
  have hd := h.hδ
  refine WP.mono (constants_ok hj h9 hx (at_off ..) (h.row H (r := 23) (j := 8) (by omega_using [hb]))) fun s' ⟨⟨g, rd, wr, sy⟩, f, v, z⟩ => ?_
  have hat : V.at 23 8 = 23 * V.rb + 32 := by unfold Vec.at; omega_using []
  -- a doubleword outside the constants
  have keep : ∀ o, o + 4 ≤ 4096 → (V.at 23 8 + 32 ≤ o ∨ o + 4 ≤ V.at 23 8) →
      s'.mem.readW (s.gpr .r8 + BitVec.ofNat 64 o) 32 = s.mem.readW (s.gpr .r8 + BitVec.ofNat 64 o) 32 := fun o ho hs =>
    Mem.readW_congr fun i hi => f _ fun q hq => by
      rw [List.mem_singleton.mp hq]
      intro hc
      exact Offset.sep (s.gpr .r8) (d := V.at 23 8) (n := 32) (e := o) (k := 4) (by omega_using [hs]) (by omega_using [hat, hb])
        (by omega_using [ho]) _ (by simp only [Region.Contains] at hc; exact hc) (by
          rw [Mem.sub_ofNat_toNat _ (by omega_using [hi])]; exact hi)
  refine ⟨⟨g, rd, wr, sy, f.sub fun q hq => by
      rw [List.mem_singleton.mp hq]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega_using [hat, hb])⟩⟩,
    h.toRdy.of g wr, fun q hq l hl => by rw [z q hq.1 l]; exact h.x q hq l hl, fun r hr l hl => ?_, fun u hu => ?_, fun k hk => ?_⟩
  · rw [g, ← h.m r hr l hl]
    have := Nat.mul_le_mul_left V.rb (show r + 1 ≤ 23 from hr)
    rw [Nat.mul_add] at this
    exact keep _ (by unfold Vec.at; omega_using [this, hl, hb]) (Or.inr (by rw [hat]; unfold Vec.at; omega_using [this, hl, hb]))
  · rw [g]
    by_cases c : u < 8
    · refine Eq.trans ?_ ((h.sh u hu).trans ((a.sh u c).trans (ite_eq_left c).symm))
      exact keep _ (by unfold Vec.at; omega_using [c, hb]) (Or.inr (by rw [hat]; unfold Vec.at; omega_using [c]))
    · refine Eq.trans ?_ (ite_eq_right c).symm
      rw [← v (u - 8) (by omega_using [hu, c]), Offset.add_add]
      unfold rowW
      exact congrArg (fun a => s'.mem.readW (s.gpr .r8 + BitVec.ofNat 64 a) 32) (by unfold Vec.at; omega_using [c])
  · show _ = E.mid k
    rw [g, ← a.mid k, ← h.mid k hk]
    have e : s.gpr .rbx + BitVec.ofNat 64 (1600 + 4 * k) = s.gpr .r8 + BitVec.ofNat 64 (1600 + 4 * k - δ) := by
      rw [h.r8, Offset.add_add]; exact congrArg _ (congrArg _ (by omega_using [hd]))
    rw [e]; exact keep _ (by omega_using [hk]) (Or.inl (by omega_using [hat, hb, hd]))

/-- Eight rounds. -/
theorem rounds8_ok {V : Vec} (H : Ok V) {E E' : Env} (a : Ag E E') {δ j : Nat} (hj : j < 8) {s : State} {L : Nat → Lane}
    (h : St V E' δ s L) (h9 : s.gpr .r9 = s.syms Impl.Sha256.X86_64.ShaNi.kName) (hh : Half V j s) (hx : s.gpr .rax = BitVec.ofNat 64 (32 * j)) {Hv : HashValue} {M : Nat → Block}
    {m₀ : Nat → Nat → Word} (b : ∀ i, Before Hv (M i) (m₀ i) j (L i)) :
    WP isa V.rounds8 s fun s' => SameX V s s' ∧ Half V (j + 1) s' ∧ s'.gpr .rax = BitVec.ofNat 64 (32 * (j + 1)) ∧
      s'.zf = some (decide (j + 1 = 8)) ∧ ∃ E' L', Ag E E' ∧ St V E' δ s' L' ∧ ∀ i, Before Hv (M i) (m₀ i) (j + 1) (L' i) := by
  unfold Vec.rounds8
  rw [rounds8_code V j]
  refine WP.seq ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (constants_st H a hj h h9 hx) fun s₁ ⟨e₁, h₁⟩ => ?_
  have half : ∀ {u : State}, u.gpr = s.gpr → Half V j u := fun e => ⟨by rw [e]; exact hh.1, by rw [e]; exact hh.2⟩
  rw [WP.block_append_iff]
  refine WP.mono (run_ok H _ h₁ (flatMap_wf (fun i => roundOps_wf _) 8) (Or.inl (half e₁.gpr))) fun s₂ ⟨e₂, h₂⟩ => ?_
  refine wp_cmpv fun s₃ r₃ g₃ _ c₃ => WP.block_nil ?_
  have h₃ := r₃.st h₂
  have g : s₃.gpr = s.gpr := by rw [g₃, e₂.gpr, e₁.gpr]
  have x := (e₁.trans e₂).x.trans (r₃.x V)
  have q := fun i => rounds8_sem hj (withK_k E j) (b i)
  have fin : ∀ {s₄ : State} {L' : Nat → Lane}, SameX V s s₄ → s₄.gpr = s.gpr → St V (withK E j) δ s₄ L' →
      (∀ i, Before Hv (M i) (m₀ i) (j + 1) (L' i)) → WP isa (.block V.turn) s₄ fun s' => SameX V s s' ∧ Half V (j + 1) s' ∧
        s'.gpr .rax = BitVec.ofNat 64 (32 * (j + 1)) ∧ s'.zf = some (decide (j + 1 = 8)) ∧
        ∃ E' L', Ag E E' ∧ St V E' δ s' L' ∧ ∀ i, Before Hv (M i) (m₀ i) (j + 1) (L' i) := fun x' g' h' b' =>
    WP.mono (turn_ok H hj (half g') (by rw [g']; exact hx)) fun s₅ ⟨r₅, h₅, x₅, z₅⟩ =>
      ⟨x'.trans (r₅.x V), h₅, x₅, z₅, _, _, withK_ag E j, r₅.st h', b'⟩
  have ec : isa.eval .b s₃ = some (decide (j < 6)) := by
    show s₃.cf = _
    rw [c₃, e₂.gpr, e₁.gpr, hx, show (BitVec.signExtend 64 (192 : BitVec 32)).toNat = 192 from by decide, BitVec.toNat_ofNat]
    exact congrArg some (decide_eq_decide.mpr (by omega_using [hj]))
  refine WP.seq (WP.ite _ ec (fun c => ?_) fun c => WP.block_nil ?_)
  · have c := of_decide_eq_true c
    rw [schedule8_code V j]
    refine WP.mono (run_ok H _ h₃ (flatMap_wf (fun i => scheduleOps_wf _) 8) (Or.inl (half g))) fun s₄ ⟨e₄, h₄⟩ => ?_
    exact fin (x.trans e₄.x) (by rw [e₄.gpr, g]) h₄ fun i =>
      schedule8_sem c (q i).1 (by rw [(q i).2]; exact (b i).2.1) (by rw [(q i).2]; exact (b i).2.2)
  · have c := of_decide_eq_false c
    refine fin x g h₃ fun i => ⟨(q i).1, ?_, by rw [(q i).2]; exact (b i).2.2⟩
    have := (b i).2.1
    rw [(q i).2, Nat.min_eq_right (by omega_using [c])]
    rwa [Nat.min_eq_right (by omega_using [c])] at this

theorem first_ok {V : Vec} (H : Ok V) (s : State) : WP isa (.block V.first) s fun s' => Rax s s' ∧ Half V 0 s' ∧ s'.gpr .rax = 0 := by
  have hb := rowsLen H
  unfold Vec.first
  refine wp_tmp rfl (Upd.setReg _ _ _) (by decide) (fun _ _ => rfl) fun s₁ r₁ w₁ => ?_
  refine wp_tmp rfl (Upd.setReg _ _ _) (by decide) (fun _ _ => rfl) fun s₂ r₂ w₂ => ?_
  refine wp_tmp rfl (Upd.setReg _ _ _) (by decide) (fun _ _ => rfl) fun s₃ r₃ w₃ => WP.block_nil ?_
  refine ⟨(r₁.trans r₂).trans r₃, ⟨?_, ?_⟩, ?_⟩
  · rw [w₃.other _ (by decide), w₂.gpr]; rfl
  · rw [w₃.gpr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hb]
  · rw [w₃.other _ (by decide), w₂.other _ (by decide), w₁.gpr]; rfl

/-- The vector code of a hash, with the operations `os` and the instructions
`is` after it. -/
theorem hash_vec {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane} (h : St V E δ s L) {Hv : HashValue}
    (hm : ∀ k, (h : k < 8) → E.mid k = Hv[k]) {os : List VOp} (hw : ∀ o ∈ os, o.Wf) (ha : os.all VOp.abs = true)
    {is : List Instr} {Q : State → Prop}
    (k : ∀ s' E' (L₁ L' : Nat → Lane), SameH V s s' → Ag E E' → St V E' δ s' L' → (∀ i, Before Hv (msg E (L i).m) (L i).m 8 (L₁ i)) →
      (∀ i, L' i = sem E' (finalOps ++ os) (L₁ i)) → WP isa (.block is) s' Q) :
    WP isa (.seq V.hash (.block (os.flatMap (VOp.code V 0) ++ is))) s Q := by
  unfold Vec.hash
  rw [message_code]
  refine WP.seq (WP.seq ?_)
  rw [WP.block_append_iff]
  refine WP.mono (run_ok H _ h message_wf (Or.inr message_abs) (n := 0)) fun s₁ ⟨e₁, h₁⟩ => ?_
  refine WP.cons rfl ?_
  have w := Upd.setReg s₁ .r9 (s₁.syms Impl.Sha256.X86_64.ShaNi.kName)
  have hv : ∀ r j, (s₁.setReg .r9 (s₁.syms Impl.Sha256.X86_64.ShaNi.kName)).zdword r j = s₁.zdword r j := fun _ _ => rfl
  generalize s₁.setReg .r9 (s₁.syms Impl.Sha256.X86_64.ShaNi.kName) = s₀ at w hv ⊢
  have c₀ : ∀ g, g ≠ .r9 → s₀.gpr g = s.gpr g := fun g hg => by rw [w.other g hg, e₁.gpr]
  have t₀ := h₁.r9 w hv
  have fin : ∀ {u : State}, SameX V s₀ u → SameH V s u := fun x =>
    ⟨fun g hg => (x.gpr g fun c => hg (.tail _ c)).trans (c₀ g fun c => hg (c ▸ .head _)), x.rd.trans (w.rd.trans e₁.rd),
      x.wr.trans (w.wr.trans e₁.wr), x.syms.trans (w.syms.trans e₁.syms), e₁.frame.trans (by
        have := x.frame; rwa [c₀ _ (by decide), w.mem] at this)⟩
  refine WP.mono (first_ok H s₀) fun s₂ ⟨r₂, hh₂, x₂⟩ => ?_
  refine WP.seq (WP.mono (WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ 8 ∧ SameX V s₀ u ∧ Half V (8 - n) u ∧
    u.gpr .rax = BitVec.ofNat 64 (32 * (8 - n)) ∧ ∃ E' L', Ag E E' ∧ St V E' δ u L' ∧
      ∀ i, Before Hv (msg E (L i).m) (L i).m (8 - n) (L' i))
    (Q := fun u => SameX V s₀ u ∧ ∃ E' L', Ag E E' ∧ St V E' δ u L' ∧ ∀ i, Before Hv (msg E (L i).m) (L i).m 8 (L' i))
    (fun n u hu => ?_) 8 s₂ ⟨by decide, Nat.le_refl _, r₂.x V, hh₂, x₂, E, _, ⟨fun _ _ => rfl, fun _ => rfl⟩, r₂.st t₀,
      fun i => ?_⟩) fun s₃ ⟨e₃, E', L', a, h₃, b₃⟩ => ?_)
  · obtain ⟨n₁, n₂, e, hh, hx, E', L', a, hu, b⟩ := hu
    refine WP.mono (rounds8_ok H a (j := 8 - n) (by omega_using [n₁]) hu (by rw [e.gpr _ (by decide), w.gpr, e.syms, w.syms]) hh hx b) fun u' ⟨e', hh', x', z', E'', L'', a', h', b'⟩ => ?_
    by_cases c : n = 1
    · subst c
      exact Or.inl ⟨by rw [Wots4.eval_ne z']; rfl, e.trans e', E'', L'', a', h', b'⟩
    · refine Or.inr ⟨by rw [Wots4.eval_ne z', decide_eq_false (by omega_using [c, n₁, n₂])]; rfl, n - 1, by omega_using [n₁],
        ⟨by omega_using [c, n₁], by omega_using [n₂], e.trans e', ?_⟩⟩
      rw [show 8 - (n - 1) = 8 - n + 1 by omega_using [c, n₁, n₂]]
      exact ⟨hh', x', E'', L'', a', h', b'⟩
  · obtain ⟨w, v, m⟩ := message_sem E (L i) Hv hm
    exact ⟨v, fun i h₁ h₂ => w i (Nat.zero_le _) (Or.inr (by omega_using [h₂])), m⟩
  · rw [final_code]
    refine WP.mono (run_ok H _ h₃ finalOps_wf (Or.inr rfl) (n := 0)) fun s₄ ⟨e₄, h₄⟩ => ?_
    rw [WP.block_append_iff]
    exact WP.mono (run_ok H _ h₄ hw (Or.inr ha) (n := 0)) fun s₅ ⟨e₅, h₅⟩ =>
      k s₅ E' L' _ (fin ((e₃.trans e₄.x).trans e₅.x)) a h₅ b₃ fun i => (sem_append ..).symm

/-- The vector code of a step, up to the instructions `is` that end its last block. -/
theorem step_vec {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane} (h : St V E δ s L) {Hv : HashValue}
    (hm : ∀ k, (h : k < 8) → E.mid k = Hv[k]) {is : List Instr} {Q : State → Prop}
    (k : ∀ s' E' L', SameH V s s' → Ag E E' → St V E' δ s' L' → (∀ j, Stepped E Hv (L j) (L' j)) → WP isa (.block is) s' Q) :
    WP isa (.seq V.hash (.block (V.capture ++ is))) s Q := by
  rw [capture_code]
  exact hash_vec H h hm captureOps_wf rfl fun s' E' L₁ L' x a t b e =>
    k s' E' L' x a t fun j => by rw [e j]; exact step_sem a hm (b j)

end VG.Proof.SlhDsa.X86_64.WotsSha2
