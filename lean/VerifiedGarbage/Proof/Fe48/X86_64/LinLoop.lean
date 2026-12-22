module

public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Linear combinations a limb at a time

A sum of field elements in slots, a limb at a time: each pass loads one limb of each input through a
pointer register, combines the lanes, and stores one limb of the result. `iterChk`, which the kernel
evaluates, checks one pass's code: that the register stored holds, lane by lane, the linear combination
of the lanes loaded, modulo `2 ^ 64` (`iter_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (vi vi_lt vi_vreg qv)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4 sel4_lt)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- The key of lane `k` of the limb loaded through pointer `i`. -/
def kL (i k : Nat) : Nat := Nat.succ (Nat.add (Nat.mul 4 i) k)

/-- What a key stands for: lane `k` of the 32 bytes at pointer `i`. -/
def valL (ps : List Reg) (s : State) (key : Nat) : Int :=
  if key = 0 then 1 else (s.mem.readW (s.gpr (ps.getD ((key - 1) / 4) .rsi) + BitVec.ofNat 64 (8 * ((key - 1) % 4))) 64).toInt

theorem valL_kL (ps : List Reg) (s : State) (i : Nat) {k : Nat} (hk : k < 4) :
    valL ps s (kL i k) = (s.mem.readW (s.gpr (ps.getD i .rsi) + BitVec.ofNat 64 (8 * k)) 64).toInt := by
  unfold valL kL
  rw [ite_eq_right (Nat.succ_ne_zero _), show Nat.succ (Nat.add (Nat.mul 4 i) k) - 1 = 4 * i + k from rfl,
    show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega]

/-- The linear form of a lane of a term, modulo `2 ^ 64`, of the lanes loaded through the pointers `ps`. -/
noncomputable def linTP (ps : List Reg) (t : T) : Nat → Option LF :=
  T.rec (motive := fun _ => Nat → Option LF) (fun _ _ => none) (fun a b c d k => some [(0, pick4 a b c d k)])
    (fun b d k => bif Nat.beq d 0 then (bif Nat.blt (ps.idxOf b) ps.length then some [(kL (ps.idxOf b) k, 1)] else none) else none)
    (fun _ _ a b k => lf2 (a k) (b k) LF.add)
    (fun _ _ a b k => lf2 (a k) (b k) fun x y => LF.add x (LF.smul (2 ^ 64 - 1) y))
    (fun _ n a k => lf1 (a k) (LF.smul (Nat.pow 2 n))) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ j0 j1 j2 j3 a k => if pick4 j0 j1 j2 j3 k = 0 then some [] else if pick4 j0 j1 j2 j3 k = 64 then a k else none)
    (fun _ _ m a b k => Bool.rec (a k) (b k) (m.testBit k)) (fun _ o a k => a (sel4 o k))
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ _ => none) t

theorem linTP_ok {ps : List Reg} (s : State) (t : T) : ∀ {k : Nat} {f : LF}, k < 4 → linTP ps t k = some f →
    R64 (t.eval s k) (ev (valL ps s) f) := by
  induction t with
  | reg r => intro k f _ h; cases h
  | lit a b c d =>
    intro k f hk h
    cases h
    have : ev (valL ps s) [(0, pick4 a b c d k)] = (pick4 a b c d k : Nat) := by simp only [ev, valL, ite_true]; omega
    rw [this]; exact R64.ofNat _
  | ld b d =>
    intro k f hk h
    replace h : (bif Nat.beq d 0 then (bif Nat.blt (ps.idxOf b) ps.length then some [(kL (ps.idxOf b) k, 1)] else none) else none) = some f := h
    cases hd : Nat.beq d 0 with
    | false => rw [hd] at h; cases h
    | true =>
      cases hb : Nat.blt (ps.idxOf b) ps.length with
      | false => rw [hd, hb] at h; cases h
      | true =>
        rw [hd, hb] at h
        obtain rfl := Option.some.inj h
        obtain rfl := Nat.beq_eq.mp hd
        have hi : ps.getD (ps.idxOf b) .rsi = b := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.blt_eq.mp hb), Option.getD_some]
          exact List.getElem_idxOf (Nat.blt_eq.mp hb)
        have e : ev (valL ps s) [(kL (ps.idxOf b) k, 1)] = valL ps s (kL (ps.idxOf b) k) := by simp only [ev]; omega
        rw [e, valL_kL ps s _ hk, hi]
        show R64 (s.mem.readW (s.gpr b + BitVec.ofNat 64 (0 + 8 * k)) 64) _
        rw [Nat.zero_add]
        exact R64.toInt _
  | add a b iha ihb =>
    intro k f hk h
    obtain ⟨x, y, hx, hy, rfl⟩ := lf2_some (show lf2 (linTP ps a k) (linTP ps b k) _ = _ from h)
    rw [ev_add]
    exact (iha hk hx).add (ihb hk hy)
  | sub a b iha ihb =>
    intro k f hk h
    obtain ⟨x, y, hx, hy, rfl⟩ := lf2_some (show lf2 (linTP ps a k) (linTP ps b k) _ = _ from h)
    rw [ev_add, ev_smul]
    refine r64_dvd ((iha hk hx).sub (ihb hk hy)) ?_
    generalize ev (valL ps s) x = u, ev (valL ps s) y = v
    exact dvd_eq (Int.dvd_mul_right (2 ^ 64) (-v)) (by omega)
  | shl a n ih =>
    intro k f hk h
    obtain ⟨x, hx, rfl⟩ := lf1_some (show lf1 (linTP ps a k) _ = _ from h)
    rw [ev_smul, Int.mul_comm]
    have := (ih hk hx).shl n
    rwa [two_pow_cast] at this
  | mask a j0 j1 j2 j3 ih =>
    intro k f hk h
    have h : (if pick4 j0 j1 j2 j3 k = 0 then some [] else if pick4 j0 j1 j2 j3 k = 64 then linTP ps a k else none) = some f := h
    show R64 (a.eval s k &&& BitVec.ofNat 64 (2 ^ pick4 j0 j1 j2 j3 k - 1)) _
    split at h
    · rename_i hj
      cases h
      rw [hj]
      rw [show BitVec.ofNat 64 (2 ^ 0 - 1) = 0#64 from rfl, BitVec.and_zero]; rfl
    · split at h
      case isFalse => cases h
      rename_i hj
      rw [hj]
      have := (ih hk h).mask (j := 64) (by decide)
      rwa [ite_eq_left (Nat.le_refl 64)] at this
  | blend a b m iha ihb =>
    intro k f hk h
    have h : (Bool.rec (linTP ps a k) (linTP ps b k) (m.testBit k) : Option LF) = some f := h
    show R64 (if m.testBit k then b.eval s k else a.eval s k) _
    cases hb : m.testBit k with
    | false => rw [hb] at h; exact iha hk h
    | true => rw [hb] at h; exact ihb hk h
  | perm a o ih =>
    intro k f hk h
    exact ih (sel4_lt o k) h
  | _ => intro k f _ h; cases h

/-- A term of a lane of a sum: lane `j` of input `i`, `c` times, subtracted if `s`. -/
structure LTm where
  i : Nat
  j : Nat
  c : Nat
  s : Bool
  deriving Repr, DecidableEq

/-- The value of a lane's terms, from the inputs' lanes `g i j`. -/
def evS (g : Nat → Nat → Int) : List LTm → Int
  | [] => 0
  | t :: l => bif t.s then evS g l - t.c * g t.i t.j else evS g l + t.c * g t.i t.j

/-- The negated form of a lane's terms. -/
noncomputable def negS (l : List LTm) : LF :=
  List.rec (motive := fun _ => LF) [] (fun t _ ih => LF.add [(kL t.i t.j, bif t.s then t.c else Nat.mul (2 ^ 64 - 1) t.c)] ih) l

theorem negS_ok (ps : List Reg) (s : State) : ∀ {l : List LTm}, (∀ t ∈ l, t.j < 4) →
    (2 ^ 64 : Int) ∣ ev (valL ps s) (negS l) + evS (fun i j => valL ps s (kL i j)) l
  | [], _ => Int.dvd_zero _
  | t :: l, h => by
    have ih := negS_ok ps s fun t ht => h t (List.mem_cons_of_mem _ ht)
    have e : negS (t :: l) = LF.add [(kL t.i t.j, bif t.s then t.c else (2 ^ 64 - 1) * t.c)] (negS l) := rfl
    rw [e, ev_add]
    simp only [ev, evS]
    generalize valL ps s (kL t.i t.j) = v at *
    cases t.s with
    | true => exact dvd_eq ih (by simp only [Bool.cond_true]; omega)
    | false =>
      refine dvd_eq (Int.dvd_add ih (Int.dvd_mul_right (2 ^ 64) (t.c * v))) ?_
      simp only [Bool.cond_false]
      rw [Int.natCast_mul, Int.mul_assoc]
      generalize (t.c : Int) * v = q
      omega

/-- Whether lane `k` of a term is the lane's terms `l`. -/
noncomputable def laneOk (ps : List Reg) (v : T) (l : List LTm) (k : Nat) : Bool :=
  Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negS l))) (linTP ps v k)

/-- Whether lanes are of the four lanes. -/
noncomputable def lanesLt (spec : List (List LTm)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun l _ ih => bif List.rec (motive := fun _ => Bool) true (fun t _ ih' => bif Nat.blt t.j 4 then ih' else false) l then ih else false) spec

/-- The check of one pass: after the code `is`, register `r` holds the lanes `spec` of the lanes loaded through the pointers `ps`. -/
noncomputable def iterChk (P : Par) (ps : List Reg) (r : Nat) (spec : List (List LTm)) (is : List Instr) : Option Unit :=
  VSym.runK P is fun t _ =>
    bif Nat.blt r 32 then (bif lanesLt spec then (bif allLt (fun k => t.get r fun v => laneOk ps v (spec.getD k []) k) 4 then some () else none) else none) else none

theorem lanesLt_ok : ∀ {spec : List (List LTm)}, lanesLt spec = true → ∀ k, ∀ t ∈ spec.getD k [], t.j < 4
  | [], _, k, t, ht => by simp at ht
  | l :: spec, h, k, t, ht => by
    obtain ⟨h1, h2⟩ := bif_true (show (bif List.rec (motive := fun _ => Bool) true (fun t _ ih' => bif Nat.blt t.j 4 then ih' else false) l then lanesLt spec else false) = true from h)
    cases k with
    | zero =>
      simp only [List.getD_cons_zero] at ht
      clear h2 h
      induction l with
      | nil => exact absurd ht List.not_mem_nil
      | cons u l ih =>
        obtain ⟨a, b⟩ := bif_true h1
        rcases List.mem_cons.1 ht with rfl | ht
        · exact Nat.blt_eq.mp a
        · exact ih b ht
    | succ k => simp only [List.getD_cons_succ] at ht; exact lanesLt_ok h2 k t ht

theorem bif_some {a : Bool} {x : Option Unit} (h : (bif a then x else none) = some ()) : a = true ∧ x = some () := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

/-- One pass: the register stored holds the combinations of the lanes loaded. -/
theorem iter_ok {P : Par} {ps : List Reg} {r : Nat} {spec : List (List LTm)} {is : List Instr} {s₀ : State}
    (hc : Ctx P s₀) (e : iterChk P ps r spec is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧
      ∀ k < 4, R64 (qv s (vreg r) k) (evS (fun i j => valL ps s₀ (kL i j)) (spec.getD k [])) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runK_ok e
  refine WP.mono (srun_ok hc is (SRel.init P s₀) h1) fun s hs => ⟨⟨σ, hs⟩, fun k hk => ?_⟩
  obtain ⟨a1, h3⟩ := bif_some h3
  obtain ⟨a2, h3⟩ := bif_some h3
  obtain ⟨a3, -⟩ := bif_some h3
  have a3 : allLt (fun k => t.get r fun v => laneOk ps v (spec.getD k []) k) 4 = true := a3
  have hr : r < 32 := Nat.blt_eq.mp a1
  have c := allLt_ok a3 k hk
  rw [SymRun.Tree.get_eq 5 h2 (k := r) (by omega)] at c
  have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negS (spec.getD k [])))) (linTP ps (σ.reg r) k) : Bool) = true := c
  have hq : qv s (vreg r) k = (σ.reg r).eval s₀ k := by
    rw [hs.reg (vreg r) k hk, vi_vreg _ hr]
  rw [hq]
  cases hf : linTP ps (σ.reg r) k with
  | none => rw [hf] at c; cases c
  | some f =>
    rw [hf] at c
    have hu := linTP_ok s₀ _ hk hf
    have := allM_ok (v := valL ps s₀) c
    rw [ev_add] at this
    have ng := negS_ok ps s₀ (l := spec.getD k []) (lanesLt_ok a2 k)
    exact r64_dvd hu (dvd_eq (Int.dvd_sub (show (2 ^ 64 : Int) ∣ _ from this) ng) (by omega))

end VG.Proof.Fe48.X86_64
