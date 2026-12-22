module

public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset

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

/-- Whether the terms are of the four lanes of the `np` inputs. -/
noncomputable def lanesLt (np : Nat) (spec : List (List LTm)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun l _ ih => bif List.rec (motive := fun _ => Bool) true
    (fun t _ ih' => bif Nat.blt t.j 4 then (bif Nat.blt t.i np then ih' else false) else false) l then ih else false) spec

/-- The check of one pass: after the code `is`, register `r` holds the lanes `spec` of the lanes loaded through the pointers `ps`. -/
noncomputable def iterChk (P : Par) (ps : List Reg) (r : Nat) (spec : List (List LTm)) (is : List Instr) : Option Unit :=
  VSym.runK P is fun t _ =>
    bif Nat.blt r 32 then (bif lanesLt ps.length spec then (bif allLt (fun k => t.get r fun v => laneOk ps v (spec.getD k []) k) 4 then some () else none) else none) else none

theorem lanesLt_ok {np : Nat} : ∀ {spec : List (List LTm)}, lanesLt np spec = true → ∀ k, ∀ t ∈ spec.getD k [], t.j < 4 ∧ t.i < np
  | [], _, k, t, ht => by simp at ht
  | l :: spec, h, k, t, ht => by
    obtain ⟨h1, h2⟩ := bif_true (show (bif List.rec (motive := fun _ => Bool) true
      (fun t _ ih' => bif Nat.blt t.j 4 then (bif Nat.blt t.i np then ih' else false) else false) l then lanesLt np spec else false) = true from h)
    cases k with
    | zero =>
      simp only [List.getD_cons_zero] at ht
      clear h2 h
      induction l with
      | nil => exact absurd ht List.not_mem_nil
      | cons u l ih =>
        obtain ⟨a, b⟩ := bif_true h1
        obtain ⟨c, d⟩ := bif_true b
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨Nat.blt_eq.mp a, Nat.blt_eq.mp c⟩
        · exact ih d ht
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
    have ng := negS_ok ps s₀ (l := spec.getD k []) fun t ht => (lanesLt_ok a2 k t ht).1
    exact r64_dvd hu (dvd_eq (Int.dvd_sub (show (2 ^ 64 : Int) ∣ _ from this) ng) (by omega))

theorem iterChk_lanes {P : Par} {ps : List Reg} {r : Nat} {spec : List (List LTm)} {is : List Instr}
    (e : iterChk P ps r spec is = some ()) : r < 32 ∧ ∀ k, ∀ t ∈ spec.getD k [], t.j < 4 ∧ t.i < ps.length := by
  obtain ⟨σ, t, -, -, h3⟩ := VSym.runK_ok e
  obtain ⟨a1, h3⟩ := bif_some h3
  obtain ⟨a2, -⟩ := bif_some h3
  exact ⟨Nat.blt_eq.mp a1, lanesLt_ok a2⟩

theorem evS_congr {g g' : Nat → Nat → Int} : ∀ {l : List LTm}, (∀ t ∈ l, g t.i t.j = g' t.i t.j) → evS g l = evS g' l
  | [], _ => rfl
  | t :: l, h => by
    unfold evS
    rw [h t List.mem_cons_self, evS_congr fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-! ## The loop -/

/-- Each register `r += 32`. -/
def incs (l : List Reg) : List Instr := l.map fun r => .alu .add r (.imm (BitVec.ofNat 32 32))

/-- What advancing pointers leaves. -/
structure IncInv (s : State) (l : List Reg) (t : State) : Prop where
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  other : ∀ r, r ∉ l → t.gpr r = s.gpr r
  inc : ∀ r ∈ l, t.gpr r = s.gpr r + BitVec.ofNat 64 32

theorem imm32 : (BitVec.ofNat 32 32).signExtend 64 = BitVec.ofNat 64 32 := by decide

theorem incs_ok {s : State} : ∀ (l : List Reg), l.Nodup → WP isa (.block (incs l)) s (IncInv s l)
  | [], _ => WP.block_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | r :: l, hl => by
    have hr : r ∉ l := (List.nodup_cons.1 hl).1
    let s1 := (arithFlags s (s.gpr r + (BitVec.ofNat 32 32).signExtend 64) (2 ^ 64 ≤ (s.gpr r).toNat + ((BitVec.ofNat 32 32).signExtend 64).toNat)
      (addOverflow (s.gpr r) ((BitVec.ofNat 32 32).signExtend 64) (s.gpr r + (BitVec.ofNat 32 32).signExtend 64))).setReg r
      (s.gpr r + (BitVec.ofNat 32 32).signExtend 64)
    refine WP.block_cons_iff.2 ⟨s1, rfl, ?_⟩
    refine WP.mono (incs_ok (s := s1) l (List.nodup_cons.1 hl).2) fun t ht => ?_
    have g1 : ∀ x, s1.gpr x = if x = r then s.gpr r + BitVec.ofNat 64 32 else s.gpr x := by
      intro x
      simp only [s1, RegUpd.gpr_setReg, imm32]
      by_cases hx : x = r
      · simp [hx]
      · simp only [hx, ite_false]; rfl
    refine ⟨ht.mem, ht.rd, ht.wr, fun x hx => ?_, fun x hx => ?_⟩
    · rw [ht.other x fun h => hx (List.mem_cons_of_mem _ h), g1, ite_eq_right fun (h : x = r) => hx (h ▸ List.mem_cons_self)]
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [ht.other x hr, g1, ite_eq_left rfl]
      · rw [ht.inc x hx, g1, ite_eq_right fun (h : x = r) => hr (h ▸ hx)]

/-- One pass of the loop: the combination, its store, the pointers advanced, the count decreased. -/
def passCode (ps : List Reg) (o : Reg) (r : Nat) (is : List Instr) : List Instr :=
  is ++ stV o r 1 ++ incs (o :: ps) ++ [.alu .sub .rax (.imm (BitVec.ofNat 32 1))]

/-- The loop over the eight limbs (`rax` counts them down). -/
def loopCode (ps : List Reg) (o : Reg) (r : Nat) (is : List Instr) : Prog isa :=
  .loop (.block (passCode ps o r is)) .ne

/-- After `j` passes, from `s`: the pointers at limb `j` of their slots at `W + oi`, `W + oo`, the count `8 - j`, and the
first `j` limbs of the output the combinations of the inputs'. -/
structure LI (s : State) (ps : List Reg) (o : Reg) (W : Addr) (ois : List Nat) (oo : Nat) (spec : List (List LTm)) (j : Nat)
    (t : State) : Prop where
  gp : ∀ i < ps.length, t.gpr (ps.getD i .rsi) = W + BitVec.ofNat 64 (ois.getD i 0 + 32 * j)
  go : t.gpr o = W + BitVec.ofNat 64 (oo + 32 * j)
  ax : t.gpr .rax = BitVec.ofNat 64 (8 - j)
  zf : 0 < j → t.zf = some (decide (j = 8))
  oth : ∀ r, r ∉ ps → r ≠ o → r ≠ .rax → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  unch : VG.Proof.Weierstrass.Unch W [(oo, 32 * j)] s.mem t.mem
  out : ∀ j' < j, ∀ k < 4, R64 (t.mem.readW (W + BitVec.ofNat 64 (oo + 32 * j' + 8 * k)) 64)
    (evS (fun i jj => (s.mem.readW (W + BitVec.ofNat 64 (ois.getD i 0 + 32 * j' + 8 * jj)) 64).toInt) (spec.getD k []))

/-- What a pass needs of its parameters and its start. -/
structure LoopOk (P : Par) (s : State) (ps : List Reg) (o : Reg) (r : Nat) (W : Addr) (ois : List Nat) (oo : Nat)
    (spec : List (List LTm)) (is : List Instr) : Prop where
  chk : iterChk P ps r spec is = some ()
  win : P.win = 0
  zs : P.zs = []
  lim : ∀ b, P.lim b ≠ 0 → b ∈ ps ∧ P.lim b ≤ 32
  cbd : P.cb ≠ .rdi
  cbp : P.cb ∉ ps ∧ P.cb ≠ o ∧ P.cb ≠ .rax
  nd : ps.Nodup
  op : o ∉ ps ∧ o ≠ .rax
  ap : Reg.rax ∉ ps
  crd : ∀ d, d + 32 ≤ 8 * P.cst.length → InRegions (s.rd ++ s.wr) (s.gpr P.cb + BitVec.ofNat 64 d) 32
  cst : ∀ m, VG.Proof.Weierstrass.Unch W [(oo, 256)] s.mem m → ∀ i, i < P.cst.length →
    m.readW (s.gpr P.cb + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (P.cst.getD i 0)
  inp : ∀ i < ps.length, ∀ j < 8, InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 (ois.getD i 0 + 32 * j)) 32
  out : ∀ j < 8, InRegions s.wr (W + BitVec.ofNat 64 (oo + 32 * j)) 32
  osz : oo + 256 < 2 ^ 62
  isz : ∀ i < ps.length, ois.getD i 0 + 256 < 2 ^ 62
  alias : ∀ i < ps.length, ois.getD i 0 = oo ∨ ois.getD i 0 + 256 ≤ oo ∨ oo + 256 ≤ ois.getD i 0

theorem LoopOk.ctx {P : Par} {s : State} {ps : List Reg} {o : Reg} {r : Nat} {W : Addr} {ois : List Nat} {oo : Nat}
    {spec : List (List LTm)} {is : List Instr} (h : LoopOk P s ps o r W ois oo spec is) {j : Nat} (hj : j < 8) {t : State}
    (hI : LI s ps o W ois oo spec j t) : Ctx P t where
  win d hd := absurd hd (by rw [h.win]; omega)
  small := by rw [h.win]; decide
  rd b d _ _ hd := by
    have hl : P.lim b ≠ 0 := by omega
    obtain ⟨hb, hl'⟩ := h.lim b hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have d0 : d = 0 := by omega
    subst d0
    have e : ps.getD i .rsi = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [← e, hI.gp i hi, hI.rd, hI.wr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h.inp i hi j hj
  sep b d _ _ _ z hz := absurd hz (by rw [h.zs]; exact List.not_mem_nil)
  crd d hd := by
    rw [hI.rd, hI.wr, hI.oth _ h.cbp.1 h.cbp.2.1 h.cbp.2.2]; exact h.crd d hd
  csep d _ z hz := absurd hz (by rw [h.zs]; exact List.not_mem_nil)
  cst i hi := by
    rw [hI.oth _ h.cbp.1 h.cbp.2.1 h.cbp.2.2]
    refine h.cst t.mem (hI.unch.cover fun w hw => ?_) i hi
    rcases List.mem_singleton.1 hw with rfl
    exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, by dsimp only; omega⟩
  cb := h.cbd

theorem addr_add (W : Addr) (a b : Nat) : W + BitVec.ofNat 64 a + BitVec.ofNat 64 b = W + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem count_dec : ∀ j < 8, BitVec.ofNat 64 (8 - j) - (BitVec.ofNat 32 1).signExtend 64 = BitVec.ofNat 64 (8 - (j + 1)) := by decide
theorem count_zero : ∀ j < 8, (BitVec.ofNat 64 (8 - j) - (BitVec.ofNat 32 1).signExtend 64 == 0#64) = decide (j + 1 = 8) := by decide

/-- One pass. -/
theorem pass_ok {P : Par} {s : State} {ps : List Reg} {o : Reg} {r : Nat} {W : Addr} {ois : List Nat} {oo : Nat}
    {spec : List (List LTm)} {is : List Instr} (h : LoopOk P s ps o r W ois oo spec is) {j : Nat} (hj : j < 8) {t : State}
    (hI : LI s ps o W ois oo spec j t) : WP isa (.block (passCode ps o r is)) t (LI s ps o W ois oo spec (j + 1)) := by
  obtain ⟨hr, hsp⟩ := iterChk_lanes h.chk
  unfold passCode
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (iter_ok (h.ctx hj hI) h.chk) fun t1 ⟨⟨σ, hs⟩, hl⟩ => ?_
  have g1 : t1.gpr = t.gpr := hs.gpr
  have hst : σ.st = [] := by
    cases e : σ.st with
    | nil => rfl
    | cons x l => have := hs.lo x (by rw [e]; exact List.mem_cons_self); rw [h.zs] at this; cases this
  have m1 : t1.mem = t.mem := by rw [hs.mem, hst]; rfl
  have hgo : t1.gpr o = W + BitVec.ofNat 64 (oo + 32 * j) := by rw [g1]; exact hI.go
  refine WP.mono (stV_ok (b := r) hgo 1 (by have := h.osz; omega) (fun j' hj' => ?_)) fun t2 h2 => ?_
  · obtain rfl : j' = 0 := by omega
    rw [hs.wr, hI.wr, Nat.mul_zero, Nat.add_zero]; exact h.out j hj
  have e2 : t2.gpr = t1.gpr ∧ t2.rd = t1.rd ∧ t2.wr = t1.wr ∧ t2.zf = t1.zf := by rw [h2.eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine WP.mono (incs_ok (s := t2) (o :: ps) (List.nodup_cons.2 ⟨h.op.1, h.nd⟩)) fun t3 h3 => ?_
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩
  have g3 : ∀ x, x ∉ o :: ps → t3.gpr x = t.gpr x := fun x hx => by rw [h3.other x hx, e2.1, g1]
  have ax3 : t3.gpr .rax = BitVec.ofNat 64 (8 - j) := by
    rw [g3 _ (fun hm => by rcases List.mem_cons.1 hm with h' | h'; exact h.op.2 h'.symm; exact h.ap h'), hI.ax]
  have g4 : ∀ x, x ≠ .rax → (((arithFlags t3 (t3.gpr .rax - (BitVec.ofNat 32 1).signExtend 64) (decide ((t3.gpr .rax).toNat < ((BitVec.ofNat 32 1).signExtend 64).toNat))
      (subOverflow (t3.gpr .rax) ((BitVec.ofNat 32 1).signExtend 64) (t3.gpr .rax - (BitVec.ofNat 32 1).signExtend 64))).setReg .rax
      (t3.gpr .rax - (BitVec.ofNat 32 1).signExtend 64)).gpr x = t3.gpr x) := fun x hx => RegUpd.gpr_setReg_of_ne _ _ hx
  refine ⟨fun i hi => ?_, ?_, ?_, fun _ => ?_, fun x hx ho ha => ?_, ?_, ?_, ?_, fun j' hj' k hk => ?_⟩
  · have hmp : ps.getD i .rsi ∈ ps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
    rw [g4 _ (fun he => h.ap (he ▸ hmp)), h3.inc _ (List.mem_cons_of_mem _ hmp), e2.1, g1, hI.gp i hi, addr_add, Nat.mul_succ,
      Nat.add_assoc]
  · rw [g4 _ h.op.2, h3.inc _ List.mem_cons_self, e2.1, hgo, addr_add, Nat.mul_succ, Nat.add_assoc]
  · rw [RegUpd.gpr_setReg_self, ax3, count_dec j hj]
  · show some ((t3.gpr .rax - (BitVec.ofNat 32 1).signExtend 64) == 0#64) = _
    rw [ax3, count_zero j hj]
  · rw [g4 x ha, g3 x (fun hm => by rcases List.mem_cons.1 hm with h' | h'; exact ho h'; exact hx h'), hI.oth x hx ho ha]
  · show t3.rd = s.rd
    rw [h3.rd, e2.2.1, hs.rd, hI.rd]
  · show t3.wr = s.wr
    rw [h3.wr, e2.2.2.1, hs.wr, hI.wr]
  · show VG.Proof.Weierstrass.Unch W [(oo, 32 * (j + 1))] s.mem t3.mem
    rw [h3.mem]
    have u2 := h2.unch
    rw [m1] at u2
    refine (hI.unch.trans u2).cover fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩
    rcases List.mem_append.1 hw with hw | hw <;> rcases List.mem_singleton.1 hw with rfl <;> (dsimp only; omega)
  · show R64 (t3.mem.readW _ 64) _
    rw [h3.mem]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · rw [h2.keep _ (by have := h.osz; omega) (Or.inl (by omega)), m1]
      exact hI.out j' hj' k hk
    · have := h2.st 0 (by omega) k hk
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at this
      rw [this]
      have hl' := hl k hk
      rwa [evS_congr (g' := fun i jj => (s.mem.readW (W + BitVec.ofNat 64 (ois.getD i 0 + 32 * j' + 8 * jj)) 64).toInt) fun u hu => ?_] at hl'
      obtain ⟨huj, hui⟩ := hsp k u hu
      rw [valL_kL ps t _ huj, hI.gp u.i hui, addr_add]
      congr 1
      have ha := h.alias u.i hui
      have hz := h.isz u.i hui
      have hw : ∀ w ∈ [(oo, 32 * j')], ois.getD u.i 0 + 32 * j' + 8 * u.j + 8 ≤ w.1 ∨ w.1 + w.2 ≤ ois.getD u.i 0 + 32 * j' + 8 * u.j := by
        intro w hw; rcases List.mem_singleton.1 hw with rfl; dsimp only; omega
      exact hI.unch.word hw (by omega)

/-- The eight passes. -/
theorem loop_ok {P : Par} {s : State} {ps : List Reg} {o : Reg} {r : Nat} {W : Addr} {ois : List Nat} {oo : Nat}
    {spec : List (List LTm)} {is : List Instr} (h : LoopOk P s ps o r W ois oo spec is) {t : State}
    (hI : LI s ps o W ois oo spec 0 t) : WP isa (loopCode ps o r is) t (LI s ps o W ois oo spec 8) := by
  refine WP.loop (M := isa) (fun (m : Nat) (u : State) => ∃ j, m = 8 - j ∧ j < 8 ∧ LI s ps o W ois oo spec j u) ?_ 8 t
    ⟨0, rfl, by decide, hI⟩
  rintro m u ⟨j, hm, hj, hu⟩
  refine WP.mono (pass_ok h hj hu) fun u' h' => ?_
  have hz := h'.zf (Nat.succ_pos j)
  have ev : isa.eval .ne u' = some (!decide (j + 1 = 8)) := by
    show u'.zf.map (!·) = _
    rw [hz]; rfl
  by_cases e : j + 1 = 8
  · left
    rw [ev, e]
    exact ⟨rfl, e ▸ h'⟩
  · right
    rw [ev]
    exact ⟨by simp [e], 8 - (j + 1), by omega, j + 1, rfl, by omega, h'⟩

/-! ## The field elements of a sum -/

section
variable {m : Nat} [NeZero m]

/-- A lane's terms, of field elements `y i j`. -/
def evSF (y : Nat → Nat → Fin m) : List LTm → Fin m
  | [] => 0
  | t :: l => bif t.s then evSF y l - Fin.ofNat m t.c * y t.i t.j else evSF y l + Fin.ofNat m t.c * y t.i t.j

theorem evSF_ofI (g : Nat → Nat → Int) : ∀ l : List LTm, ofI m (evS g l) = evSF (fun i j => ofI m (g i j)) l
  | [] => by show ofI m ((0 : Nat) : Int) = 0; rw [ofI_natCast]; rfl
  | t :: l => by
    unfold evS evSF
    cases t.s with
    | false => show ofI m (evS g l + _) = _ + _; rw [ofI_add, ofI_mul, ofI_natCast, evSF_ofI g l]
    | true => show ofI m (evS g l - _) = _ - _; rw [ofI_sub, ofI_mul, ofI_natCast, evSF_ofI g l]

theorem evSF_congr {y y' : Nat → Nat → Fin m} : ∀ {l : List LTm}, (∀ t ∈ l, y t.i t.j = y' t.i t.j) → evSF y l = evSF y' l
  | [], _ => rfl
  | t :: l, h => by
    unfold evSF
    rw [h t List.mem_cons_self, evSF_congr fun t ht => h t (List.mem_cons_of_mem _ ht)]

end

theorem sumL_evS (g : Nat → Nat → Nat → Int) (l : List LTm) (W R : List Nat) :
    sumL W (fun r => evS (g r) l) R = evS (fun i j => sumL W (fun r => g r i j) R) l := by
  induction l with
  | nil =>
    simp only [evS]
    induction R generalizing W with
    | nil => rfl
    | cons r R ih => show 0 + 2 ^ wd W * sumL (wtl W) (fun _ => 0) R = 0; rw [ih, Int.mul_zero]; rfl
  | cons t l ih =>
    simp only [evS]
    cases t.s with
    | false => rw [← ih]; exact sumL_lin _ _ _ _ R
    | true =>
      rw [← ih]
      have := sumL_lin (fun r => evS (g r) l) (fun r => g r t.i t.j) (-(t.c : Int)) W R
      simp only [Int.neg_mul, ← Int.sub_eq_add_neg] at this
      exact this

/-- The bound of a lane's terms, in units of the inputs' bounds `U i` (the limbs are signed). -/
def evSB (U : Nat → Nat) : List LTm → Nat
  | [] => 0
  | t :: l => evSB U l + t.c * U t.i

theorem evS_bound {U : Nat → Nat} {g : Nat → Nat → Int} (D : Nat) : ∀ {l : List LTm},
    (∀ t ∈ l, -((U t.i * D : Nat) : Int) ≤ g t.i t.j ∧ g t.i t.j ≤ (U t.i * D : Nat)) →
    -((evSB U l * D : Nat) : Int) ≤ evS g l ∧ evS g l ≤ (evSB U l * D : Nat)
  | [], _ => by simp only [evS, evSB, Nat.zero_mul]; omega
  | t :: l, h => by
    obtain ⟨h1, h2⟩ := evS_bound (U := U) (g := g) D fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨h3, h4⟩ := h t List.mem_cons_self
    simp only [evS, evSB]
    generalize U t.i = u at *
    generalize g t.i t.j = v at *
    have p1 := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg t.c)
    have p2 := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg t.c)
    rw [Int.mul_neg] at p2
    have e : ((t.c * (u * D) : Nat) : Int) = (t.c : Int) * ((u * D : Nat) : Int) := by push_cast; rfl
    rw [← e] at p1 p2
    have e1 : (((evSB U l + t.c * u) * D : Nat) : Int) = ((evSB U l * D : Nat) : Int) + ((t.c * (u * D) : Nat) : Int) := by
      rw [Nat.add_mul, Nat.mul_assoc t.c u D, Int.natCast_add]
    rw [e1]
    generalize ((t.c * (u * D) : Nat) : Int) = q at p1 p2
    generalize (t.c : Int) * v = w at p1 p2
    cases t.s <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-- A slot's lane whose limbs are a lane's terms of field elements is that combination of them. -/
theorem hd_sum {m : Nat} [NeZero m] {al : Nat} {s₀ s : State} {pin : Nat → Nat} {pout k : Nat} {l : List LTm} {U : Nat → Nat}
    {y : Nat → Nat → Fin m} (hp : 32 ≤ pout) (hin : ∀ t ∈ l, Hd al 8 s₀ ⟨pin t.i, t.j, U t.i⟩ (y t.i t.j))
    (hr : ∀ j < 8, R64 (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (al + 32 * (pout + j - 32) + 8 * k)) 64)
      (evS (fun i jj => pl al s₀ (pin i + j) jj) l))
    (hb : evSB U l * un 8 < 2 ^ 63) : Hd al 8 s ⟨pout, k, evSB U l⟩ (evSF y l) := by
  have n0 : nn 8 = 0 := rfl
  have hv : ∀ j < 8, pl al s (pout + j) k = evS (fun i jj => pl al s₀ (pin i + j) jj) l ∧
      -((evSB U l * un 8 : Nat) : Int) ≤ pl al s (pout + j) k ∧ pl al s (pout + j) k ≤ (evSB U l * un 8 : Nat) := by
    intro j hj
    have b := evS_bound (U := U) (g := fun i jj => pl al s₀ (pin i + j) jj) (l := l) (un 8) fun t ht => by
      have := (hin t ht).bd j hj
      rw [n0, Nat.sub_zero] at this
      exact this
    have hu := hb
    have q : pl al s (pout + j) k = evS (fun i jj => pl al s₀ (pin i + j) jj) l := by
      rw [pl_slotA al s (show 32 ≤ pout + j by omega) k, show pout + j - 32 = pout + j - 32 from rfl]
      exact (hr j hj).int (by omega) (by omega)
    rw [q]; exact ⟨rfl, b⟩
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [n0, Nat.sub_zero]; exact (hv j hj).2
  · show ofI m (sumL (wds 8) (fun j => pl al s (pout + j) k) (List.range 8)) = _
    rw [sumL_congr fun j hj => (hv j (List.mem_range.1 hj)).1, sumL_evS, evSF_ofI]
    exact evSF_congr fun t ht => (hin t ht).val

end VG.Proof.Fe48.X86_64
