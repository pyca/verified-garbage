module

public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
public import VerifiedGarbage.Proof.Fe48.X86_64.Ssa
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset

-- separate module: the checker of linear blocks, generic over programs, which the kernel evaluates; built apart from the P-384 tree it serves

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
  if key = 0 then 1 else (s.mem.readW (s.gpr (ps.getD ((key - 1) / 4) .rbx) + BitVec.ofNat 64 (8 * ((key - 1) % 4))) 64).toInt

theorem valL_kL (ps : List Reg) (s : State) (i : Nat) {k : Nat} (hk : k < 4) :
    valL ps s (kL i k) = (s.mem.readW (s.gpr (ps.getD i .rbx) + BitVec.ofNat 64 (8 * k)) 64).toInt := by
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
        have hi : ps.getD (ps.idxOf b) .rbx = b := by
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
  gp : ∀ i < ps.length, t.gpr (ps.getD i .rbx) = W + BitVec.ofNat 64 (ois.getD i 0 + 32 * j)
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
    have e : ps.getD i .rbx = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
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
  · have hmp : ps.getD i .rbx ∈ ps := by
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

/-! ## A sum's call, in a program of slots -/

/-- A call of a sum: the input slots, the output slot, the register the pass stores, each lane's terms, a pass's code,
and bounds of the inputs. -/
structure SumC where
  ins : List Nat
  out : Nat
  r : Nat
  spec : List (List LTm)
  is : List Instr
  ub : List Nat

/-- The pointers to the inputs. -/
def sumPs : List Reg := [.rbx, .rdx, .rcx]

def SumC.pi (c : SumC) : List Reg := sumPs.take c.ins.length

def SumC.pts (al pS : Nat) (c : SumC) : List (Reg × Nat) :=
  (c.pi ++ [Reg.r8]).zip ((c.ins ++ [c.out]).map fun a => poff al (pS + 8 * a))

def SumC.code (al pS : Nat) (c : SumC) : Prog isa :=
  .seq (.block (ptrs (c.pts al pS))) (.seq (.block [.mov32 .rax (.imm (BitVec.ofNat 32 8))]) (loopCode c.pi .r8 c.r c.is))

/-- The parameters of a pass: the program's constants, and a limb through each pointer. -/
def iterPar (P : Par) (pi : List Reg) : Par := ⟨P.cb, P.cst, fun b => if b ∈ pi then 32 else 0, 0, [], P.al⟩

/-- The checks of a sum's call. -/
def SumOk (P : Par) (S : Nat) (U : List (Option (List Nat))) (c : SumC) : Prop :=
  iterChk (iterPar P c.pi) c.pi c.r c.spec c.is = some () ∧ c.ins.length ≤ 3 ∧ (∀ a ∈ c.ins, a < S) ∧
    c.out < U.length ∧ (∀ i < c.ins.length, SlotLe U (c.ins.getD i 0) (List.replicate 4 (c.ub.getD i 0))) ∧
    ∀ k < 4, evSB (fun i => c.ub.getD i 0) (c.spec.getD k []) * un 8 < 2 ^ 63

noncomputable instance (P : Par) (S : Nat) (U : List (Option (List Nat))) (c : SumC) : Decidable (SumOk P S U c) := by
  unfold SumOk; infer_instance

def SumC.slots (U : List (Option (List Nat))) (c : SumC) : List (Option (List Nat)) :=
  U.set c.out (some ((List.range 4).map fun k => evSB (fun i => c.ub.getD i 0) (c.spec.getD k [])))

def SumC.vals {m : Nat} [NeZero m] (x : Nat → Nat → Fin m) (c : SumC) : Nat → Nat → Fin m :=
  fun q k => if q = c.out then evSF (fun i jj => x (c.ins.getD i 0) jj) (c.spec.getD k []) else x q k

/-- The context after code that kept the pointers of the window and the constants, the regions, and the constants. -/
theorem ctx_of_cst {P : Par} {s t : State} (hlim : ∀ b, P.lim b = 0) (hc : Ctx P s) (hrdi : t.gpr .rdi = s.gpr .rdi)
    (hcb : t.gpr P.cb = s.gpr P.cb) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr)
    (hm : ∀ i < P.cst.length, t.mem.readW (s.gpr P.cb + BitVec.ofNat 64 (8 * i)) 64 = s.mem.readW (s.gpr P.cb + BitVec.ofNat 64 (8 * i)) 64)
    : Ctx P t where
  win d hd := by rw [hwr, hrdi]; exact hc.win d hd
  small := hc.small
  rd b d _ _ h := absurd h (by rw [hlim]; omega)
  sep b d _ _ h := absurd h (by rw [hlim]; omega)
  crd d hd := by rw [hrd, hwr, hcb]; exact hc.crd d hd
  csep d hd z hz := by rw [hcb, hrdi]; exact hc.csep d hd z hz
  cst i hi := by rw [hcb, hm i hi]; exact hc.cst i hi
  cb := hc.cb

theorem sumPs_take (n : Nat) (hn : n ≤ 3) : ((sumPs.take n) ++ [Reg.r8]).Nodup ∧ Reg.rdi ∉ (sumPs.take n) ++ [Reg.r8] ∧
    Reg.rax ∉ sumPs.take n ∧ Reg.r8 ∉ sumPs.take n ∧ (sumPs.take n).length = n ∧ ∀ r ∈ sumPs.take n, r ∈ sumPs := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> decide

theorem zip_key {α β : Type} : ∀ {ks : List α} {vs : List β}, ks.Nodup →
    ∀ e ∈ ks.zip vs, ∀ e' ∈ ks.zip vs, e'.1 = e.1 → e' = e
  | [], _, _, e, he, _, _, _ => by simp at he
  | _ :: _, [], _, e, he, _, _, _ => by simp at he
  | k :: ks, v :: vs, hn, e, he, e', he', h => by
    rw [List.zip_cons_cons] at he he'
    have hk := (List.nodup_cons.1 hn).1
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · rfl
    · have := (List.of_mem_zip he').1; simp only at h; rw [h] at this; exact absurd this hk
    · have := (List.of_mem_zip he).1; simp only at h; rw [← h] at this; exact absurd this hk
    · exact zip_key (List.nodup_cons.1 hn).2 e he e' he' h

theorem getD_mem_zip {α β : Type} {ks : List α} {vs : List β} {i : Nat} (hk : i < ks.length) (hv : i < vs.length)
    (dk : α) (dv : β) : (ks.getD i dk, vs.getD i dv) ∈ ks.zip vs := by
  have hz : i < (ks.zip vs).length := by rw [List.length_zip]; omega
  have := List.getElem_mem hz
  rw [List.getElem_zip] at this
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]

theorem getD_map_lt {α β : Type} (f : α → β) {l : List α} {i : Nat} (hi : i < l.length) (d : α) (d' : β) :
    (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]; rfl

/-- A slot's limbs, apart from the range a sum stored, are what they were. -/
theorem pl_unch {al : Nat} {s t : State} {oo p : Nat} (hp : 32 ≤ p) (hg : t.gpr .rdi = s.gpr .rdi)
    (hu : VG.Proof.Weierstrass.Unch (s.gpr .rdi) [(oo, 256)] s.mem t.mem)
    (hd : al + 32 * (p - 32) + 32 ≤ oo ∨ oo + 256 ≤ al + 32 * (p - 32)) (hw : al + 32 * (p - 32) + 32 < 2 ^ 62)
    {k : Nat} (hk : k < 4) : pl al t p k = pl al s p k := by
  rw [pl_slotA al t hp, pl_slotA al s hp, hg]
  congr 1
  refine Mem.readW_congr fun j hj => hu _ fun w hw => ?_
  rw [List.mem_singleton.1 hw]
  simp only [VG.Proof.Mont.ofs]
  rw [addr_add, Mem.sub_ofNat_toNat _ (by omega)]
  omega

/-- The constants, after code that stored only a sum's range apart from them. -/
theorem cst_unch {P : Par} {s : State} (hc : Ctx P s) {oo : Nat} (hoo : oo + 256 < 2 ^ 62)
    (hcs : ∀ i < P.cst.length, Mem.Sep (s.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8 (s.gpr .rdi + BitVec.ofNat 64 oo) (32 * 8))
    {m : Mem} (hu : VG.Proof.Weierstrass.Unch (s.gpr .rdi) [(oo, 256)] s.mem m) :
    ∀ i < P.cst.length, m.readW (s.gpr P.cb + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (P.cst.getD i 0) := by
  intro i hi
  rw [← hc.cst i hi]
  refine Mem.readW_congr fun j hj => hu _ fun w hw => ?_
  rw [List.mem_singleton.1 hw]
  have hs := hcs i hi (s.gpr P.cb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    (by rw [Mem.sub_ofNat_toNat _ (by omega)]; omega)
  rw [VG.Offset.lt_iff _ _ (by omega)] at hs
  simp only [VG.Proof.Mont.ofs]
  omega

theorem sumCall_ok {m : Nat} [NeZero m] {P : Par} {pS S : Nat} {zs : List (Nat × Nat)} (hS : SlotsOk P 8 pS S zs)
    (hlim : ∀ b, P.lim b = 0) {cl : List Reg} (hcl : ∀ r ∈ [Reg.rbx, .rdx, .rcx, .r8, .rax], r ∈ cl)
    (hrdi : Reg.rdi ∉ cl) (hcb : P.cb ∉ cl) {s₀ : State}
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o))) (32 * 8))
    {c : SumC} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State} (hc : SumOk P S U c) (hU : U.length ≤ S)
    (h : PInv P 8 pS cl s₀ t U x) :
    WP isa (c.code P.al pS) t fun t' => PInv P 8 pS cl s₀ t' (c.slots U) (c.vals x) := by
  obtain ⟨hchk, hlen4, hins, hcout, hbnd, hsb⟩ := hc
  obtain ⟨hnd, hrdi', hax, hr8, hl, hsub⟩ := sumPs_take c.ins.length hlen4
  have hout : c.out < S := by have := hcout; omega
  have hsm := hS.small; have hp := hS.p
  have hpo : ∀ e ∈ c.pts P.al pS, e.1 ≠ .rdi ∧ e.2 < 2 ^ 31 := by
    intro e he
    obtain ⟨h1, h2⟩ := List.of_mem_zip he
    obtain ⟨a, ha, he2⟩ := List.mem_map.1 h2
    refine ⟨fun h => hrdi' (h ▸ h1), ?_⟩
    rw [← he2]
    have haS : a < S := by
      rcases List.mem_append.1 ha with ha | ha
      · exact hins a ha
      · rw [List.mem_singleton.1 ha]; exact hout
    unfold poff; omega
  have hcl' : ∀ r ∈ c.pi, r ∈ cl := fun r hr => by
    have := hsub r hr; simp only [sumPs, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> exact hcl _ (by simp)
  have r8cl : Reg.r8 ∈ cl := hcl _ (by simp)
  have raxcl : Reg.rax ∈ cl := hcl _ (by simp)
  refine WP.seq (WP.mono (ptrs_ok _ hpo) fun t1 h1 => ?_)
  obtain ⟨W, hW⟩ : ∃ W, W = t.gpr .rdi := ⟨_, rfl⟩
  obtain ⟨oo, hoo⟩ : ∃ oo, oo = poff P.al (pS + 8 * c.out) := ⟨_, rfl⟩
  obtain ⟨ois, hois⟩ : ∃ ois, ois = c.ins.map fun a => poff P.al (pS + 8 * a) := ⟨_, rfl⟩
  have hpts : c.pts P.al pS = (c.pi ++ [Reg.r8]).zip (ois ++ [oo]) := by
    unfold SumC.pts; rw [List.map_append, hois, hoo]; rfl
  have hlen : (c.pi ++ [Reg.r8]).length = (ois ++ [oo]).length := by
    simp only [List.length_append, List.length_singleton, hois, List.length_map, SumC.pi, hl]
  have hpil : c.pi.length = c.ins.length := hl
  have hoisl : ois.length = c.ins.length := by rw [hois, List.length_map]
  have hoisg : ∀ i < c.ins.length, ois.getD i 0 = poff P.al (pS + 8 * c.ins.getD i 0) := fun i hi => by
    rw [hois, getD_map_lt _ hi 0]
  -- the state after the pointers and the count
  refine WP.seq (WP.block_cons_iff.2 ⟨t1.setReg32 .rax (BitVec.ofNat 32 8), rfl, WP.block_nil ?_⟩)
  have g2 : ∀ r, r ≠ .rax → (t1.setReg32 .rax (BitVec.ofNat 32 8)).gpr r = t1.gpr r := fun r hr => RegUpd.gpr_setReg_of_ne _ (s := t1) hr
  have m2 : (t1.setReg32 .rax (BitVec.ofNat 32 8)).mem = t.mem := h1.mem
  have rd2 : (t1.setReg32 .rax (BitVec.ofNat 32 8)).rd = t.rd := h1.rd
  have wr2 : (t1.setReg32 .rax (BitVec.ofNat 32 8)).wr = t.wr := h1.wr
  have hz : c.pts P.al pS = c.pi.zip ois ++ [(Reg.r8, oo)] := by
    rw [hpts, List.zip_append (by rw [hpil, hoisl])]; rfl
  have hkey : ∀ e ∈ c.pts P.al pS, ∀ e' ∈ c.pts P.al pS, e'.1 = e.1 → e' = e := by
    rw [hpts]; exact zip_key hnd
  have gP : ∀ i < c.ins.length, (t1.setReg32 .rax (BitVec.ofNat 32 8)).gpr (c.pi.getD i .rbx) = W + BitVec.ofNat 64 (ois.getD i 0) := by
    intro i hi
    have hm : (c.pi.getD i .rbx, ois.getD i 0) ∈ c.pts P.al pS := by
      rw [hz]; exact List.mem_append_left _ (getD_mem_zip (by omega) (by omega) _ _)
    have hne : c.pi.getD i .rbx ≠ .rax := fun e => hax (by
      rw [← e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _)
    rw [g2 _ hne, h1.set _ hm (hkey _ hm), hW]
  have gO : (t1.setReg32 .rax (BitVec.ofNat 32 8)).gpr .r8 = W + BitVec.ofNat 64 oo := by
    have hm : (Reg.r8, oo) ∈ c.pts P.al pS := by rw [hz]; exact List.mem_append_right _ (List.mem_singleton_self _)
    rw [g2 _ (by decide), h1.set _ hm (hkey _ hm), hW]
  have gK : ∀ r, r ∉ c.pi → r ≠ .r8 → r ≠ .rax → (t1.setReg32 .rax (BitVec.ofNat 32 8)).gpr r = t.gpr r := by
    intro r hp h8 ha
    rw [g2 _ ha]
    refine h1.other r fun e he => ?_
    rw [hz] at he
    rcases List.mem_append.1 he with he | he
    · exact fun e1 => hp (e1 ▸ (List.of_mem_zip he).1)
    · rw [List.mem_singleton.1 he]; exact Ne.symm h8
  have hctx := h.ctx
  have hcbS : P.cb ∉ c.pi := fun e => hcb (hcl' _ e)
  have hcb8 : P.cb ≠ .r8 := fun e => hcb (e ▸ r8cl)
  have hcbA : P.cb ≠ .rax := fun e => hcb (e ▸ raxcl)
  have grdi : t.gpr .rdi = s₀.gpr .rdi := h.gpr _ hrdi
  have gcb : t.gpr P.cb = s₀.gpr P.cb := h.gpr _ hcb
  have hofs : ∀ a < S, poff P.al (pS + 8 * a) + 256 ≤ P.win ∧ poff P.al (pS + 8 * a) + 256 < 2 ^ 20 := fun a ha => by
    have := hS.ofs ha; unfold poff at this ⊢; omega
  have hoisS : ∀ i < c.ins.length, c.ins.getD i 0 < S := fun i hi => hins _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem _)
  have hL : LoopOk (iterPar P c.pi) (t1.setReg32 .rax (BitVec.ofNat 32 8)) c.pi .r8 c.r W ois oo c.spec c.is := by
    refine ⟨hchk, rfl, rfl, fun b hb => ?_, hctx.cb, ⟨hcbS, hcb8, hcbA⟩, (List.nodup_append.1 hnd).1, ⟨hr8, by decide⟩, hax,
      fun d hd => ?_, fun mm hm i hi => ?_, fun i hi j hj => ?_, fun j hj => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [iterPar] at hb ⊢
      by_cases h : b ∈ c.pi
      · exact ⟨h, Nat.le_of_eq (ite_eq_left h)⟩
      · exact absurd (ite_eq_right h) hb
    · simp only [iterPar] at hd ⊢; rw [rd2, wr2, gK _ hcbS hcb8 hcbA]; exact hctx.crd d hd
    · simp only [iterPar] at hi ⊢; rw [gK _ hcbS hcb8 hcbA]
      refine cst_unch hctx (oo := oo) (by have := hofs _ hout; omega) (fun i hi => ?_) (m2 ▸ hW ▸ hm) i hi
      rw [gcb, grdi, hoo]; exact hcs _ hout i hi
    · rw [hpil] at hi
      obtain ⟨g, hg, h'⟩ := hctx.win (ois.getD i 0 + 32 * j) (by rw [hoisg i hi]; have := hofs _ (hoisS i hi); omega)
      exact ⟨g, List.mem_append_right _ (by rw [wr2]; exact hg), by rw [hW]; exact h'⟩
    · obtain ⟨g, hg, h'⟩ := hctx.win (oo + 32 * j) (by rw [hoo]; have := hofs _ hout; omega)
      exact ⟨g, by rw [wr2]; exact hg, by rw [hW]; exact h'⟩
    · rw [hoo]; have := hofs _ hout; omega
    · rw [hpil] at hi; rw [hoisg i hi]; have := hofs _ (hoisS i hi); omega
    · rw [hpil] at hi; rw [hoisg i hi, hoo]
      have := hoisS i hi
      rcases Nat.lt_trichotomy (c.ins.getD i 0) c.out with e | e | e
      · right; left; unfold poff; omega
      · left; rw [e]
      · right; right; unfold poff; omega
  have hI : LI (t1.setReg32 .rax (BitVec.ofNat 32 8)) c.pi .r8 W ois oo c.spec 0 (t1.setReg32 .rax (BitVec.ofNat 32 8)) :=
    ⟨fun i hi => by rw [Nat.mul_zero, Nat.add_zero]; exact gP i (hpil ▸ hi), by rw [Nat.mul_zero, Nat.add_zero]; exact gO,
      by simp only [State.setReg32]; rw [RegUpd.gpr_setReg_self]; decide, fun h => absurd h (Nat.lt_irrefl 0), fun _ _ _ _ => rfl, rfl, rfl, fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine WP.mono (loop_ok hL hI) fun t' hI' => ?_
  have hrdiS : Reg.rdi ∉ c.pi := fun e => hrdi' (List.mem_append_left _ e)
  have gK' : ∀ r, r ∉ c.pi → r ≠ .r8 → r ≠ .rax → t'.gpr r = t.gpr r := fun r a b d =>
    (hI'.oth r a b d).trans (gK r a b d)
  have grdi' : t'.gpr .rdi = W := by rw [gK' _ hrdiS (by decide) (by decide), hW]
  have hun : VG.Proof.Weierstrass.Unch (t.gpr .rdi) [(oo, 256)] t.mem t'.mem := by
    have := hI'.unch; rw [m2, hW] at this; exact this
  have hctx' : Ctx P t' := ctx_of_cst hlim hctx (by rw [grdi', hW]) (gK' _ hcbS hcb8 hcbA) (hI'.rd.trans rd2)
    (hI'.wr.trans wr2) (fun i hi => (cst_unch hctx (oo := oo) (by have := hofs _ hout; omega)
      (fun i hi => by rw [gcb, grdi, hoo]; exact hcs _ hout i hi) hun i hi).trans (hctx.cst i hi).symm)
  refine ⟨hctx', fun r hr => ?_, hI'.rd.trans (rd2.trans h.rd), hI'.wr.trans (wr2.trans h.wr), ⟨fun i us hi k hk => ?_⟩⟩
  · exact (gK' r (fun e => hr (hcl' _ e)) (fun e => hr (e ▸ r8cl)) (fun e => hr (e ▸ raxcl))).trans (h.gpr r hr)
  have hlanes := (iterChk_lanes hchk).2
  unfold SumC.slots at hi
  rw [List.getElem?_set] at hi
  unfold SumC.vals
  by_cases e : c.out = i
  · subst e
    rw [ite_eq_left rfl, ite_eq_left hcout] at hi
    cases hi
    rw [ite_eq_left rfl]
    have hu : ((List.range 4).map fun k => evSB (fun i => c.ub.getD i 0) (c.spec.getD k [])).getD k 0 =
        evSB (fun i => c.ub.getD i 0) (c.spec.getD k []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
    rw [hu]
    refine hd_sum (s₀ := t) (pin := fun i => pS + 8 * c.ins.getD i 0) (U := fun i => c.ub.getD i 0)
      (y := fun i jj => x (c.ins.getD i 0) jj) (by omega) (fun tm htm => ?_) (fun j hj => ?_) (hsb k hk)
    · obtain ⟨hj4, hil⟩ := hlanes k tm htm
      rw [hpil] at hil
      obtain ⟨ua, hua, hle⟩ := (hbnd tm.i hil).ex
      refine Hd.mono ?_ (h.sl.hd _ ua hua tm.j hj4)
      have := hle tm.j hj4
      rwa [List.getD_eq_getElem?_getD (l := List.replicate _ _), List.getElem?_replicate, ite_eq_left hj4, Option.getD_some] at this
    · have ho := hI'.out j hj k hk
      rw [m2] at ho
      rw [grdi', show P.al + 32 * (pS + 8 * c.out + j - 32) + 8 * k = oo + 32 * j + 8 * k by rw [hoo]; unfold poff; omega]
      refine (evS_congr fun tm htm => ?_) ▸ ho
      obtain ⟨-, hil⟩ := hlanes k tm htm
      rw [hpil] at hil
      rw [pl_slotA _ _ (by omega), hoisg _ hil, ← hW]
      unfold poff; congr 4; omega
  · rw [ite_eq_right e] at hi
    rw [ite_eq_right (Ne.symm e)]
    have hil : i < S := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
    refine Hd.congr (a := ⟨pS + 8 * i, k, us.getD k 0⟩) (a' := ⟨pS + 8 * i, k, us.getD k 0⟩) rfl (fun j hj => ?_)
      (h.sl.hd i us hi k hk)
    refine pl_unch (p := pS + 8 * i + j) (by omega) (by rw [grdi', hW]) hun ?_ (by have := hofs _ hil; unfold poff at this; omega) hk
    rw [hoo]; unfold poff
    rcases Nat.lt_or_gt_of_ne e with e | e <;> [right; left] <;> omega

/-! ## Programs of routines and sums -/

/-- The bound of a product's factors' limbs, and the routines of a product and a square of slots. -/
def prodB : Nat := 41
def rmulR : List RS := [.ld 0 0 [prodB, prodB, prodB, prodB], .ld 1 8 [prodB, prodB, prodB, prodB], .run [.mul] one4, .st 2 0 0]
def rsqrR : List RS := [.ld 0 0 [prodB, prodB, prodB, prodB], .run [.sqr] one4, .st 1 0 0]

/-- A step of a program: the product of slots `a` and `b` into `o`, the square of `a` into `o`, or a sum. -/
inductive PStep where
  | mul (a b o : Nat)
  | sqr (a o : Nat)
  | sum (c : SumC)

/-- A product's call, with its pointers in `sumPs`. -/
def PStep.call : PStep → Call
  | .mul a b o => ⟨rmulR, [a, b, o]⟩
  | .sqr a o => ⟨rsqrR, [a, o]⟩
  | .sum _ => ⟨[], []⟩

def PStep.code (al pS : Nat) (sq ml : List Instr) : PStep → Prog isa
  | .sum c => c.code al pS
  | c => c.call.code al 8 pS sumPs sq ml

def pCode (al pS : Nat) (sq ml : List Instr) : List PStep → Prog isa
  | [] => .block []
  | [c] => c.code al pS sq ml
  | c :: l => .seq (c.code al pS sq ml) (pCode al pS sq ml l)

def PStep.slots (U : List (Option (List Nat))) : PStep → List (Option (List Nat))
  | .sum c => c.slots U
  | c => rsSlots c.call.as [] U c.call.rout

def PStep.vals {m : Nat} [NeZero m] (x : Nat → Nat → Fin m) : PStep → (Nat → Nat → Fin m)
  | .sum c => c.vals x
  | c => rsVals c.call.as [] x (fun _ => 0) c.call.rout

def PStep.ok (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) (U : List (Option (List Nat))) : PStep → Prop
  | .sum c => SumOk P S U c
  | c => RoutOk P 8 yb zs [] c.call.rout ∧ CallOk S c.call.as [] U c.call.rout ∧ c.call.as.length ≤ 3 ∧
      ∀ a ∈ c.call.as, a < S

def pSlots : List (Option (List Nat)) → List PStep → List (Option (List Nat))
  | U, [] => U
  | U, c :: l => pSlots (c.slots U) l

def pVals {m : Nat} [NeZero m] : (Nat → Nat → Fin m) → List PStep → (Nat → Nat → Fin m)
  | x, [] => x
  | x, c :: l => pVals (c.vals x) l

def POk (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) : List (Option (List Nat)) → List PStep → Prop
  | _, [] => True
  | U, c :: l => c.ok P yb S zs U ∧ POk P yb S zs (c.slots U) l

noncomputable instance RS.Ok.dec (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) (KR : List Ent) (r : RS) :
    Decidable (r.Ok P n yb zs KR) := by
  cases r <;> dsimp only [RS.Ok] <;> infer_instance

noncomputable instance RoutOk.dec (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) :
    ∀ (KR : List Ent) (l : List RS), Decidable (RoutOk P n yb zs KR l)
  | _, [] => isTrue trivial
  | KR, r :: l => by unfold RoutOk; haveI := RoutOk.dec P n yb zs (r.ents KR) l; infer_instance

instance RS.CallOk.dec (S : Nat) (as : List Nat) (U : List (Option (List Nat))) (r : RS) :
    Decidable (r.CallOk S as U) := by
  cases r <;> dsimp only [RS.CallOk] <;> infer_instance

instance CallOk.dec (S : Nat) (as : List Nat) :
    ∀ (KR : List Ent) (U : List (Option (List Nat))) (l : List RS), Decidable (CallOk S as KR U l)
  | _, _, [] => isTrue trivial
  | KR, U, r :: l => by unfold CallOk; haveI := CallOk.dec S as (r.ents KR) (r.slots as KR U) l; infer_instance

noncomputable instance PStep.ok.dec (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) (U : List (Option (List Nat))) (c : PStep) :
    Decidable (c.ok P yb S zs U) := by
  cases c <;> dsimp only [PStep.ok] <;> infer_instance

noncomputable instance POk.dec (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) :
    ∀ (U : List (Option (List Nat))) (l : List PStep), Decidable (POk P yb S zs U l)
  | _, [] => isTrue trivial
  | U, c :: l => by unfold POk; haveI := POk.dec P yb S zs (c.slots U) l; infer_instance

/-- The registers a program writes: the pointers, the sums' output pointer and their count. -/
def pClob : List Reg := [.rbx, .rdx, .rcx, .r8, .rax, .r12]

theorem PStep.slots_len (U : List (Option (List Nat))) : ∀ c : PStep, (c.slots U).length = U.length
  | .mul .. => RS.slots_len'
  | .sqr .. => RS.slots_len'
  | .sum _ => List.length_set

section
variable {P : Par} {m : Nat} [NeZero m] {zs : List (Nat × Nat)} {pS S yb : Nat} {sq ml : List Instr}

theorem rtCall_ok (hP : Prods P m 8 yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs) (hS : SlotsOk P 8 pS S zs)
    (hlim : ∀ b, P.lim b = 0) (hcb : P.cb ∉ pClob) {s₀ : State}
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o))) (32 * 8))
    {c : Call} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State}
    (hc : RoutOk P 8 yb zs [] c.rout ∧ CallOk S c.as [] U c.rout ∧ c.as.length ≤ 3 ∧ ∀ a ∈ c.as, a < S)
    (hU : U.length ≤ S) (h : PInv P 8 pS pClob s₀ t U x) :
    WP isa (c.code P.al 8 pS sumPs sq ml) t fun t' =>
      PInv P 8 pS pClob s₀ t' (rsSlots c.as [] U c.rout) (rsVals c.as [] x (fun _ => 0) c.rout) := by
  obtain ⟨hr, hcc, hl, ha⟩ := hc
  have grdi : t.gpr .rdi = s₀.gpr .rdi := h.gpr _ (by decide)
  have gcb : t.gpr P.cb = s₀.gpr P.cb := h.gpr _ hcb
  have hsub : ∀ r, r ∈ sumPs → r ∈ pClob := fun r hr => by
    simp only [sumPs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide
  have h0 : PInv P 8 pS sumPs t t U x := ⟨h.ctx, fun _ _ => rfl, rfl, rfl, h.sl⟩
  refine WP.mono (call_ok hP hal hz hS hlim (by decide) (by decide) (fun e => hcb (hsub _ e))
    (by rw [grdi, gcb]; exact hcs) hr hcc (by simpa [sumPs] using hl) ha hU h0) fun t' h' => ?_
  refine ⟨h'.ctx, fun r hr => ?_, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.sl⟩
  rw [h'.gpr r (fun e => hr (hsub _ e))]
  exact h.gpr r hr

theorem pprog_ok (hP : Prods P m 8 yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs) (hS : SlotsOk P 8 pS S zs)
    (hlim : ∀ b, P.lim b = 0) (hcb : P.cb ∉ pClob) {s₀ : State}
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o))) (32 * 8)) :
    ∀ (l : List PStep) {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State},
    POk P yb S zs U l → U.length ≤ S → PInv P 8 pS pClob s₀ t U x →
    WP isa (pCode P.al pS sq ml l) t fun t' => PInv P 8 pS pClob s₀ t' (pSlots U l) (pVals x l) := by
  have step : ∀ (c : PStep) {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State},
      c.ok P yb S zs U → U.length ≤ S → PInv P 8 pS pClob s₀ t U x →
      WP isa (c.code P.al pS sq ml) t fun t' => PInv P 8 pS pClob s₀ t' (c.slots U) (c.vals x) := by
    intro c U x t hc hU h
    cases c with
    | mul => exact rtCall_ok hP hal hz hS hlim hcb hcs hc hU h
    | sqr => exact rtCall_ok hP hal hz hS hlim hcb hcs hc hU h
    | sum c => exact sumCall_ok hS hlim (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) hcb hcs hc hU h
  intro l
  induction l with
  | nil => intro U x t _ _ h; exact WP.block_nil h
  | cons c l ih =>
    intro U x t hp hU h
    cases l with
    | nil => exact step c hp.1 hU h
    | cons c' l' =>
      exact WP.seq (WP.mono (step c hp.1 hU h) fun _ h' => ih hp.2 (by rw [PStep.slots_len]; exact hU) h')

end

/-! ## The values of a program, as nodes -/

section
variable {m : Nat} [NeZero m]

theorem vals_mul (x : Nat → Nat → Fin m) (a b o q : Nat) {k : Nat} (hk : k < 4) :
    (PStep.mul a b o).vals x q k = if q = o then x a k * x b k else x q k := by
  simp [PStep.vals, PStep.call, rmulR, rsVals, RS.vals, RS.ents, entV, seqX, Blk.val, ml4, hk,
    Nat.not_lt.2 (Nat.le_add_right 4 k)]

theorem vals_sqr (x : Nat → Nat → Fin m) (a o q : Nat) {k : Nat} (hk : k < 4) :
    (PStep.sqr a o).vals x q k = if q = o then x a k * x a k else x q k := by
  simp [PStep.vals, PStep.call, rsqrR, rsVals, RS.vals, seqX, Blk.val, sq4, hk]

end

/-- The node of lane `k` of slot `q`. -/
def slab (L : List (List Nat)) (q k : Nat) : Nat := (L.getD q []).getD k 0

/-- Slot `q` is labelled. -/
def lab4 (L : List (List Nat)) (q : Nat) : Bool := (L.getD q []).length == 4

/-- The labelled slots hold their nodes' values. -/
def LabS {m : Nat} [NeZero m] (V : Nat → Fin m) (L : List (List Nat)) (x : Nat → Nat → Fin m) : Prop :=
  ∀ q, lab4 L q = true → ∀ k < 4, x q k = V (slab L q k)

/-- A sum's term, over the lanes of its inputs one after another. -/
def toTm (t : LTm) : Tm := ⟨4 * t.i + t.j, t.c, t.s⟩

/-- The labels of the lanes of a sum's inputs, one after another. -/
def inLab (L : List (List Nat)) (ins : List Nat) : List Nat :=
  (List.range (4 * ins.length)).map fun n => slab L (ins.getD (n / 4) 0) (n % 4)

def PStep.out : PStep → Nat
  | .mul _ _ o => o
  | .sqr _ o => o
  | .sum c => c.out

/-- A step's output has the labels `r`, from those `L` before. -/
def PStep.labOk (ns : List Nd) (L : List (List Nat)) (r : List Nat) : PStep → Bool
  | .mul a b o => lab4 L a && lab4 L b && o < L.length && r.length == 4 &&
      (List.range 4).all fun k => isMul ns (r.getD k 0) (slab L a k) (slab L b k)
  | .sqr a o => lab4 L a && o < L.length && r.length == 4 && (List.range 4).all fun k => isMul ns (r.getD k 0) (slab L a k) (slab L a k)
  | .sum c => c.ins.all (lab4 L) && c.out < L.length && r.length == 4 && (c.spec.all fun l => l.all fun t => t.j < 4) &&
      (List.range 4).all fun k => linOk ns (inLab L c.ins) (r.getD k 0) ((c.spec.getD k []).map toTm)

/-- The labels after a step. -/
def setLab (L : List (List Nat)) (o : Nat) (r : List Nat) : List (List Nat) := L.set o r

def PLabOk (ns : List Nd) : List (List Nat) → List PStep → List (List Nat) → Bool
  | _, [], _ => true
  | L, c :: l, r :: rs => c.labOk ns L r && PLabOk ns (setLab L c.out r) l rs
  | _, _ :: _, [] => false

def pLab : List (List Nat) → List PStep → List (List Nat) → List (List Nat)
  | L, c :: l, r :: rs => pLab (setLab L c.out r) l rs
  | L, _, _ => L

theorem getD_set_lab {L : List (List Nat)} {o : Nat} {r : List Nat} (ho : o < L.length) (q : Nat) :
    (setLab L o r).getD q [] = if q = o then r else L.getD q [] := by
  unfold setLab
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases e : q = o
  · subst e; rw [ite_eq_left rfl, ite_eq_left ho, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (Ne.symm e), ite_eq_right e]

theorem slab_set {L : List (List Nat)} {o : Nat} {r : List Nat} (ho : o < L.length) (q k : Nat) :
    slab (setLab L o r) q k = if q = o then r.getD k 0 else slab L q k := by
  unfold slab; rw [getD_set_lab ho]; split <;> rfl

theorem lab4_set {L : List (List Nat)} {o : Nat} {r : List Nat} (ho : o < L.length) (q : Nat) :
    lab4 (setLab L o r) q = if q = o then (r.length == 4) else lab4 L q := by
  unfold lab4; rw [getD_set_lab ho]; split <;> rfl

section
variable {m : Nat} [NeZero m]

theorem evSF_toTm (y : Nat → Nat → Fin m) (ins : List Nat) (x : Nat → Fin m)
    (hx : ∀ i j, j < 4 → x (4 * i + j) = y i j) :
    ∀ l : List LTm, (l.all fun t => t.j < 4) = true → evSF y l = evF x (l.map toTm)
  | [], _ => rfl
  | t :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evSF, List.map_cons, evF, toTm, evSF_toTm y ins x hx l h.2, hx _ _ h.1]

theorem step_lab (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) {L : List (List Nat)} {x : Nat → Nat → Fin m}
    (hx : LabS (nodeV env ns) L x) {r : List Nat} {c : PStep} (h : c.labOk ns L r = true) :
    LabS (nodeV env ns) (setLab L c.out r) (c.vals x) := by
  intro q hq k hk
  cases c with
  | mul a b o =>
    simp only [PStep.labOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, hb'⟩, ho⟩, -⟩, hm⟩ := h
    simp only [PStep.out] at hq ⊢
    rw [lab4_set ho] at hq
    rw [vals_mul _ _ _ _ _ hk, slab_set ho]
    split
    · rw [hx a ha k hk, hx b hb' k hk, isMul_val env hb (hm k hk)]
    · rw [ite_eq_right ‹_›] at hq; exact hx q hq k hk
  | sqr a o =>
    simp only [PStep.labOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, ho⟩, -⟩, hm⟩ := h
    simp only [PStep.out] at hq ⊢
    rw [lab4_set ho] at hq
    rw [vals_sqr _ _ _ _ hk, slab_set ho]
    split
    · rw [hx a ha k hk, isMul_val env hb (hm k hk)]
    · rw [ite_eq_right ‹_›] at hq; exact hx q hq k hk
  | sum c =>
    simp only [PStep.labOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hins, ho⟩, -⟩, hj⟩, hm⟩ := h
    simp only [PStep.out] at hq ⊢
    rw [lab4_set ho] at hq
    rw [slab_set ho]
    simp only [PStep.vals, SumC.vals]
    split
    · rename_i e
      have hjk : ((c.spec.getD k []).all fun t => t.j < 4) = true := by
        rw [List.getD_eq_getElem?_getD]
        cases e' : c.spec[k]? with
        | none => rfl
        | some l => rw [Option.getD_some, List.all_eq_true]; exact fun t ht => decide_eq_true (hj l (List.mem_of_getElem? e') t ht)
      have hgi : ∀ i < c.ins.length, lab4 L (c.ins.getD i 0) = true := fun i hi => hins _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi)
      rw [evSF_toTm _ c.ins (fun n => x (c.ins.getD (n / 4) 0) (n % 4)) (fun i j hj => by
        rw [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]) _ hjk]
      refine linOk_val env hb (fun n hn => ?_) (hm k hk)
      simp only [inLab, List.length_map, List.length_range] at hn
      rw [inLab, getD_map_lt _ (by rw [List.length_range]; exact hn) 0, List.getD_eq_getElem?_getD (l := List.range _),
        List.getElem?_range hn, Option.getD_some]
      exact hx _ (hgi _ (by omega)) _ (Nat.mod_lt _ (by decide))
    · rw [ite_eq_right ‹_›] at hq; exact hx q hq k hk


/-- After a program, the labelled slots hold their nodes' values. -/
theorem prog_lab (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) :
    ∀ (l : List PStep) {L : List (List Nat)} {rs : List (List Nat)} {x : Nat → Nat → Fin m},
    PLabOk ns L l rs = true → LabS (nodeV env ns) L x → LabS (nodeV env ns) (pLab L l rs) (pVals x l)
  | [], _, _, _, _, hx => by cases ‹List (List Nat)› <;> exact hx
  | c :: l, L, r :: rs, x, h, hx => by
    simp only [PLabOk, Bool.and_eq_true] at h
    exact prog_lab env hb l h.2 (step_lab env hb hx h.1)
  | _ :: _, _, [], _, h, _ => by simp [PLabOk] at h

end

end VG.Proof.Fe48.X86_64
