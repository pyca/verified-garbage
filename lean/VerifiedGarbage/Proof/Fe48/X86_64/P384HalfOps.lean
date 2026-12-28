module

public import VerifiedGarbage.Proof.Fe48.X86_64.HalfC
public import VerifiedGarbage.Proof.Fe48.X86_64.P384N
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Half
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HalfComb
public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset

/-!
# P-384 on eight lanes: the comb's steps on field elements
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.HalfC

/-!
## The constants and the products

The words that eight-lane code broadcasts, and the limbs of the multiple of the prime that it adds to differences, as a
half has them (`ctxZ`), and the products of `P384N.lean` with their slot after the program's own (`prodsZ`).
-/

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (ofs_off' readW_congr2)
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.HalfC
open VG.Proof.Fe48.X86_64.P384N (kwLitN)
open VG.Spec.P384 (p)

/-- A half's slots, with the multiple of the prime after them, and its constants. -/
def parZ : Par := ⟨.r10, kwLitN, fun _ => 0, 3104, [(0, 2848)], 0⟩

/-- The constants at `k`, `bw` the limbs of the multiple of the prime. -/
structure Cst (k : Addr) (bw : List Nat) (m : Mem) : Prop where
  kw : ∀ i < 34, m.readW (off k (8 * i)) 64 = BitVec.ofNat 64 (kwLitN.getD (4 * i) 0)
  kp : ∀ i < 4, m.readW (off k (272 + 8 * i)) 64 = BitVec.ofNat 64 (kwLitN.getD (136 + i) 0)
  kb : ∀ i < 8, m.readW (off k (304 + 8 * i)) 64 = BitVec.ofNat 64 (bw.getD i 0)

variable {base kb : Addr} {h : Nat} {bw : List Nat}

theorem unch_read {m m' : Mem} (hk : Apart base kb) (hu : Unch base [(1088, 5696)] m m') {o : Nat} (ho : o + 8 ≤ 368) :
    m'.readW (off kb o) 64 = m.readW (off kb o) 64 :=
  Mem.readW_congr fun i hi => hu _ fun w hw => by
    simp only [List.mem_singleton] at hw
    subst hw
    rw [off_add]
    exact .inr (hk _ (by omega))

theorem Cst.unch {m m' : Mem} (hk : Apart base kb) (hc : Cst kb bw m) (hu : Unch base [(1088, 5696)] m m') : Cst kb bw m' :=
  ⟨fun i hi => (unch_read hk hu (by omega)).trans (hc.kw i hi), fun i hi => (unch_read hk hu (by omega)).trans (hc.kp i hi),
    fun i hi => (unch_read hk hu (by omega)).trans (hc.kb i hi)⟩

theorem kw_rep : ∀ i < 136, kwLitN.getD i 0 = kwLitN.getD (4 * (i / 4)) 0 := by decide +kernel

theorem kw_len : kwLitN.length = 140 := by decide +kernel

theorem ctxZ {s : State} (hc : Cst kb bw s.mem) : Ctx parZ (zv base kb h s) := by
  have hl : 8 * parZ.cst.length = 1120 := by rw [show parZ.cst = kwLitN from rfl, kw_len]
  have g : (zv base kb h s).gpr .rdi = off base 1088 := rfl
  have g' : (zv base kb h s).gpr parZ.cb = off (off base 1088) 8192 := rfl
  refine ⟨fun d hd => ?_, by decide, fun b d _ _ hd => ?_, fun b d _ _ hd => ?_, fun d hd => ?_, fun d hd z hz => ?_, fun i hi => ?_, by decide⟩
  · exact ⟨_, List.mem_singleton_self _, Offset.contains_base _ hd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right d 32) hd) (by decide))⟩
  · exact absurd hd (by show ¬ (d + 32 ≤ 0); omega)
  · exact absurd hd (by show ¬ (d + 32 ≤ 0); omega)
  · rw [hl] at hd
    exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), Offset.contains_base _ hd (by omega)⟩
  · rw [hl] at hd
    simp only [parZ, List.mem_singleton] at hz
    subst hz
    rw [g, g']
    generalize off base 1088 = a
    have hd : d < 1120 := by omega
    unfold off
    rw [show (a + 8192#64 + BitVec.ofNat 64 d) = a + BitVec.ofNat 64 (8192 + d) from off_off _ 8192 d]
    exact VG.Offset.sep a (.inr (by show 0 + 2848 ≤ 8192 + d; omega)) (by omega) (by decide)
  · have hi : i < 140 := by rw [show parZ.cst = kwLitN from rfl, kw_len] at hi; exact hi
    rw [g', off_add (off base 1088)]
    show (zmem base kb h s.mem).readW _ 64 = BitVec.ofNat 64 (kwLitN.getD i 0)
    by_cases h' : i < 136
    · rw [kw_rep i h', ← hc.kw (i / 4) (by omega)]
      refine readW_congr2 fun j hj => ?_
      rw [off_add, off_add, zmem_off (by omega)]
      unfold za zk
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact congrArg (fun o => s.mem (off kb o)) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = 136 + j := ⟨i - 136, by omega⟩
      rw [← hc.kp j (by omega)]
      refine readW_congr2 fun j hj => ?_
      rw [off_add, off_add, zmem_off (by omega)]
      unfold za zk
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact congrArg (fun o => s.mem (off kb o)) (by omega)

/-! ## The products -/

section
open VG.Impl.Fe48.X86_64.P384N (mulNI sqrNI)
open VG.Proof.Fe48.X86_64.P384N (U fac_bd)

/-- The products' code in a half. -/
def mulV : List Instr := mulNI.flatMap viewI
def sqrV : List Instr := sqrNI.flatMap viewI

/-- The products' own slot. -/
def zP : List (Nat × Nat) := [(2816, 32)]

theorem mulV_chk : check { parZ with zs := zP } p (bd 16 0 (-2 ^ 63)) (bd 16 (2 ^ 52 - 1) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 8) (wds 8) (rg 0 8) (rg 8 8)) (wds 8) (rg 0 8) ivO (ivO + U) mulV = some () := by
  decide +kernel

theorem sqrV_chk : check { parZ with zs := zP } p (bd 8 0 (-2 ^ 63)) (bd 8 (2 ^ 51 - 1) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 8) (wds 8) (rg 0 8) (rg 0 8)) (wds 8) (rg 0 8) ivO (ivO + U) sqrV = some () := by
  decide +kernel

/-- `mulV` and `sqrV`: factors within `7 U` (a square's) or `14 U` (a product's) and not negative, and results in `[0, U]`. -/
theorem prodsZ : ProdsS parZ p 8 8 U 7 14 0 zP sqrV mulV := by
  have hm : 1 ≤ p := by unfold VG.Spec.P384.p; decide
  have hs : SubZ parZ.zs zP := by unfold SubZ; decide
  have hw : ∀ z ∈ zP, z.1 + z.2 < 2 ^ 62 := by decide
  have hcst : 4 ≤ kwLitN.length := by rw [kw_len]; decide
  refine ⟨hcst, fun {s₀} hc {K x} hA hH => ?_, fun {s₀} hc {K x} hA hH => ?_⟩
  · have hc' := hc.zs hs hw
    have hX (k : Nat) (hk : k < 4) := fac_bd (o := 0) (B := 2 ^ 51 - 1) hA hH hk (by rw [ite_eq_left hk]) (by unfold U; omega)
    have w1 : Within 8 0 (2 ^ 51 - 1) s₀ := fun r hr k hk => by
      have := (hX k hk).1 r hr
      rw [Nat.zero_add, Nat.mod_eq_of_lt hk] at this
      exact this
    refine WP.mono (prod_ok (hc'.vs hcst (Vs.refl _ _)) w1 (by omega) (by unfold ivO; omega) (by unfold ivO U; omega) sqrV_chk)
      fun s ⟨v, h2⟩ => ?_
    refine ⟨v.mono hs, holds_prodS v hA hH fun k hk => (hdS_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (h2 k hk).2 j hj
      unfold ivO at this
      rw [Int.one_mul, Int.zero_mul]
      constructor <;> omega
    · have e := (hX k hk).2
      rw [Nat.mod_eq_of_lt hk] at e
      rw [(h2 k hk).1, e]
  · have hc' := hc.zs hs hw
    have hX (i : Nat) (hi : i < 8) := fac_bd (o := if i < 4 then 0 else 8) (B := 2 ^ 52 - 1) hA hH hi rfl (by unfold U; omega)
    have w1 : Within 16 0 (2 ^ 52 - 1) s₀ := fun r hr k hk => by
      by_cases h8 : r < 8
      · have := (hX k (by omega)).1 r h8
        rw [ite_eq_left hk, Nat.zero_add, Nat.mod_eq_of_lt hk] at this
        exact this
      · have := (hX (4 + k) (by omega)).1 (r - 8) (by omega)
        rw [ite_eq_right (by omega), show (4 + k) % 4 = k by omega, show 8 + (r - 8) = r by omega] at this
        exact this
    refine WP.mono (prod_ok (hc'.vs hcst (Vs.refl _ _)) w1 (by omega) (by unfold ivO; omega) (by unfold ivO U; omega) mulV_chk)
      fun s ⟨v, h2⟩ => ?_
    refine ⟨v.mono hs, holds_prodS v hA hH fun k hk => (hdS_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (h2 k hk).2 j hj
      unfold ivO at this
      rw [Int.one_mul, Int.zero_mul]
      constructor <;> omega
    · have e := (hX k (by omega)).2
      rw [ite_eq_left hk, Nat.mod_eq_of_lt hk] at e
      have e' := (hX (4 + k) (by omega)).2
      rw [ite_eq_right (by omega), show (4 + k) % 4 = k by omega] at e'
      rw [(h2 k hk).1, e, e']

def coreV (s : Bool) : List Instr := if s then sqrV else mulV

theorem coreFlat : ∀ s e, flatP e (Impl.Fe48.X86_64.P384Half.core s) = some (coreV s, e) := by
  intro s e
  cases s
  · show flatP e (.call _ (.block Impl.Fe48.X86_64.P384Half.mulZ)) = some (mulV, e)
    kernel_rfl
  · show flatP e (.call _ (.block Impl.Fe48.X86_64.P384Half.sqrZ)) = some (sqrV, e)
    kernel_rfl

end

end VG.Proof.Fe48.X86_64.HalfC

namespace VG.Proof.Fe48.X86_64.P384Half

/-!
## The comb's steps

What each step (`Op`) of `P384HalfComb.lean`'s comb does to the elements in the slots (`Op.eval`), and the check of all of them
(`ops_ok`): an element's limbs stay small enough for the products.
-/

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.HalfC
open VG.Impl.Fe48.X86_64.HalfC
open VG.Impl.Fe48.X86_64.P384Half
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)
open VG.Proof.Fe48.X86_64.P384N (U)
open VG.Proof.Fe48.X86_64.Wide (ofs_off' readW_congr2 wr_unch)
open VG.Proof.Fe48.X86_64.Halves (hs)

/-! ## What the steps compute -/

/-- The place of slot `s`, and of the multiple of the prime. -/
def pS (s : Nat) : Nat := 32 + 8 * s
def pB : Nat := 121

/-- Four combinations, one a lane. -/
def quad (f : Nat → List (Nat × Nat × Int)) : List (List (Nat × Nat × Int)) := [f 0, f 1, f 2, f 3]

/-- Lane `k`'s value of a sum, and with more terms. -/
def lane (t : Tm8) (k : Nat) : Nat × Nat × Int := (pS t.s, t.p / 4 ^ k % 4, t.c)
def addT (k : Nat) : List Tm8 → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [], a => a
  | t :: l, a => addT k l (if t.m.testBit k then lane t k :: (if t.rep then [] else a) else a)

def sumL (o : Sum8) (k : Nat) : List (Nat × Nat × Int) :=
  match o.bias, o.ts with
  | true, l => addT k l [(pB, k, 1)]
  | false, t :: l => addT k l [lane t k]
  | false, [] => []

/-- What each part of a step's code computes. -/
def specs : Op → List Sp
  | .sel _ _ | .swap _ _ | .lin _ => []
  | .st o => [[(pS o, quad fun k => [(0, k, 1)])]]
  | .pair a u => [[(pS a, quad fun k => [(0, k, 1), (pS a, k, -1), (pB, k, 1)]), (pS u, quad fun k => [(pS a, k, 1), (0, k, 1)])]]
  | .rise a l => [[(0, quad fun k => [(0, k, 1), (pS a, k, -1), (pB, k, 1)]), (8, quad fun k => [(pS l, k, 1)]),
      (pS a, quad fun k => [(pS a, k, 1), (0, k, 1)])], [], [(pS l, quad fun k => [(0, k, 1)])]]
  | .chord s w n q => [[(0, quad fun k => [(pS n, k, 1)]), (8, quad fun k => [(pS q, k, 1)])], [],
      [(0, quad fun k => [(pS s, k, 1)]), (pS n, quad fun k => [(0, k, 1)])], [],
      [(0, quad fun k => [(pS s, k, 1)]), (8, quad fun k => [(0, k, 2), (pS w, k, -3), (pB, k, 1)]),
        (pS w, quad fun k => [(0, k, 1), (pS w, k, -1)])], [], [(pS n, quad fun k => [(pS n, k, 1), (0, k, 1)])]]
  | .mul a b o => [[(0, quad fun k => [(pS a, k, 1)]), (8, quad fun k => [(pS b, k, 1)])], [], [(pS o, quad fun k => [(0, k, 1)])]]
  | .sqr a o => [[(0, quad fun k => [(pS a, k, 1)])], [], [(pS o, quad fun k => [(0, k, 1)])]]

/-- The parts of a function with what they compute. -/
def withSp : List Impl.Fe48.X86_64.P384Half.Part → List Sp → List PC
  | .code is :: ps, sp :: l => .code sp (.block is) :: withSp ps l
  | .core s :: ps, _ :: l => .core s :: withSp ps l
  | _, _ => []

def funP (f : Fun8) (l : List Sp) : List PC := .ptrs (.block (leas f.ls)) :: withSp f.ps l

/-- A step's parts. -/
def pcsOf : Op → List PC
  | .sel _ _ | .swap _ _ => []
  | .st o => funP (stF o) (specs (.st o))
  | .pair a u => funP (pairF a u) (specs (.pair a u))
  | .rise a l => funP (riseF a l) (specs (.rise a l))
  | .chord s w n q => funP (chordF s w n q) (specs (.chord s w n q))
  | .mul a b o => funP (mulF a b o) (specs (.mul a b o))
  | .sqr a o => funP (sqrF a o) (specs (.sqr a o))
  | .lin l => [.code (l.map fun o => (pS o.d, quad (sumL o))) (linC l)]

/-- The elements at the places in the lanes. -/
abbrev Env8 := Nat → Nat → Fin p

/-- A step, `V a i` the coordinate `a` of the lanes' leaf `i`. -/
def evalOp {m : Nat} [NeZero m] (V : Nat → Nat → Nat → Fin m) : Op → (Nat → Nat → Fin m) → Nat → Nat → Fin m
  | .sel a i, E => fun b l => if b = 0 then V a i l else E b l
  | .swap a o, E => fun b l => if b = pS o then E (pS a) ((l + 4) % 8) else E b l
  | op, E => pcsE (pcsOf op) E

/-! ## The check -/

/-- What is checked. -/
def set8 : Set8 p U where
  P := parZ
  km := masks
  n := 8
  Ys := 7
  Y := 14
  Yl := 0
  X := 64
  zs := zP
  C := fun kb m => Cst kb (biasN p) m
  core := core
  cv := coreV
  prods := prodsZ
  flat := coreFlat
  hX := by decide
  hal := by decide
  ctx := fun _ _ _ _ h => ctxZ h
  keep := fun k h h' => h.unch k h'

/-- The elements in the slots. -/
def inMem (K : List EntS) : List EntS := K.filter fun e => Nat.ble 32 e.b && Nat.ble e.b 121 && Nat.blt e.k 4 && (Nat.beq (e.b % 8) 0 || Nat.beq e.b 121)

/-- A coordinate of four leaves in the registers. -/
def sel4 (a : Nat) : List EntS := (List.range 4).map fun k => ⟨0, k, if a = 0 then 1 else 2, 0⟩

/-- What a swap leaves. -/
def swapK (a o : Nat) (K : List EntS) : List EntS :=
  ((inMem K).filter fun e => e.b == pS a).map (fun e => { e with b := pS o }) ++ (inMem K).filter fun e => !(e.b == pS o)

noncomputable def okOp (op : Op) (k : List EntS → Bool) (K : List EntS) : Bool :=
  Impl.Fe48.X86_64.P384Half.Op.rec (motive := fun _ => List EntS → Bool) (fun a i K => bif Nat.ble a 1 && Nat.ble i 7 then forceK (sel4 a ++ inMem K) k else false)
    (fun o K => pcsF set8 (pcsOf (Op.st o)) k [] K) (fun a u K => pcsF set8 (pcsOf (Op.pair a u)) k [] K)
    (fun a l K => pcsF set8 (pcsOf (Op.rise a l)) k [] K) (fun s w n q K => pcsF set8 (pcsOf (Op.chord s w n q)) k [] K)
    (fun a b o K => pcsF set8 (pcsOf (Op.mul a b o)) k [] K) (fun a o K => pcsF set8 (pcsOf (Op.sqr a o)) k [] K)
    (fun l K => pcsF set8 (pcsOf (Op.lin l)) k [] K) (fun a o K => bif Nat.ble a 10 && Nat.ble o 10 then forceK (swapK a o K) k else false) op K

noncomputable def opsF (l : List Op) (k : List EntS → Bool) : List EntS → Bool :=
  List.rec (motive := fun _ => List EntS → Bool) k (fun op _ ih => okOp op ih) l

/-- The multiple of the prime. -/
def K0 : List EntS := [⟨121, 0, 5, -3⟩, ⟨121, 1, 5, -3⟩, ⟨121, 2, 5, -3⟩, ⟨121, 3, 5, -3⟩]

/-! ## Soundness -/

variable {base kb : Addr}

/-- What a step keeps. -/
structure Keep (base : Addr) (s t : State) : Prop where
  keep : KeepRegs chg s t
  kreg : ∀ k, k ≠ .k0 → k ≠ .k7 → t.kreg k = s.kreg k
  mem : Unch base [(1088, 5696)] s.mem t.mem

theorem Keep.refl (s : State) : Keep base s s := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun _ _ _ => rfl, Unch.refl _ _ _⟩
theorem Keep.trans {s t u : State} (a : Keep base s t) (b : Keep base t u) : Keep base s u :=
  ⟨⟨fun r hr => (b.keep.gpr r hr).trans (a.keep.gpr r hr), b.keep.rd.trans a.keep.rd, b.keep.wr.trans a.keep.wr⟩,
    fun k h h' => (b.kreg k h h').trans (a.kreg k h h'), (a.mem.trans b.mem).mono (by simp)⟩
theorem Keep.of_fr {s t : State} (h : Fr base s t) : Keep base s t := ⟨h.keep, fun _ _ _ => by rw [h.kreg], h.mem⟩

/-- What the steps need. -/
abbrev R8 (base kb : Addr) (s : State) : Prop := Rdy set8.P set8.km (set8.C kb) base kb [] s

abbrev Rel8 (base kb : Addr) (K : List EntS) (E : Env8) (s : State) : Prop := Rel U set8.P set8.n base kb K E s

theorem km_ne : ∀ {l : List (KReg × Nat)} {k : KReg} {m : Nat}, (∀ q ∈ l, q.1 ≠ .k7) → kmOf l k = some m → k ≠ .k7
  | [], _, _, _, h => nomatch h
  | (k', m') :: l, k, m, hl, h => by
    unfold kmOf at h
    split at h
    · rename_i e; subst e; exact hl _ List.mem_cons_self
    · exact km_ne (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h

theorem R8.next {s t : State} (h : R8 base kb s) (k : Keep base s t) : R8 base kb t := by
  refine ⟨⟨⟨(k.keep.gpr _ (by decide)).trans h.at_.scr.rdi, k.keep.wr ▸ h.at_.scr.wr, h.at_.scr.nowrap⟩,
    (k.keep.gpr _ (by decide)).trans h.at_.r10, fun _ _ hi => by rw [k.keep.rd]; exact h.at_.krd _ _ hi, h.at_.kap, fun _ _ e => (nomatch e), fun q a b => by rw [k.kreg q a b]; exact h.at_.sym q a b⟩,
    set8.keep h.at_.kap h.cst k.mem, fun q i m hm => ?_⟩
  have := h.ks q i m hm
  show _ ∧ ∀ j < 4, (((t.kreg i) &&& 15).getLsbD j) = _
  rw [k.kreg _ this.1 (km_ne (by decide) hm)]; exact this

/-! ### Slots -/

/-- Bytes of a half's memory outside a slot. -/
theorem zmem_unch (hk : Apart base kb) {m m' : Mem} {o h : Nat} (hu : Unch base [(slot o, 512)] m m') (ho : o ≤ 10) (hh : h < 2) {d : Nat} (hd : d < 3104)
    (h' : d < 256 * o ∨ 256 * o + 256 ≤ d) : zmem base kb h m' (off (off base 1088) d) = zmem base kb h m (off (off base 1088) d) := by
  rw [zmem_off (by omega), zmem_off (by omega)]
  refine hu _ fun w hw => ?_
  simp only [List.mem_singleton] at hw
  subst hw
  unfold za
  split
  · rw [ofs_off' _ (by unfold hs; omega)]
    unfold slot WIN hs
    dsimp only
    omega
  · exact .inr (Nat.le_trans (by unfold slot WIN; dsimp only; omega) (hk _ (zk_lt (by omega))))

/-- A place that a change of a slot leaves. -/
theorem pl_unch8 (hq : Apart base kb) {s t : State} {o h : Nat} (hu : Unch base [(slot o, 512)] s.mem t.mem) (ho : o ≤ 10) (hh : h < 2) {b k j : Nat}
    (hb : 32 ≤ b) (hb' : b ≤ 121) (hk : k < 4) (hj : j < 8) (hd : b + 8 ≤ pS o ∨ pS o + 8 ≤ b) :
    pl 0 (zv base kb h t) (b + j) k = pl 0 (zv base kb h s) (b + j) k := by
  unfold pS at hd
  rw [pl_slotA 0 _ (by omega), pl_slotA 0 _ (by omega)]
  congr 1
  refine Mem.readW_congr fun i hi => ?_
  show zmem base kb h t.mem (off base 1088 + _ + _) = zmem base kb h s.mem (off base 1088 + _ + _)
  rw [VG.Offset.add_add]
  exact zmem_unch hq hu ho hh (by omega) (by omega)

/-- A word of a row of a slot, as its half has it. -/
theorem pl_row {s : State} {a h j k : Nat} (ha : a ≤ 10) (hj : j < 8) (hk : k < 4) : pl 0 (zv base kb h s) (pS a + j) k =
    (((s.mem.readW (off base (slot a + 64 * j + 32 * h)) 256).extractLsb' (64 * k) 64).toInt : Int) := by
  unfold pS slot WIN
  rw [pl_slotA 0 _ (by omega)]
  congr 1
  have := readW_extract (zmem base kb h s.mem) (off (off base 1088) (256 * a + 32 * j)) (w := 256) (k := 8 * k) (n := 8) (by omega)
  rw [zmem_slot (by omega) (by omega), ← Nat.mul_assoc, show 1088 + 2 * (256 * a + 32 * j) + 32 * h = 1088 + 512 * a + 64 * j + 32 * h by omega] at this
  rw [this]
  show (zmem base kb h s.mem).readW (off base 1088 + _) 64 = _
  simp only [off, VG.Offset.add_add, show 1088 + (0 + 32 * (32 + 8 * a + j - 32) + 8 * k) = 1088 + (256 * a + 32 * j) + 8 * k by omega]

theorem rel_iff {K : List EntS} {E : Env8} {s : State} :
    Rel8 base kb K E s ↔ ∀ h < 2, ∀ e ∈ K, HdS U 0 8 (zv base kb h s) e (E e.b (4 * h + e.k)) := by
  constructor
  · intro H h hh e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have := H h hh i hi
    unfold xOf at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    exact this
  · intro H h hh i hi
    unfold xOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact H h hh _ (List.getElem_mem hi)

theorem mem_inMem {K : List EntS} {e : EntS} (h : e ∈ inMem K) : e ∈ K ∧ 32 ≤ e.b ∧ e.b ≤ 121 ∧ e.k < 4 ∧ (e.b % 8 = 0 ∨ e.b = 121) := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, Nat.beq_eq] at h2
  exact ⟨h1, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

theorem hdS_congr {s t : State} {a e : EntS} {x : Fin p} (h : ∀ j < 8, pl 0 t (e.b + j) e.k = pl 0 s (a.b + j) a.k) (hh : a.hi = e.hi)
    (hl : a.lo = e.lo) (H : HdS U 0 8 s a x) : HdS U 0 8 t e x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h j hj, ← hh, ← hl]; exact H.bd j hj
  · rw [← H.val]; exact congrArg _ (sumL_congr fun j hj => h j (List.mem_range.1 hj))

/-! ### Swaps -/

theorem ld32 {t : State} (hc : Scr t base 6784) {r : Reg} {b d : Nat} (hr : t.gpr r = off base b) (hb : b + d + 32 ≤ 6784) (v : VReg) :
    exec (.evLoad v (at_ r d)) t = some (t.setVy v (t.mem.readW (off base (b + d)) 256)) := by
  show (State.load256 _ _).map _ = _
  have he : t.ea (at_ r d) = off base (b + d) := by rw [Fe48.X86_64.ea_at, hr, off_add]
  have : InRegions (t.rd ++ t.wr) (off base (b + d)) 32 := in_rd hc hb (by decide)
  rw [State.load256, he, ite_eq_left this]; rfl

theorem st32 {t : State} (hc : Scr t base 6784) {r : Reg} {b d : Nat} (hr : t.gpr r = off base b) (hb : b + d + 32 ≤ 6784) {v : VReg}
    {V : BitVec 256} (hv : t.vy v = V) : exec (.evStore (at_ r d) v) t = some (t.setMem (t.mem.writeW (off base (b + d)) V)) := by
  show State.store256 _ _ _ = _
  have he : t.ea (at_ r d) = off base (b + d) := by rw [Fe48.X86_64.ea_at, hr, off_add]
  have : InRegions t.wr (off base (b + d)) 32 := in_wr hc hb (by decide)
  rw [State.store256_eq, he, ite_eq_left this, hv]

theorem vy01 (t : State) (V0 V1 : BitVec 256) : ((t.setVy (vreg 0) V0).setVy (vreg 1) V1).vy (vreg 0) = V0 := by
  refine VG.Proof.X25519.X86_64.Ifma.eq_of_qword256 fun k _ => ?_
  have h1 := VG.Proof.Bignum.X86_64.Ifma.qv_setVy (t.setVy (vreg 0) V0) (vreg 1) (vreg 0) V1 k
  have h2 := VG.Proof.Bignum.X86_64.Ifma.qv_setVy t (vreg 0) (vreg 0) V0 k
  rw [ite_eq_right (by decide)] at h1
  rw [ite_eq_left rfl] at h2
  exact h1.trans h2

theorem vy_mem (u : State) (M : Mem) (r : VReg) : (u.setMem M).vy r = u.vy r := by cases r <;> rfl

/-- One row of a swap. -/
theorem swapR_ok {t : State} (hct : Scr t base 6784) {A O x : Nat} (r8 : t.gpr .r8 = off base A) (rdx : t.gpr .rdx = off base O)
    (hA : A + x + 64 ≤ 6784) (hO : O + x + 64 ≤ 6784) {Q : State → Prop}
    (hQ : ∀ u : State, u.gpr = t.gpr → u.rd = t.rd → u.wr = t.wr → u.kreg = t.kreg →
      u.mem = (t.mem.writeW (off base (O + x)) (t.mem.readW (off base (A + (x + 32))) 256)).writeW (off base (O + (x + 32)))
        (t.mem.readW (off base (A + x)) 256) → Q u) :
    WP isa (.block [.evLoad (vreg 0) (at_ .r8 x), .evLoad (vreg 1) (at_ .r8 (x + 32)), .evStore (at_ .rdx x) (vreg 1),
      .evStore (at_ .rdx (x + 32)) (vreg 0)]) t Q := by
  refine WP.block_cons_iff.2 ⟨_, ld32 hct r8 (by omega) _, ?_⟩
  generalize t.mem.readW (off base (A + x)) 256 = V0 at hQ ⊢
  have h1 : (t.setVy (vreg 0) V0).gpr = t.gpr ∧ (t.setVy (vreg 0) V0).rd = t.rd ∧ (t.setVy (vreg 0) V0).wr = t.wr ∧
    (t.setVy (vreg 0) V0).kreg = t.kreg ∧ (t.setVy (vreg 0) V0).mem = t.mem := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine WP.block_cons_iff.2 ⟨_, ld32 (t := t.setVy (vreg 0) V0) ⟨h1.1 ▸ hct.rdi, h1.2.2.1 ▸ hct.wr, hct.nowrap⟩ (h1.1 ▸ r8) (by omega) _, ?_⟩
  rw [h1.2.2.2.2]
  generalize t.mem.readW (off base (A + (x + 32))) 256 = V1 at hQ ⊢
  have u1 := vy_setVy (t.setVy (vreg 0) V0) (vreg 1) V1
  have u0 := vy01 t V0 V1
  have ug : ((t.setVy (vreg 0) V0).setVy (vreg 1) V1).gpr = t.gpr ∧ ((t.setVy (vreg 0) V0).setVy (vreg 1) V1).rd = t.rd ∧
      ((t.setVy (vreg 0) V0).setVy (vreg 1) V1).wr = t.wr ∧ ((t.setVy (vreg 0) V0).setVy (vreg 1) V1).kreg = t.kreg ∧
      ((t.setVy (vreg 0) V0).setVy (vreg 1) V1).mem = t.mem := ⟨rfl, rfl, rfl, rfl, rfl⟩
  generalize (t.setVy (vreg 0) V0).setVy (vreg 1) V1 = u at u0 u1 ug ⊢
  obtain ⟨g1, g2, g3, g4, g5⟩ := ug
  have c : Scr u base 6784 := ⟨g1 ▸ hct.rdi, g3 ▸ hct.wr, hct.nowrap⟩
  have d : u.gpr .rdx = off base O := by rw [g1]; exact rdx
  have x1 := st32 (b := O) (d := x) c d (by omega) u1
  rw [g5] at x1
  generalize t.mem.writeW (off base (O + x)) V1 = M at hQ x1
  have x2 := st32 (t := u.setMem M) (b := O) (d := x + 32) (r := .rdx) ⟨c.rdi, c.wr, c.nowrap⟩ d (by omega) (v := vreg 0) ((vy_mem u M _).trans u0)
  exact WP.block_cons_iff.2 ⟨_, x1, WP.block_cons_iff.2 ⟨_, x2, WP.block_nil (hQ _ g1 g2 g3 g4 rfl)⟩⟩

/-- After `n` rows of a swap from `s`. -/
structure SwI (base : Addr) (a o n : Nat) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  kreg : t.kreg = s.kreg
  mem : Unch base [(slot o, 512)] s.mem t.mem
  row : ∀ j < 8, ∀ h < 2, t.mem.readW (off base (slot o + 64 * j + 32 * h)) 256 =
    if j < n then s.mem.readW (off base (slot a + 64 * j + 32 * (1 - h))) 256 else s.mem.readW (off base (slot o + 64 * j + 32 * h)) 256

theorem swapB_ok {a o : Nat} (ha : a ≤ 10) (ho : o ≤ 10) {s : State} (hc : Scr s base 6784) (h8 : s.gpr .r8 = off base (slot a))
    (hd : s.gpr .rdx = off base (slot o)) : ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap fun j =>
      [.evLoad (vreg 0) (at_ .r8 (64 * j)), .evLoad (vreg 1) (at_ .r8 (64 * j + 32)),
        .evStore (at_ .rdx (64 * j)) (vreg 1), .evStore (at_ .rdx (64 * j + 32)) (vreg 0)])) s (SwI base a o n s)
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, Unch.refl _ _ _, fun j _ h _ => by rw [ite_eq_right (Nat.not_lt_zero _)]⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (swapB_ok ha ho hc h8 hd n (by omega)) fun t I => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hct : Scr t base 6784 := ⟨by rw [I.gpr]; exact hc.rdi, I.wr ▸ hc.wr, hc.nowrap⟩
    have src : ∀ h < 2, t.mem.readW (off base (slot a + 64 * n + 32 * h)) 256 = s.mem.readW (off base (slot a + 64 * n + 32 * h)) 256 := by
      intro h hh
      by_cases e : a = o
      · subst e; have := I.row n (by omega) h hh; rwa [ite_eq_right (Nat.lt_irrefl _)] at this
      · refine Mem.readW_congr fun i hi => I.mem _ fun w hw => ?_
        simp only [List.mem_singleton] at hw
        subst hw
        rw [off_add, ofs_off' _ (by unfold slot WIN; omega)]
        dsimp only [slot, WIN]; omega
    have r8 : t.gpr .r8 = off base (slot a) := by rw [I.gpr, h8]
    have rdx : t.gpr .rdx = off base (slot o) := by rw [I.gpr, hd]
    have e0 := src 0 (by decide)
    have e1 := src 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e0 e1
    refine swapR_ok hct r8 rdx (by unfold slot WIN; omega) (by unfold slot WIN; omega) fun u g1 g2 g3 g4 g5 => ?_
    rw [← Nat.add_assoc, ← Nat.add_assoc, e0, e1] at g5
    generalize hV0 : s.mem.readW (off base (slot a + 64 * n)) 256 = V0 at g5
    generalize hV1 : s.mem.readW (off base (slot a + 64 * n + 32)) 256 = V1 at g5
    refine ⟨g1.trans I.gpr, g2.trans I.rd, g3.trans I.wr, g4.trans I.kreg,
      g5 ▸ ((I.mem.trans (wr_unch (w := 256) (base := base) (d := slot o + 64 * n) _ _ (by unfold slot WIN; omega))).trans
        (wr_unch (w := 256) (base := base) (d := slot o + 64 * n + 32) _ _ (by unfold slot WIN; omega))).cover ?_, fun j hj h hh => ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_singleton] at hw
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rcases hw with (rfl | rfl) | rfl <;> dsimp only <;> omega
    · rw [g5]
      show ((t.mem.writeW (base + BitVec.ofNat 64 (slot o + 64 * n)) V1).writeW (base + BitVec.ofNat 64 (slot o + 64 * n + 32)) V0).readW
        (base + BitVec.ofNat 64 (slot o + 64 * j + 32 * h)) (8 * 32) = _
      have so : slot o < 6784 := by unfold slot WIN; omega
      by_cases e : j = n
      · subst e
        rw [ite_eq_left (Nat.lt_succ_self _)]
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
        · rw [readW_writeW_off _ _ _ (by omega) (by omega) (by omega)]
          exact (Mem.readW_writeW_self _ _ 32 V1 (by decide)).trans hV1.symm
        · exact (Mem.readW_writeW_self _ _ 32 V0 (by decide)).trans hV0.symm
      · rw [readW_writeW_off _ _ _ (by omega) (by omega) (by omega), readW_writeW_off _ _ _ (by omega) (by omega) (by omega)]
        refine (I.row j hj h hh).trans ?_
        by_cases hjn : j < n
        · rw [ite_eq_left hjn, ite_eq_left (by omega)]
        · rw [ite_eq_right hjn, ite_eq_right (by omega)]

theorem swap_ok {a o : Nat} (ha : a ≤ 10) (ho : o ≤ 10) {s : State} {K : List EntS} {E : Env8} (hs : R8 base kb s) (hR : Rel8 base kb K E s) :
    WP isa (swapC a o).inlineAll s fun t => Keep base s t ∧
      Rel8 base kb (swapK a o K) (fun b l => if b = pS o then E (pS a) ((l + 4) % 8) else E b l) t := by
  have hc := hs.at_.scr
  have g (r : Reg) (x y : BitVec 64) : ((s.setReg .r8 x).setReg .rdx y).gpr r = if r = .rdx then y else if r = .r8 then x else s.gpr r := rfl
  refine WP.seq (WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩)
  refine WP.mono (swapB_ok ha ho (s := (s.setReg .r8 (s.ea (at_ .rdi (slot a)))).setReg .rdx ((s.setReg .r8 _).ea (at_ .rdi (slot o))))
    ⟨hc.rdi, hc.wr, hc.nowrap⟩ ?_ ?_ 8 (Nat.le_refl _)) fun t I => ?_
  · exact (Fe48.X86_64.ea_at _ _ _).trans (by rw [hc.rdi])
  · exact (Fe48.X86_64.ea_at _ _ _).trans (by rw [show (s.setReg .r8 _).gpr .rdi = s.gpr .rdi from rfl, hc.rdi])
  refine ⟨⟨⟨fun r hr => ?_, I.rd, I.wr⟩, fun k _ _ => by rw [I.kreg]; rfl, I.mem.cover fun w hw => ?_⟩, rel_iff.2 fun h hh e he => ?_⟩
  · rw [I.gpr, g, ite_eq_right (fun e : r = _ => hr (by rw [e]; decide)), ite_eq_right (fun e : r = _ => hr (by rw [e]; decide))]
  · simp only [List.mem_singleton] at hw; subst hw
    exact ⟨_, List.mem_singleton_self _, by unfold slot WIN; dsimp only; omega⟩
  · have hR := rel_iff.1 hR
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      obtain ⟨h1, h2⟩ := List.mem_filter.1 he'
      have h2 : e'.b = pS a := by simpa only [beq_iff_eq] using h2
      obtain ⟨h3, -, -, h4, -⟩ := mem_inMem h1
      have := hR (1 - h) (by omega) e' h3
      rw [h2] at this
      show HdS U 0 8 (zv base kb h t) _ (if pS o = pS o then E (pS a) ((4 * h + e'.k + 4) % 8) else _)
      rw [ite_eq_left rfl, show (4 * h + e'.k + 4) % 8 = 4 * (1 - h) + e'.k by omega]
      refine hdS_congr (a := e') (fun j hj => ?_) rfl rfl this
      show pl 0 (zv base kb h t) (pS o + j) e'.k = _
      rw [h2, pl_row ho hj h4, pl_row ha hj h4, I.row j hj h hh, ite_eq_left hj]
      rfl
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 he
      have h2 : e.b ≠ pS o := by simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using h2
      obtain ⟨h3, h5, h6, h4, h7⟩ := mem_inMem h1
      show HdS U 0 8 (zv base kb h t) _ (if e.b = pS o then _ else E e.b (4 * h + e.k))
      rw [ite_eq_right h2]
      refine hdS_congr (fun j hj => ?_) rfl rfl (hR h hh e h3)
      refine (pl_unch8 hs.at_.kap I.mem ho hh h5 h6 h4 hj ?_)
      unfold pS at h2 ⊢; omega

/-! ### All the steps -/

/-- What is known where the check of a step and what follows holds. -/
def OpP (V : Nat → Nat → Nat → Fin p) (base kb : Addr) (op : Op) (k : List EntS → Bool) (E : Env8) (s : State) : Prop :=
  WP isa op.prog.inlineAll s fun t => ∃ K', k K' = true ∧ Keep base s t ∧ Rel8 base kb K' (evalOp V op E) t

/-- What the selections do. -/
def SelOk (V : Nat → Nat → Nat → Fin p) (base kb : Addr) (s₀ : State) : Prop :=
  ∀ a ≤ 1, ∀ i ≤ 7, ∀ s, Keep base s₀ s → WP isa (VG.Impl.Fe48.X86_64.P384.HalfSel.sel a i).inlineAll s fun t => Keep base s t ∧ t.mem = s.mem ∧
    ∀ h < 2, ∀ k < 4, HdS U 0 8 (zv base kb h t) ⟨0, k, if a = 0 then 1 else 2, 0⟩ (V a i (4 * h + k))

theorem pcs_op {op : Op} {k : List EntS → Bool} {K : List EntS} {E : Env8} {s : State} {V : Nat → Nat → Nat → Fin p}
    (h : pcsF set8 (pcsOf op) k [] K = true) (e : op.prog.inlineAll = (pcs set8 (pcsOf op)).inlineAll)
    (e' : evalOp V op E = pcsE (pcsOf op) E) (hs : R8 base kb s) (hR : Rel8 base kb K E s) : OpP V base kb op k E s := by
  unfold OpP
  rw [e, e']
  exact WP.mono (pcs_ok h hs hR) fun t ⟨K', a, b, _, d⟩ => ⟨K', a, .of_fr b, d⟩

theorem op_ok {V : Nat → Nat → Nat → Fin p} {s₀ s : State} (hV : SelOk V base kb s₀) {op : Op} {k : List EntS → Bool} {K : List EntS} {E : Env8}
    (h : okOp op k K = true) (h0 : Keep base s₀ s) (hs : R8 base kb s) (hR : Rel8 base kb K E s) : OpP V base kb op k E s := by
  cases op with
  | sel a i =>
    obtain ⟨h1, h2⟩ := bif_true (show (bif Nat.ble a 1 && Nat.ble i 7 then forceK (sel4 a ++ inMem K) k else false) = true from h)
    rw [forceK_eq] at h2
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    refine WP.mono (hV a h1.1 i h1.2 s h0) fun t ⟨a1, a2, a3⟩ => ⟨_, h2, a1, rel_iff.2 fun h hh e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      exact a3 h hh k (List.mem_range.1 hk)
    · obtain ⟨h3, h5, h6, h4, -⟩ := mem_inMem he
      show HdS U 0 8 (zv base kb h t) _ (if e.b = 0 then _ else E e.b (4 * h + e.k))
      rw [ite_eq_right (by omega)]
      refine hdS_congr (fun j hj => ?_) rfl rfl (rel_iff.1 hR h hh e h3)
      rw [pl_slotA 0 _ (by omega), pl_slotA 0 _ (by omega)]
      show (((zmem base kb h t.mem).readW _ _).toInt : Int) = ((zmem base kb h s.mem).readW _ _).toInt
      rw [a2]; rfl
  | swap a o =>
    obtain ⟨h1, h2⟩ := bif_true (show (bif Nat.ble a 10 && Nat.ble o 10 then forceK (swapK a o K) k else false) = true from h)
    rw [forceK_eq] at h2
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    exact WP.mono (swap_ok h1.1 h1.2 hs hR) fun t ⟨a1, a2⟩ => ⟨_, h2, a1, a2⟩
  | st o => exact pcs_op h rfl rfl hs hR
  | pair a u => exact pcs_op h rfl rfl hs hR
  | rise a l => exact pcs_op h rfl rfl hs hR
  | chord s w n q => exact pcs_op h rfl rfl hs hR
  | mul a b o => exact pcs_op h rfl rfl hs hR
  | sqr a o => exact pcs_op h rfl rfl hs hR
  | lin l => exact pcs_op h rfl rfl hs hR

def evalOps {m : Nat} [NeZero m] (V : Nat → Nat → Nat → Fin m) (l : List Op) (E : Nat → Nat → Fin m) : Nat → Nat → Fin m := l.foldl (fun E op => evalOp V op E) E

theorem ops_wp {V : Nat → Nat → Nat → Fin p} {s₀ : State} (hV : SelOk V base kb s₀) : ∀ {l : List Op} {k : List EntS → Bool} {K : List EntS}
    {E : Env8} {s : State}, opsF l k K = true → Keep base s₀ s → R8 base kb s → Rel8 base kb K E s →
    WP isa (opsC l).inlineAll s fun t => ∃ K', k K' = true ∧ Keep base s t ∧ Rel8 base kb K' (evalOps V l E) t
  | [], _, K, _, s, h, _, _, hR => WP.block_nil ⟨K, h, .refl s, hR⟩
  | [op], _, _, _, _, h, h0, hs, hR => op_ok hV (op := op) h h0 hs hR
  | op :: q :: l, k, K, E, s, h, h0, hs, hR => by
    refine WP.seq (WP.mono (op_ok hV (op := op) (k := opsF (q :: l) k) h h0 hs hR) fun t ⟨K', a, b, c⟩ => ?_)
    exact WP.mono (ops_wp hV a (h0.trans b) (hs.next b) c) fun u ⟨K'', a', b', c'⟩ => ⟨K'', a', b.trans b', c'⟩

end VG.Proof.Fe48.X86_64.P384Half
