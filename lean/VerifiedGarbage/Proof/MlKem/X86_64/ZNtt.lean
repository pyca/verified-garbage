module

public import VerifiedGarbage.Impl.MlKem.X86_64.Avx512
public import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Top
public import VerifiedGarbage.Proof.MlKem.NttLayer
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.MlKem.X86_64.Avx512
meta import VerifiedGarbage.Proof.Framework.Lit

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Z

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Z

/-! ## Words -/

/-- What a word is. -/
inductive E
  /-- Coefficient `i` after `st` layers, within `b q`. -/
  | v (b st i : Nat)
  /-- What layer `st` multiplies by its zeta (`NTT⁻¹`), or its product (`NTT`), of the pair whose second
  coefficient is `i`, within `b q`. -/
  | p (b st i : Nat)
  /-- Constant `k` times coefficient `i` after the seven layers, within `q`. -/
  | m (k i : Nat)
  /-- The canonical word of coefficient `i` of `NTT⁻¹`. -/
  | o (i : Nat)
  /-- A constant of the table. -/
  | c (x : Cst)
  /-- A word not followed. -/
  | junk
  deriving DecidableEq, Inhabited

/-- What the operations on words give. -/
structure Rules where
  add : E → E → E
  sub : E → E → E
  /-- The product by constant `k`. -/
  pr : E → Nat → E

/-- Coefficients `i` and `j` are a butterfly's of the layer with `len`. -/
def pair (len i j : Nat) : Bool := Nat.beq j (i + len) && Nat.blt (i % (2 * len)) len && Nat.blt j 256

def fwdR : Rules where
  add := fun
    | .v b st i, .p b' st' j =>
      bif Nat.beq st' st && pair (128 >>> st) i j && Nat.ble (b + b') 9 && Nat.blt st 7 then .v (b + b') (st + 1) i else .junk
    | _, _ => .junk
  sub := fun
    | .v b st i, .p b' st' j =>
      bif Nat.beq st' st && pair (128 >>> st) i j && Nat.ble (b + b') 9 && Nat.blt st 7 then .v (b + b') (st + 1) j else .junk
    | _, _ => .junk
  pr := fun
    | .v _ st j, k => bif Nat.beq st 7 then .m k j else
      bif Nat.beq k (2 ^ st + j >>> (8 - st)) && Nat.blt st 7 then .p 1 st j else .junk
    | _, _ => .junk

def invR : Rules where
  add := fun
    | .v b st i, .v b' st' j => bif Nat.beq st' st && Nat.ble (b + b') 9 && Nat.blt st 7 then
        (bif pair (2 <<< st) i j then .v (b + b') (st + 1) i else bif pair (2 <<< st) j i then .v (b + b') (st + 1) j else .junk)
      else .junk
    | _, _ => .junk
  sub := fun
    | .v b st j, .v b' st' i => bif Nat.beq st' st && pair (2 <<< st) i j && Nat.ble (b + b') 9 && Nat.blt st 7 then .p (b + b') st j
      else .junk
    | _, _ => .junk
  pr := fun
    | .p _ st j, k => bif pair (2 <<< st) (j - 2 <<< st) j && Nat.blt st 7 then
        (bif Nat.beq k (128 >>> st - 1 - j >>> (st + 2)) then .v 1 (st + 1) j else
          bif Nat.beq k 130 && Nat.beq st 6 then .m 129 j else .junk)
      else .junk
    | .v _ st j, k => bif Nat.beq k 128 then .v 1 st j else bif Nat.beq st 7 && Nat.beq k 129 then .m 129 j else .junk
    | _, _ => .junk

abbrev Y := List E

def Y.get (a : Y) (e : Nat) : E := a.getD e .junk

/-! ## Steps -/

/-- One or more instructions. -/
inductive M
  | row (d : XReg) (k : Nat)
  | mov (d a : XReg) | perm (d i b : XReg) | permw (d i a : XReg)
  | rol (d a : XReg) | and (d a m : XReg)
  | add (d a b : XReg) | sub (d a b : XReg)
  | mt (b t z zn : XReg) | cadd (x t : XReg)
  | st (k : Nat) (r : XReg)

/-- `q` is in `xmm15`, and ones in `xmm14` where words are made canonical. -/
def M.code (o : Reg) : M → List Instr
  | .row d k => [zrow d k]
  | .mov d a => [zmov d a]
  | .perm d i b => [.zop (.vpermt2d d i b)]
  | .permw d i a => [.zop (.vpermw d i a)]
  | .rol d a => [.zop (.vprold d a 16)]
  | .and d a m => [zb .vpandq d a m]
  | .add d a b => [zb .vpaddw d a b]
  | .sub d a b => [zb .vpsubw d a b]
  | .mt b t z zn => Z.mt b t z zn
  | .cadd x t => [zb .vpmulhw t x .xmm14, zb .vpandq t t .xmm15, zb .vpaddw x x t]
  | .st k r => [.vmovdqu32Store (at_ o (64 * k)) r]

/-- The registers of a step are ones the machine follows. -/
def M.ok : M → Bool
  | .row d _ | .mov d _ | .perm d _ _ | .permw d _ _ | .rol d _ | .and d _ _ | .add d _ _ | .sub d _ _ => d != .xmm15
  | .mt b t z _ => b != t && b != .xmm15 && z != t && t != .xmm15
  | .cadd x t => x != t && x != .xmm15 && t != .xmm15
  | .st _ _ => true

structure St where
  regs : List Y
  mem : List Y

def xi : XReg → Nat
  | .xmm0 => 0 | .xmm1 => 1 | .xmm2 => 2 | .xmm3 => 3
  | .xmm4 => 4 | .xmm5 => 5 | .xmm6 => 6 | .xmm7 => 7
  | .xmm8 => 8 | .xmm9 => 9 | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

def St.reg (σ : St) (r : XReg) : Y := σ.regs.getD (xi r) []

def St.set (σ : St) (d : XReg) (v : Y) : St := { σ with regs := σ.regs.set (xi d) v }

/-- The words of the doublewords that the indices choose of `a` and `b`. -/
def permL (a b : Y) : Y → Y
  | .c (.w i) :: .c (.w 0) :: l =>
    (bif Nat.blt i 16 then a.get (2 * i) else bif Nat.blt i 32 then b.get (2 * (i - 16)) else .junk) ::
      (bif Nat.blt i 16 then a.get (2 * i + 1) else bif Nat.blt i 32 then b.get (2 * (i - 16) + 1) else .junk) :: permL a b l
  | _ => []

def permwE (a : Y) : E → E
  | .c (.w i) => bif Nat.blt i 32 then a.get i else .junk
  | _ => .junk

def rolL : Y → Y
  | a :: b :: l => b :: a :: rolL l
  | _ => []

def andE (a : E) : E → E
  | .c (.w k) => bif Nat.beq k 65535 then a else bif Nat.beq k 0 then .c (.w 0) else .junk
  | _ => .junk

/-- The product with the constant whose words are `z` and `zn`. -/
def prE (R : Rules) (a : E) : E → E → E
  | .c (.z k), .c (.zn k') => bif Nat.beq k' k then R.pr a k else .junk
  | _, _ => .junk

def mtL (R : Rules) : Y → Y → Y → Y
  | a :: l, z :: zs, n :: ns => prE R a z n :: mtL R l zs ns
  | _, _, _ => []

def caddE : E → E
  | .m 129 i => .o i
  | _ => .junk

/-- `a` is ones. -/
def isOnes : Nat → Y → Bool
  | 0, _ => true
  | n + 1, .c (.w 1) :: l => isOnes n l
  | _, _ => false

def St.step (R : Rules) (σ : St) : M → Option St
  | .row d k => bif Nat.blt k 85 then some (σ.set d ((rows.getD k []).map .c)) else none
  | .mov d a => some (σ.set d (σ.reg a))
  | .perm d i b => some (σ.set d (permL (σ.reg d) (σ.reg b) (σ.reg i)))
  | .permw d i a => some (σ.set d ((σ.reg i).map (permwE (σ.reg a))))
  | .rol d a => some (σ.set d (rolL (σ.reg a)))
  | .and d a m => some (σ.set d ((σ.reg a).zipWith andE (σ.reg m)))
  | .add d a b => some (σ.set d ((σ.reg a).zipWith R.add (σ.reg b)))
  | .sub d a b => some (σ.set d ((σ.reg a).zipWith R.sub (σ.reg b)))
  | .mt b t z zn => some ((σ.set t []).set b (mtL R (σ.reg b) (σ.reg z) (σ.reg zn)))
  | .cadd x t => bif isOnes 32 (σ.reg .xmm14) then some ((σ.set t []).set x ((σ.reg x).map caddE)) else none
  | .st k r => bif Nat.blt k 16 then some { σ with mem := σ.mem.set k (σ.reg r) } else none

def St.run (R : Rules) (σ : St) : List M → Option St
  | [] => some σ
  | i :: is => (σ.step R i).bind fun σ' => σ'.run R is

/-! ## The transforms, as `Impl` renames their registers -/

abbrev P := Regs → List M × Regs

def mpieces (m : Regs) : List P → List M × Regs
  | [] => ([], m)
  | f :: fs => ((f m).1 ++ (mpieces (f m).2 fs).1, (mpieces (f m).2 fs).2)

def mkeep (c : List M) (m : Regs) : List M × Regs := (c, m)
def mperm (x y t : XReg) : List M := [.mov t x, .perm t .xmm14 y, .perm x .xmm13 y]
def mzz (k : Nat) : P := mkeep [.row .xmm11 k, .row .xmm12 (k + 1)]
def mix (k : Nat) : P := mkeep [.row .xmm13 k, .row .xmm14 (k + 1)]
def mbf (i j : Nat) (m : Regs) : List M × Regs :=
  ([.mt (m.at j) (m.at 8) .xmm11 .xmm12, .sub (m.at 8) (m.at i) (m.at j), .add (m.at i) (m.at i) (m.at j)],
    (m.set j (m.at 8)).set 8 (m.at j))
def mgs (i j : Nat) (m : Regs) : List M × Regs :=
  ([.sub (m.at 8) (m.at j) (m.at i), .add (m.at i) (m.at i) (m.at j), .mt (m.at 8) (m.at j) .xmm11 .xmm12],
    (m.set j (m.at 8)).set 8 (m.at j))
def mfwd (j k : Nat) (m : Regs) : List M × Regs :=
  let x := m.at (2 * j); let y := m.at (2 * j + 1); let t := m.at 8
  (mperm x y t ++ [.row .xmm11 k, .row .xmm12 (k + 1), .mt t y .xmm11 .xmm12, .sub y x t, .add x x t], m)
def mlast (j : Nat) (m : Regs) : List M × Regs :=
  (mperm (m.at (2 * j)) (m.at (2 * j + 1)) (m.at 8), (m.set (2 * j + 1) (m.at 8)).set 8 (m.at (2 * j + 1)))

def mnttL : List P :=
  [mzz 17, (mbf 0 4 ·), (mbf 1 5 ·), (mbf 2 6 ·), (mbf 3 7 ·),
    mzz 19, (mbf 0 2 ·), (mbf 1 3 ·), mzz 21, (mbf 4 6 ·), (mbf 5 7 ·),
    mzz 23, (mbf 0 1 ·), mzz 25, (mbf 2 3 ·), mzz 27, (mbf 4 5 ·), mzz 29, (mbf 6 7 ·), mix 1] ++
  (List.range 4).flatMap (fun l => (List.range 4).map fun j => mfwd j (31 + 8 * l + 2 * j)) ++
  (List.range 4).map mlast

def moutG (b : Nat) (m : Regs) : List M × Regs :=
  let x := m.at b
  mkeep [.row .xmm11 (63 + 2 * b), .row .xmm12 (64 + 2 * b), .mov .xmm9 x, .mt .xmm9 .xmm10 .xmm11 .xmm12,
    .mt x .xmm10 .xmm13 .xmm14, .rol x x, .st b .xmm9, .st (8 + b) x] m

/-- `nttG` after its loads. -/
def fwd : List M := (mpieces regs0 (mnttL ++ [mkeep [.row .xmm13 11, .row .xmm14 12]] ++ (List.range 8).map moutG)).1

def minv (r : Bool) (j k : Nat) (m : Regs) : List M × Regs :=
  let x := m.at (2 * j); let y := m.at (2 * j + 1); let t := m.at 8
  (mperm x y t ++ [.sub y x t, .add t t x, .row .xmm11 k, .row .xmm12 (k + 1), .mt y x .xmm11 .xmm12] ++
    (if r then [.row .xmm11 9, .row .xmm12 10, .mt t x .xmm11 .xmm12] else []),
    ((m.set (2 * j) y).set (2 * j + 1) t).set 8 x)
def mred (i : Nat) (m : Regs) : List M × Regs :=
  ([.row .xmm11 9, .row .xmm12 10, .mt (m.at i) (m.at 8) .xmm11 .xmm12], m)
def mfin (i : Nat) (m : Regs) : List M × Regs :=
  let a := m.at i; let b := m.at (i + 4); let t := m.at 8
  ([.sub t b a, .add a a b, .mt a b .xmm11 .xmm12, .mt t b .xmm13 .xmm14], (m.set (i + 4) t).set 8 b)
def moutW (b : Nat) (m : Regs) : List M × Regs :=
  let x := m.at b; let t := m.at 8
  ([.cadd x t, .permw t .xmm11 x, .permw x .xmm12 x, .and t t .xmm13, .and x x .xmm13, .st (2 * b) t, .st (2 * b + 1) x], m)

/-- `nttInv` after its loads. -/
def inv : List M :=
  (mpieces regs0 ([mix 3] ++ (List.range 4).map (fun j => minv false j (55 + 2 * (3 - j))) ++ [mix 7] ++
    (List.range 4).map (fun j => minv false j (47 + 2 * (3 - j))) ++
    (List.range 4).map (fun j => minv true j (39 + 2 * (3 - j))) ++
    (List.range 4).map (fun j => minv false j (31 + 2 * (3 - j))) ++ [mix 5] ++ (List.range 4).map mlast ++
    [mzz 29, (mgs 0 1 ·), mzz 27, (mgs 2 3 ·), mzz 25, (mgs 4 5 ·), mzz 23, (mgs 6 7 ·),
     mzz 21, (mgs 0 2 ·), (mgs 1 3 ·), mzz 19, (mgs 4 6 ·), (mgs 5 7 ·), mred 0, mzz 13, mix 15] ++
    (List.range 4).map mfin ++
    [mkeep [.row .xmm11 79, .row .xmm12 80, .row .xmm13 81, .row .xmm14 82]] ++ (List.range 8).map moutW)).1

/-- The polynomial in the first eight registers. -/
def init : St :=
  ⟨(List.range 16).map fun r => bif Nat.blt r 8 then (List.range 32).map fun e => .v 1 0 (32 * r + e) else [], List.replicate 16 []⟩

/-- Word `e` of row `j` of `nttG`'s output. -/
def outF (j e : Nat) : E :=
  bif Nat.blt j 8 then .m (bif Nat.beq (e % 2) 0 then 131 else 132 + 16 * j + e / 2) (32 * j + e)
  else .m 131 (32 * (j - 8) + (e + 1 - 2 * (e % 2)))

/-- Word `e` of row `j` of `nttInv`'s. -/
def outI (j e : Nat) : E := bif Nat.beq (e % 2) 0 then .o (16 * j + e / 2) else .c (.w 0)

def outOk (f : Nat → Nat → E) : Option St → Bool
  | some σ => (List.range 16).all fun j => (List.range 32).all fun e => Y.get (σ.mem.getD j []) e == f j e
  | none => false

/-! ## The instructions, word by word -/

open VG.Spec.MlKem (Zq Poly n)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR zw)

/-- `s'` is `s` with the words of `d` set to `v 0` to `v 31`. -/
structure WUpd (s s' : State) (d : XReg) (v : Nat → BitVec 16) : Prop where
  val : ∀ e < 32, s'.zword d e = v e
  other : ∀ r, r ≠ d → ∀ e < 32, s'.zword r e = s.zword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem mod8_lt (e : Nat) : e % 8 < 8 := Nat.mod_lt _ (by decide)

theorem WUpd.setZ (s : State) (d : XReg) (f : Nat → BitVec 128) :
    WUpd s (s.setZ d (f 0) (f 1) (f 2) (f 3)) d (fun e => word (f (e / 8)) (e % 8)) :=
  ⟨fun e he => by rw [State.zword, State.zlane_setZ _ _ _ _ _ _ _ (by omega_using [he]), ifp rfl,
      pick4_lanes f (by omega_using [he])],
    fun r hr e he => by rw [State.zword, State.zlane_setZ _ _ _ _ _ _ _ (by omega_using [he]), ifn hr]; rfl,
    State.setZ_gpr .., State.setZ_mem .., State.setZ_rd .., State.setZ_wr .., rfl⟩

theorem WUpd.congr {s s' : State} {d : XReg} {v w : Nat → BitVec 16} (h : WUpd s s' d v) (hv : ∀ e < 32, v e = w e) :
    WUpd s s' d w := { h with val := fun e he => (h.val e he).trans (hv e he) }

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_zop {o : ZOp} {d : XReg} {v : Nat → BitVec 16} (h : WUpd s (o.exec s) d v)
    (k : ∀ s', WUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.zop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

end

theorem upd_bin {f : BitVec 16 → BitVec 16 → BitVec 16} (op : ZBinOp)
    (hf : ∀ a b, ∀ i < 8, word (op.sse.eval a b) i = f (word a i) (word b i)) (s : State) (d a b : XReg) :
    WUpd s ((ZOp.zbin op d a b).exec s) d fun e => f (s.zword a e) (s.zword b e) :=
  (WUpd.setZ s d fun l => op.sse.eval (s.zlane a l) (s.zlane b l)).congr fun e _ => hf _ _ _ (mod8_lt e)

theorem upd_addw (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vpaddw d a b).exec s) d fun e => s.zword a e + s.zword b e :=
  upd_bin .vpaddw (fun _ _ _ hi => word_paddw _ _ hi) s d a b

theorem upd_subw (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vpsubw d a b).exec s) d fun e => s.zword a e - s.zword b e :=
  upd_bin .vpsubw (fun _ _ _ hi => word_psubw _ _ hi) s d a b

theorem upd_mullw (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vpmullw d a b).exec s) d fun e =>
    (mulWordsSigned (s.zword a e) (s.zword b e)).extractLsb' 0 16 :=
  upd_bin .vpmullw (f := fun x y => (mulWordsSigned x y).extractLsb' 0 16) (fun _ _ _ hi => word_pmullw _ _ hi) s d a b

theorem upd_mulhw (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vpmulhw d a b).exec s) d fun e =>
    (mulWordsSigned (s.zword a e) (s.zword b e)).extractLsb' 16 16 :=
  upd_bin .vpmulhw (f := fun x y => (mulWordsSigned x y).extractLsb' 16 16) (fun _ _ _ hi => word_pmulhw _ _ hi) s d a b

theorem upd_and (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vpandq d a b).exec s) d fun e => s.zword a e &&& s.zword b e :=
  upd_bin .vpandq (f := (· &&& ·)) (fun a b _ _ => word_pand a b) s d a b

theorem upd_mov (s : State) (d a : XReg) : WUpd s ((ZOp.vmovdqa64 d a).exec s) d fun e => s.zword a e :=
  WUpd.setZ s d fun l => s.zlane a l

theorem upd_permw (s : State) (d i a : XReg) : WUpd s ((ZOp.vpermw d i a).exec s) d fun e => s.zword a ((s.zword i e).toNat % 32) :=
  (WUpd.setZ s d fun l => ofWords fun j => s.permWord i a (8 * l + j)).congr fun e _ => by
    rw [word_ofWords _ (mod8_lt e), show 8 * (e / 8) + e % 8 = e by omega_using []]; rfl

theorem zdword_word (s : State) (r : XReg) (e : Nat) :
    s.zword r e = (s.zdword r (e / 2)).extractLsb' (16 * (e % 2)) 16 := by
  rw [State.zword, State.zdword, word_eq_dword _ (mod8_lt e), show e / 2 / 4 = e / 8 by omega_using [],
    show e / 2 % 4 = e % 8 / 2 by omega_using [], show e % 8 % 2 = e % 2 by omega_using []]

theorem zdword_toNat (s : State) (r : XReg) (j : Nat) :
    (s.zdword r j).toNat = (s.zword r (2 * j)).toNat + 65536 * (s.zword r (2 * j + 1)).toNat := by
  rw [zdword_word s r (2 * j), zdword_word s r (2 * j + 1),
    show 2 * j / 2 = j by omega_using [], show (2 * j + 1) / 2 = j by omega_using [], show 2 * j % 2 = 0 by omega_using [],
    show (2 * j + 1) % 2 = 1 by omega_using []]
  have := (s.zdword r j).isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one]
  omega_using [this]

theorem upd_rol (s : State) (d a : XReg) : WUpd s ((ZOp.vprold d a 16).exec s) d fun e => s.zword a (e + 1 - 2 * (e % 2)) :=
  (WUpd.setZ s d fun l => rolDwords (s.zlane a l) 16).congr fun e he => by
    rw [word_eq_dword _ (mod8_lt e), dword_rolDwords _ _ (by omega_using []), zdword_word s a, State.zdword,
      show (e + 1 - 2 * (e % 2)) / 2 / 4 = e / 8 by omega_using [], show (e + 1 - 2 * (e % 2)) / 2 % 4 = e % 8 / 2 by omega_using []]
    generalize dword (s.zlane a (e / 8)) (e % 8 / 2) = x
    rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h
    · rw [show e % 8 % 2 = 0 by omega_using [h], show (e + 1 - 2 * (e % 2)) % 2 = 1 by omega_using [h]]
      revert x; simp only [show (16 : BitVec 8).toNat % 32 = 16 from rfl]
      intro x
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_rotateLeft, hi, BitVec.getLsbD_eq_getElem (show 16 + i < 32 by omega_using [hi])]
    · rw [show e % 8 % 2 = 1 by omega_using [h], show (e + 1 - 2 * (e % 2)) % 2 = 0 by omega_using [h]]
      revert x; simp only [show (16 : BitVec 8).toNat % 32 = 16 from rfl]
      intro x
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [show 16 + i < 32 by omega_using [hi], show ¬ 16 + i < 16 by omega_using [], BitVec.getLsbD_eq_getElem (show i < 32 by omega_using [hi])]

theorem upd_perm (s : State) (d a b : XReg) : WUpd s ((ZOp.vpermt2d d a b).exec s) d fun e =>
    (s.perm2Dword d a b (e / 2)).extractLsb' (16 * (e % 2)) 16 :=
  (WUpd.setZ s d fun i => ofDwords (s.perm2Dword d a b (4 * i)) (s.perm2Dword d a b (4 * i + 1))
      (s.perm2Dword d a b (4 * i + 2)) (s.perm2Dword d a b (4 * i + 3))).congr fun e _ => by
    rw [word_eq_dword _ (mod8_lt e), show e % 8 % 2 = e % 2 by omega_using []]
    refine congrArg (fun x : BitVec 32 => x.extractLsb' (16 * (e % 2)) 16) ?_
    rcases (by omega_using [] : e % 8 / 2 = 0 ∨ e % 8 / 2 = 1 ∨ e % 8 / 2 = 2 ∨ e % 8 / 2 = 3) with h | h | h | h <;>
      rw [h] <;> simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3] <;>
      exact congrArg _ (by omega_using [h])

theorem perm_word {s : State} {d a b : XReg} {e k : Nat} (h0 : s.zword a (e - e % 2) = BitVec.ofNat 16 k)
    (h1 : s.zword a (e - e % 2 + 1) = 0) (hk : k < 32) :
    (s.perm2Dword d a b (e / 2)).extractLsb' (16 * (e % 2)) 16 =
      if k < 16 then s.zword d (2 * k + e % 2) else s.zword b (2 * (k - 16) + e % 2) := by
  have h : (s.zdword a (e / 2)).toNat % 32 = k := by
    rw [zdword_toNat s a, show 2 * (e / 2) = e - e % 2 by omega_using [], h0, h1, BitVec.toNat_ofNat]
    change (k % 65536 + 65536 * 0) % 32 = k
    omega_using [hk]
  rw [State.perm2Dword, h]
  split
  · rename_i h'
    rw [zdword_word s d, show (2 * k + e % 2) / 2 = k by omega_using [], show (2 * k + e % 2) % 2 = e % 2 by omega_using []]
  · rw [zdword_word s b, show (2 * (k - 16) + e % 2) / 2 = k - 16 by omega_using [],
      show (2 * (k - 16) + e % 2) % 2 = e % 2 by omega_using []]

/-- What a block leaves of the state: the words of registers other than `ds`, and all but the registers. -/
structure Same (ds : List XReg) (s s' : State) : Prop where
  other : ∀ r, r ∉ ds → ∀ e < 32, s'.zword r e = s.zword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem WUpd.same {s s' : State} {d : XReg} {v : Nat → BitVec 16} (h : WUpd s s' d v) : Same [d] s s' :=
  ⟨fun r hr => h.other r (by simpa using hr), h.gpr, h.mem, h.rd, h.wr, h.syms⟩

theorem Same.trans {ds ds' : List XReg} {s s' s'' : State} (h : Same ds s s') (h' : Same ds' s' s'') : Same (ds ++ ds') s s'' :=
  ⟨fun r hr e he => by
      rw [List.mem_append, not_or] at hr; rw [h'.other r hr.2 e he, h.other r hr.1 e he],
    h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms⟩

theorem Same.mono {ds ds' : List XReg} {s s' : State} (h : Same ds s s') (hs : ∀ r ∈ ds, r ∈ ds') : Same ds' s s' :=
  { h with other := fun r hr => h.other r fun h => hr (hs r h) }

theorem mt_ok {b t z zn : XReg} {s : State} (hb : b ≠ t) (hb15 : b ≠ .xmm15) (hz : z ≠ t) (ht : t ≠ .xmm15)
    (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16) :
    WP isa (.block (Z.mt b t z zn)) s fun s' => Same [b, t] s s' ∧
      ∀ e < 32, s.zword zn e = s.zword z e * 62209#16 → s'.zword b e = W.montW (s.zword b e) (s.zword z e) := by
  refine wp_zop (upd_mullw s t b zn) fun s1 u1 => wp_zop (upd_mulhw s1 b b z) fun s2 u2 =>
    wp_zop (upd_mulhw s2 t t .xmm15) fun s3 u3 => wp_zop (upd_subw s3 b b t) fun s4 u4 => WP.block_nil
      ⟨((u1.same.trans u2.same).trans (u3.same.trans u4.same)).mono (by simp), fun e he h => ?_⟩
  rw [u4.val e he, u3.val e he, u3.other b hb e he, u2.val e he, u2.other t hb.symm e he, u1.val e he, u1.other b hb e he,
    u1.other z hz e he, u2.other _ hb15.symm e he, u1.other _ ht.symm e he, hq e he, h, W.montW]
  simp only [NttR.lo_mul, BitVec.mul_assoc]
  rfl

theorem hi_one (x : BitVec 16) : (mulWordsSigned x 1#16).extractLsb' 16 16 = x.sshiftRight (min 15 16) := by
  rw [mulWordsSigned, show (1#16).signExtend 32 = 1#32 from rfl, BitVec.mul_one]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  simp only [hi, show 16 + i < 32 by omega_using [hi], BitVec.msb_eq_getLsbD_last, show ¬ 16 + i < 16 by omega_using [],
    show ¬ 16 ≤ i by omega_using [hi], decide_true, decide_false, Bool.true_and, Bool.not_false, ite_false]
  split
  · rename_i h; rw [show i = 0 by omega_using [h]]; rfl
  · rfl

theorem cadd_ok {x t : XReg} {s : State} (hx : x ≠ t) (ht : t ≠ .xmm15) (h14 : ∀ e < 32, s.zword .xmm14 e = 1#16)
    (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16) :
    WP isa (.block [zb .vpmulhw t x .xmm14, zb .vpandq t t .xmm15, zb .vpaddw x x t]) s fun s' => Same [x, t] s s' ∧
      ∀ e < 32, s'.zword x e = W.caddW (s.zword x e) := by
  refine wp_zop (upd_mulhw s t x .xmm14) fun s1 u1 => wp_zop (upd_and s1 t t .xmm15) fun s2 u2 =>
    wp_zop (upd_addw s2 x x t) fun s3 u3 => WP.block_nil
      ⟨((u1.same.trans u2.same).trans u3.same).mono (by simp), fun e he => ?_⟩
  rw [u3.val e he, u2.val e he, u2.other x hx e he, u1.val e he, u1.other x hx e he, u1.other _ ht.symm e he, h14 e he, hq e he,
    hi_one]
  rfl

/-! ## The table -/

theorem getD_flatMap {α β : Type} {f : α → List β} {m : Nat} (hf : ∀ a, (f a).length = m) (d : α) (b : β) :
    ∀ (l : List α) (k i : Nat), k < l.length → i < m → (l.flatMap f).getD (m * k + i) b = (f (l.getD k d)).getD i b
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, i, _, hi => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hf]; exact hi),
      ← List.getD_eq_getElem?_getD]
    rfl
  | a :: l, k + 1, i, h, hi => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega_using []), hf,
      show m * (k + 1) + i - m = m * k + i by rw [Nat.mul_succ]; omega_using [], ← List.getD_eq_getElem?_getD,
      getD_flatMap hf d b l k i (Nat.lt_of_succ_lt_succ h) hi]
    rfl

theorem length_flatMap {α β : Type} {f : α → List β} {m : Nat} (hf : ∀ a, (f a).length = m) :
    ∀ l : List α, (l.flatMap f).length = m * l.length
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.length_append, hf, length_flatMap hf l, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem zc_lt (k : Nat) : zc k < 3329 := by
  simp only [zc]
  split
  · rw [zmTab_eq]; exact Nat.mod_lt _ (by decide)
  · split
    · decide
    · split <;> [exact Nat.mod_lt _ (by decide); split <;> [exact Nat.mod_lt _ (by decide);
        split <;> exact Nat.mod_lt _ (by decide)]]

/-- `c` is a word. -/
def cstOk : Cst → Bool
  | .w v => Nat.blt v 65536
  | _ => true

theorem val_lt {c : Cst} (h : cstOk c = true) : c.val < 65536 := by
  cases c with
  | w v => exact Nat.ble_eq.mp h
  | z k => exact Nat.lt_trans (zc_lt k) (by decide)
  | zn k => exact Nat.mod_lt _ (by decide)

theorem rows_length : rows.length = 85 := by decide +kernel

theorem rows_all : rows.all (·.all cstOk) = true := by decide +kernel

/-- The constants are words. -/
theorem rows_ok (k e : Nat) : ((rows.getD k []).getD e default).val < 65536 := by
  refine val_lt ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases h : rows[k]? with _ | r
  · rfl
  · rcases h' : r[e]? with _ | c
    · simp only [Option.getD_some, h']; rfl
    · simp only [Option.getD_some, h']
      exact List.all_eq_true.mp (List.all_eq_true.mp rows_all r (List.mem_of_getElem? h)) c (List.mem_of_getElem? h')

theorem zTab_length : zTab.length = 680 := by
  rw [zTab, length_flatMap (m := 8) fun _ => by simp, rows_length]

theorem zTab_get {k i : Nat} (hk : k < 85) (hi : i < 8) {j : Nat} (hj : j < 4) :
    (zTab.getD (8 * k + i) 0).extractLsb' (16 * j) 16 = BitVec.ofNat 16 ((rows.getD k []).getD (4 * i + j) default).val := by
  rw [zTab, getD_flatMap (m := 8) (fun _ => by simp) [] 0 rows k i (by rw [rows_length]; exact hk) hi]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  simp only [← List.getD_eq_getElem?_getD]
  have h0 := rows_ok k (4 * i); have h1 := rows_ok k (4 * i + 1)
  have h2 := rows_ok k (4 * i + 2); have h3 := rows_ok k (4 * i + 3)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.reduceMul, Nat.reducePow, Nat.add_zero]
    omega_using [h0, h1, h2, h3]

theorem ztbl_ok {s : State} {d : XReg} {k : Nat} (hk : k < 85) (hb : s.gpr .r9 = s.syms zTbl) :
    WP isa (.block [zrow d k]) s fun s' => WUpd s s' d fun e => BitVec.ofNat 16 ((rows.getD k []).getD e default).val := by
  have hn : (s.ea { base := .r9, disp := 64 * k } - s.gpr .r9).toNat = 64 * k := by
    rw [show s.ea { base := .r9, disp := 64 * k } = s.gpr .r9 + BitVec.ofNat 64 (64 * k) from ea_at s .r9 (64 * k),
      Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, zrow, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [zTab_length]; omega_using [hk]⟩], WP.block_nil ?_⟩
  refine (WUpd.setZ s d fun l => zTab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ zTab.getD (64 * k / 8 + 2 * l) 0).congr
    fun e he => ?_
  rw [NttR.word_cat _ _ (mod8_lt e), show 64 * k / 8 = 8 * k by omega_using []]
  split
  · rename_i h
    rw [zTab_get hk (by omega_using [he]) (by omega_using []), show 4 * (2 * (e / 8)) + e % 8 % 4 = e by omega_using [h]]
  · rename_i h
    rw [zTab_get hk (by omega_using [he]) (by omega_using []), show 4 * (2 * (e / 8) + 1) + e % 8 % 4 = e by omega_using [h]]

/-! ## Memory -/

theorem word_of512 (x : BitVec 512) {e : Nat} :
    word (x.extractLsb' (128 * (e / 8)) 128) (e % 8) = x.extractLsb' (8 * (2 * e)) (8 * 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    decide_eq_true (show 16 * (e % 8) + i < 128 by omega_using [hi])]
  exact congrArg _ (by omega_using [])

theorem zmm_word (s : State) (r : XReg) {e : Nat} (he : e < 32) : (s.zmm r).extractLsb' (8 * (2 * e)) (8 * 2) = s.zword r e := by
  rw [State.zword, word_eq_dword _ (mod8_lt e), ← State.zmm_extract s r (l := e / 8) (q := e % 8 / 2) (by omega_using [he]) (by omega_using [])]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    decide_eq_true (show 16 * (e % 8 % 2) + i < 32 by omega_using [hi])]
  exact congrArg _ (by omega_using [])

theorem zload_ok {s : State} {d : XReg} {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 64) :
    WP isa (.block [.vmovdqu32Load d m]) s fun s' => WUpd s s' d fun e => wordAt s.mem (s.ea m) e := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.load512]
    rw [ifp h]; rfl, WP.block_nil ?_⟩
  refine (WUpd.setZ s d fun l => (s.mem.readW (s.ea m) 512).extractLsb' (128 * l) 128).congr fun e he => ?_
  rw [word_of512, readW_extract _ _ (by omega_using [he])]
  rfl

theorem zstore_ok {s : State} {r : XReg} {m : MemOp} (h : InRegions s.wr (s.ea m) 64) :
    WP isa (.block [.vmovdqu32Store m r]) s fun s' => s' = { s with mem := s.mem.writeW (s.ea m) (s.zmm r) } :=
  WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.store512_eq]
    rw [ifp h]; rfl, WP.block_nil rfl⟩

theorem wordAt_write512 (m : Mem) (p : Addr) {j : Nat} (hj : j < 16) (x : BitVec 512) {i : Nat} (hi : i < 512) :
    wordAt (m.writeW (p + BitVec.ofNat 64 (64 * j)) x) p i =
      if i / 32 = j then x.extractLsb' (8 * (2 * (i % 32))) (8 * 2) else wordAt m p i := by
  split
  · rename_i h
    rw [wordAt, show wAddr p i = p + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 (2 * (i % 32)) by
      rw [wAddr, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * j + 2 * (i % 32) = 2 * i by omega_using [h]]]
    exact readW_writeW_inside (k := 2 * (i % 32)) (n := 2) _ _ _ (by omega_using []) (by decide)
  · exact Mem.readW_writeW_sep (Offset.sep p (by omega_arith) (by omega_using [hi]) (by omega_using [hj])) (by decide)

/-! ## The terms hold -/

/-- Constant `k`. -/
def κ (k : Nat) : Zq := Spec.MlKem.ofNat (zc k * 169)

theorem zw_κ (k : Nat) : zw (κ k) = BitVec.ofNat 16 (zc k) := by
  rw [zw, show (κ k).val = zc k * 169 % 3329 from rfl]
  refine congrArg _ ?_
  have := zc_lt k
  omega_using [this]

/-- What a word is, given the coefficients after each layer, and what each layer multiplies. -/
def Hold (L : Nat → Poly) (P : Nat → Nat → Zq) : E → BitVec 16 → Prop
  | .v b st i, w => Rep b w (L st)[i]!
  | .p b st i, w => Rep b w (P st i)
  | .m k i, w => Rep 1 w (κ k * (L 7)[i]!)
  | .o i, w => w.toNat = (κ 129 * (L 7)[i]!).val
  | .c x, w => w = BitVec.ofNat 16 x.val
  | .junk, _ => True

/-- The rules are right. -/
structure Rules.Ok (R : Rules) (L : Nat → Poly) (P : Nat → Nat → Zq) : Prop where
  add : ∀ a b x y, Hold L P a x → Hold L P b y → Hold L P (R.add a b) (x + y)
  sub : ∀ a b x y, Hold L P a x → Hold L P b y → Hold L P (R.sub a b) (x - y)
  pr : ∀ a k x, Hold L P a x → Hold L P (R.pr a k) (W.montW x (zw (κ k)))

section
variable {L : Nat → Poly} {P : Nat → Nat → Zq}

theorem get_map (f : E → E) (a : Y) (e : Nat) : Y.get (a.map f) e = .junk ∨ Y.get (a.map f) e = f (a.get e) := by
  simp only [Y.get, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[e]? <;> simp

theorem get_zipWith (f : E → E → E) (a b : Y) (e : Nat) :
    Y.get (a.zipWith f b) e = .junk ∨ Y.get (a.zipWith f b) e = f (a.get e) (b.get e) := by
  simp only [Y.get, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  cases a[e]? <;> cases b[e]? <;> simp

theorem get_mtL (R : Rules) : ∀ (a z n : Y) (e : Nat), (mtL R a z n).get e = .junk ∨
    (mtL R a z n).get e = prE R (a.get e) (z.get e) (n.get e)
  | _ :: _, _ :: _, _ :: _, 0 => .inr rfl
  | _ :: l, _ :: zs, _ :: ns, e + 1 => get_mtL R l zs ns e
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => .inl rfl

theorem get_rolL : ∀ (a : Y) (e : Nat), (rolL a).get e = .junk ∨ (rolL a).get e = a.get (e + 1 - 2 * (e % 2))
  | _ :: _ :: _, 0 | _ :: _ :: _, 1 => .inr rfl
  | a :: b :: l, e + 2 => (get_rolL l e).imp id fun h => by
    rw [show e + 2 + 1 - 2 * ((e + 2) % 2) = (e + 1 - 2 * (e % 2)) + 2 by omega_using []]; exact h
  | [], _ | [_], _ => .inl rfl

theorem get_permL (a b : Y) : ∀ (i : Y) (e : Nat), (permL a b i).get e = .junk ∨
    ∃ k, k < 32 ∧ i.get (e - e % 2) = .c (.w k) ∧ i.get (e - e % 2 + 1) = .c (.w 0) ∧
      (permL a b i).get e = if k < 16 then a.get (2 * k + e % 2) else b.get (2 * (k - 16) + e % 2)
  | l, e => by
    unfold permL
    split
    · rename_i k l
      match e with
      | 0 | 1 =>
        by_cases h1 : k < 16
        · exact .inr ⟨k, by omega_using [h1], rfl, rfl, by simp [Y.get, h1]⟩
        · by_cases h2 : k < 32
          · exact .inr ⟨k, h2, rfl, rfl, by simp [Y.get, h1, h2]⟩
          · exact .inl (by simp [Y.get, h1, h2])
      | e + 2 =>
        refine (get_permL a b l e).imp id fun ⟨k, hk, h0, h1, h2⟩ => ⟨k, hk, ?_, ?_, ?_⟩
        · rw [show e + 2 - (e + 2) % 2 = e - e % 2 + 2 by omega_using []]; exact h0
        · rw [show e + 2 - (e + 2) % 2 + 1 = e - e % 2 + 1 + 2 by omega_using []]; exact h1
        · rw [Nat.add_mod_right]; exact h2
    · exact .inl rfl

theorem permwE_ne {a : Y} {x : E} : permwE a x = .junk ∨ ∃ i, i < 32 ∧ x = .c (.w i) ∧ permwE a x = a.get i := by
  unfold permwE
  split
  · rename_i i
    by_cases h : i < 32
    · exact .inr ⟨i, h, rfl, by simp [h]⟩
    · exact .inl (by simp [h])
  · exact .inl rfl

theorem prE_ne {R : Rules} {a z n : E} : prE R a z n = .junk ∨ ∃ k, z = .c (.z k) ∧ n = .c (.zn k) ∧ prE R a z n = R.pr a k := by
  unfold prE
  split
  · rename_i k k'
    by_cases hk : k' = k
    · subst hk; exact .inr ⟨k', rfl, rfl, by simp⟩
    · exact .inl (by simp [hk])
  · exact .inl rfl

theorem zn_val (k : Nat) : BitVec.ofNat 16 (Cst.zn k).val = BitVec.ofNat 16 (Cst.z k).val * 62209#16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change zc k * 62209 % 65536 % 65536 = zc k % 65536 * 62209 % 65536
  omega_using []

theorem isOnes_get : ∀ {n : Nat} {a : Y}, isOnes n a = true → ∀ e < n, a.get e = .c (.w 1)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, .c (.w 1) :: l, h, e, he => by
    cases e with
    | zero => rfl
    | succ e => exact isOnes_get (n := n) (a := l) h e (Nat.lt_of_succ_lt_succ he)

theorem row_get (r : List Cst) (e : Nat) : Hold L P (Y.get (r.map .c) e) (BitVec.ofNat 16 (r.getD e default).val) := by
  simp only [Y.get, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[e]? with
  | none => trivial
  | some c => rfl

theorem xi_inj {r r' : XReg} : xi r = xi r' ↔ r = r' := by
  cases r <;> cases r' <;> decide

theorem xi_lt (r : XReg) : xi r < 16 := by cases r <;> decide

theorem reg_set {σ : St} (h : σ.regs.length = 16) (d r : XReg) (v : Y) : (σ.set d v).reg r = if r = d then v else σ.reg r := by
  simp only [St.reg, St.set, List.getD_eq_getElem?_getD]
  by_cases hr : r = d
  · subst hr; rw [List.getElem?_set_self (by rw [h]; exact xi_lt r), ifp rfl]; rfl
  · rw [List.getElem?_set_ne fun e => hr (xi_inj.mp e).symm, ifn hr]

end

/-! ## The relation -/

/-- The terms `σ` hold of `s`, from a state `s₀`, with the polynomial written at `p`. -/
structure Rel (L : Nat → Poly) (P : Nat → Nat → Zq) (p : Addr) (s₀ : State) (σ : St) (s : State) : Prop where
  reg : ∀ r, ∀ e < 32, Hold L P ((σ.reg r).get e) (s.zword r e)
  out : ∀ j < 16, ∀ e < 32, Hold L P (Y.get (σ.mem.getD j []) e) (wordAt s.mem p (32 * j + e))
  q : ∀ e < 32, s.zword .xmm15 e = 3329#16
  len : σ.regs.length = 16
  lenm : σ.mem.length = 16
  gpr : s.gpr = s₀.gpr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  syms : s.syms = s₀.syms
  frame : Frame [pR p] s₀.mem s.mem

section
variable {L : Nat → Poly} {P : Nat → Nat → Zq} {p : Addr} {s₀ : State} {σ : St} {s s' : State}

/-- A register that becomes `v`. -/
theorem Rel.set1 (h : Rel L P p s₀ σ s) {d : XReg} {v : Y} (hs : Same [d] s s') (hd : d ≠ .xmm15)
    (hv : ∀ e < 32, Hold L P (v.get e) (s'.zword d e)) : Rel L P p s₀ (σ.set d v) s' where
  reg r e he := by
    rw [reg_set h.len]
    split
    · rename_i hr; subst hr; exact hv e he
    · rename_i hr; rw [hs.other r (by simpa using hr) e he]; exact h.reg r e he
  out j hj e he := by rw [hs.mem]; exact h.out j hj e he
  q e he := by rw [hs.other _ (by simpa using hd.symm) e he]; exact h.q e he
  len := by rw [St.set, List.length_set]; exact h.len
  lenm := h.lenm
  gpr := hs.gpr.trans h.gpr
  rd := hs.rd.trans h.rd
  wr := hs.wr.trans h.wr
  syms := hs.syms.trans h.syms
  frame := by rw [hs.mem]; exact h.frame

/-- `set1`, and `t` is forgotten. -/
theorem Rel.set2 (h : Rel L P p s₀ σ s) {d t : XReg} {v : Y} (hs : Same [d, t] s s') (hd : d ≠ .xmm15) (ht : t ≠ .xmm15)
    (hv : ∀ e < 32, Hold L P (v.get e) (s'.zword d e)) : Rel L P p s₀ ((σ.set t []).set d v) s' where
  reg r e he := by
    rw [reg_set (by rw [St.set, List.length_set]; exact h.len), reg_set h.len]
    split
    · rename_i hr; subst hr; exact hv e he
    · split
      · trivial
      · rename_i hr hr2; rw [hs.other r (by simp [hr, hr2]) e he]; exact h.reg r e he
  out j hj e he := by rw [hs.mem]; exact h.out j hj e he
  q e he := by rw [hs.other _ (by simp [hd.symm, ht.symm]) e he]; exact h.q e he
  len := by simp only [St.set, List.length_set]; exact h.len
  lenm := h.lenm
  gpr := hs.gpr.trans h.gpr
  rd := hs.rd.trans h.rd
  wr := hs.wr.trans h.wr
  syms := hs.syms.trans h.syms
  frame := by rw [hs.mem]; exact h.frame

theorem hold_and {a m : E} {x y : BitVec 16} (ha : Hold L P a x) (hm : Hold L P m y) : Hold L P (andE a m) (x &&& y) := by
  unfold andE
  split
  · rename_i k
    by_cases h : k = 65535
    · subst h
      rw [show y = BitVec.allOnes 16 from hm, BitVec.and_allOnes]; exact ha
    · by_cases h0 : k = 0
      · subst h0
        rw [show y = 0#16 from hm, BitVec.and_zero]; simp [Hold, Cst.val]
      · simp [h, h0, Hold]
  · trivial

theorem step_ok {R : Rules} (hR : R.Ok L P) {o : Reg} (hp : s₀.gpr o = p) (h9 : s₀.gpr .r9 = s₀.syms zTbl)
    (hw : Covers [pR p] s₀.wr) {σ' : St} {i : M} (hi : i.ok = true) (h : σ.step R i = some σ')
    (hs : Rel L P p s₀ σ s) : WP isa (.block (i.code o)) s (Rel L P p s₀ σ') := by
  cases i with
  | row d k =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    exact WP.mono (ztbl_ok hk (by rw [hs.gpr, h9, hs.syms])) fun s' u => hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact row_get _ _
  | mov d a =>
    obtain rfl := Option.some.inj h
    exact wp_zop (upd_mov s d a) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact hs.reg a e he)
  | perm d i b =>
    obtain rfl := Option.some.inj h
    refine wp_zop (upd_perm s d i b) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases get_permL (σ.reg d) (σ.reg b) (σ.reg i) e with h | ⟨k, hk, h0, h1, h⟩
    · rw [h]; trivial
    · have e0 := hs.reg i (e - e % 2) (by omega_using [he])
      have e1 := hs.reg i (e - e % 2 + 1) (by omega_using [he])
      rw [h0] at e0; rw [h1] at e1
      rw [h, perm_word (k := k) e0 e1 hk]
      split
      · rename_i h'; exact hs.reg d _ (by omega_using [h'])
      · exact hs.reg b _ (by omega_using [hk])
  | permw d i a =>
    obtain rfl := Option.some.inj h
    refine wp_zop (upd_permw s d i a) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases get_map (permwE (σ.reg a)) (σ.reg i) e with h | h
    · rw [h]; trivial
    · rw [h]
      rcases permwE_ne (a := σ.reg a) (x := (σ.reg i).get e) with h | ⟨k, hk, h1, h⟩
      · rw [h]; trivial
      · have e0 := hs.reg i e he
        rw [h1] at e0
        rw [h, show s.zword i e = BitVec.ofNat 16 k from e0, BitVec.toNat_ofNat, show k % 2 ^ 16 % 32 = k by omega_using [hk]]
        exact hs.reg a k hk
  | rol d a =>
    obtain rfl := Option.some.inj h
    refine wp_zop (upd_rol s d a) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases get_rolL (σ.reg a) e with h | h <;> rw [h]
    · trivial
    · exact hs.reg a _ (by omega_using [he])
  | and d a m =>
    obtain rfl := Option.some.inj h
    refine wp_zop (upd_and s d a m) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases get_zipWith andE (σ.reg a) (σ.reg m) e with h | h <;> rw [h]
    · trivial
    · exact hold_and (hs.reg a e he) (hs.reg m e he)
  | add d a b =>
    obtain rfl := Option.some.inj h
    refine wp_zop (upd_addw s d a b) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases get_zipWith R.add (σ.reg a) (σ.reg b) e with h | h <;> rw [h]
    · trivial
    · exact hR.add _ _ _ _ (hs.reg a e he) (hs.reg b e he)
  | sub d a b =>
    obtain rfl := Option.some.inj h
    refine wp_zop (upd_subw s d a b) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases get_zipWith R.sub (σ.reg a) (σ.reg b) e with h | h <;> rw [h]
    · trivial
    · exact hR.sub _ _ _ _ (hs.reg a e he) (hs.reg b e he)
  | mt b t z zn =>
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.and_eq_true, bne_iff_ne] at hi
    refine WP.mono (mt_ok (zn := zn) hi.1.1.1 hi.1.1.2 hi.1.2 hi.2 hs.q) fun s' ⟨u, hv⟩ => hs.set2 u hi.1.1.2 hi.2 fun e he => ?_
    rcases get_mtL R (σ.reg b) (σ.reg z) (σ.reg zn) e with h | h <;> rw [h]
    · trivial
    · rcases prE_ne (R := R) (a := (σ.reg b).get e) (z := (σ.reg z).get e) (n := (σ.reg zn).get e) with h | ⟨k, hz, hn, h⟩ <;> rw [h]
      · trivial
      · have ez := hs.reg z e he
        have en := hs.reg zn e he
        rw [hz] at ez; rw [hn] at en
        have ez : s.zword z e = BitVec.ofNat 16 (Cst.z k).val := ez
        rw [hv e he (by rw [ez]; exact en.trans (zn_val k)), ez, show BitVec.ofNat 16 (Cst.z k).val = zw (κ k) from (zw_κ k).symm]
        exact hR.pr _ _ _ (hs.reg b e he)
  | cadd x t =>
    simp only [St.step, cond_eq_ite] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.and_eq_true, bne_iff_ne] at hi
    refine WP.mono (Z.cadd_ok hi.1.1 hi.2 (fun e he => ?_) hs.q) fun s' ⟨u, hv⟩ => hs.set2 u hi.1.2 hi.2 fun e he => ?_
    · have h := hs.reg .xmm14 e he
      rw [isOnes_get hk e he] at h; exact h
    · rw [hv e he]
      rcases get_map caddE (σ.reg x) e with h | h <;> rw [h]
      · trivial
      · have hx := hs.reg x e he
        generalize (σ.reg x).get e = a at hx ⊢
        unfold caddE
        split
        · exact cadd_rep hx
        · trivial
  | st k r =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    have ha : s.ea (at_ o (64 * k)) = p + BitVec.ofNat 64 (64 * k) := by rw [ea_at, hs.gpr, hp]
    have hc : (pR p).Contains (p + BitVec.ofNat 64 (64 * k)) 64 := Offset.contains_base p (by omega_using [hk]) (by omega_using [hk])
    refine WP.mono (zstore_ok (by rw [ha, hs.wr]; exact hw _ _ ⟨_, List.mem_singleton_self _, hc⟩)) fun s' h => ?_
    subst h
    rw [ha]
    exact {
      reg := hs.reg
      out := fun j hj e he => by
        rw [wordAt_write512 _ _ hk _ (by omega_using [hj, he]), show (32 * j + e) / 32 = j by omega_using [he],
          show (32 * j + e) % 32 = e by omega_using [he], List.getD_eq_getElem?_getD]
        split
        · rename_i h; subst h
          rw [List.getElem?_set_self (by rw [hs.lenm]; exact hj), zmm_word s r he]; exact hs.reg r e he
        · rename_i h
          rw [List.getElem?_set_ne (Ne.symm h), ← List.getD_eq_getElem?_getD]; exact hs.out j hj e he
      q := hs.q
      len := hs.len
      lenm := by simp only [List.length_set, hs.lenm]
      gpr := hs.gpr
      rd := hs.rd
      wr := hs.wr
      syms := hs.syms
      frame := hs.frame.trans ((Frame.refl [pR p] s.mem).writeW (w := 512) (List.mem_singleton_self _) (s.zmm r) hc) }

theorem run_ok {R : Rules} (hR : R.Ok L P) {o : Reg} (hp : s₀.gpr o = p) (h9 : s₀.gpr .r9 = s₀.syms zTbl)
    (hw : Covers [pR p] s₀.wr) : ∀ {l : List M} {σ σ' : St} {s : State}, l.all M.ok = true → σ.run R l = some σ' →
    Rel L P p s₀ σ s → WP isa (.block (l.flatMap (M.code o))) s (Rel L P p s₀ σ')
  | [], _, _, _, _, h, hs => by cases h; exact WP.block_nil hs
  | i :: l, σ, σ', s, ho, h, hs => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [List.flatMap_cons, WP.block_append_iff]
    exact WP.mono (step_ok hR hp h9 hw ho.1 h1 hs) fun s1 hs1 => run_ok hR hp h9 hw ho.2 h2 hs1

end

/-! ## Sums and differences -/

open VG.Proof.MlKem (zeta nttL nttInvL)

theorem rep_add {b b' : Nat} {x y : BitVec 16} {u v : Zq} (hx : Rep b x u) (hy : Rep b' y v) (h : b + b' ≤ 9) :
    Rep (b + b') (x + y) (u + v) := by
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hy
  have h' : (b : Int) + b' ≤ 9 := by omega_using [h]
  have p := W.toInt_add16 (a := x) (b := y) (by omega_using [a1, b1, h']) (by omega_using [a2, b2, h'])
  have v1 : ((u + v).val : Int) = ((u.val : Int) + (v.val : Int)) % 3329 := by
    rw [VG.Proof.MlKem.val_add']; simp only [Spec.MlKem.q]; omega_arith
  refine ⟨?_, ?_, ?_⟩ <;> rw [p]
  · omega_using [a1, b1]
  · omega_using [a2, b2]
  · rw [v1]; omega_using [a3, b3]

theorem rep_sub {b b' : Nat} {x y : BitVec 16} {u v : Zq} (hx : Rep b x u) (hy : Rep b' y v) (h : b + b' ≤ 9) :
    Rep (b + b') (x - y) (u - v) := by
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hy
  have h' : (b : Int) + b' ≤ 9 := by omega_using [h]
  have p := W.toInt_sub16 (a := x) (b := y) (by omega_using [a1, b2, h']) (by omega_using [a2, b1, h'])
  have hv := VG.Proof.MlKem.val_lt v
  have v1 : ((u - v).val : Int) = ((u.val : Int) + (3329 - (v.val : Int))) % 3329 := by
    rw [VG.Proof.MlKem.val_sub']; simp only [Spec.MlKem.q]; omega_arith
  refine ⟨?_, ?_, ?_⟩ <;> rw [p]
  · omega_using [a1, b2]
  · omega_using [a2, b1]
  · rw [v1]; omega_using [a3, b3, hv]

theorem pair_iff {len i j : Nat} : pair len i j = true ↔ j = i + len ∧ i % (2 * len) < len ∧ j < 256 := by
  simp only [pair, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc]

theorem κ_zeta {k : Nat} (h : k < 128) : κ k = zeta k := by
  apply Fin.ext
  change zc k * 169 % 3329 = _
  have := VG.Proof.MlKem.val_lt (zeta k)
  rw [zc, ifp h, zmTab_eq]
  omega_using [this]

theorem κ_one : κ 128 = 1 := by decide
theorem κ_inv : κ 129 = 3303 := by decide

theorem κ_last : κ 130 = κ 129 * κ 1 := by decide +kernel

theorem zq_add_comm (a b : Zq) : a + b = b + a :=
  Fin.ext (by rw [VG.Proof.MlKem.val_add', VG.Proof.MlKem.val_add', Nat.add_comm])

theorem zq_mul_assoc (a b c : Zq) : a * b * c = a * (b * c) :=
  Fin.ext (by simp only [VG.Proof.MlKem.val_mul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])

theorem zq_one_mul (a : Zq) : κ 128 * a = a :=
  Fin.ext (by rw [VG.Proof.MlKem.val_mul, κ_one]; exact (congrArg (· % _) (Nat.one_mul _)).trans (Nat.mod_eq_of_lt a.isLt))

/-! ## `NTT` -/

/-- A butterfly of layer `st` of `NTT`. -/
theorem nttL_pair (F : Poly) {st i j : Nat} (hs : st < 7) (h : pair (128 >>> st) i j = true) :
    (nttL (st + 1) F)[i]! = (nttL st F)[i]! + κ (2 ^ st + j >>> (8 - st)) * (nttL st F)[j]! ∧
    (nttL (st + 1) F)[j]! = (nttL st F)[i]! - κ (2 ^ st + j >>> (8 - st)) * (nttL st F)[j]! := by
  obtain ⟨rfl, hm, hj⟩ := pair_iff.mp h
  have hl : 0 < 128 >>> st ∧ 2 * (128 >>> st) * (128 / (128 >>> st)) = 256 := by
    match st, hs with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide
  have hk : 128 / (128 >>> st) + i / (2 * (128 >>> st)) = 2 ^ st + (i + 128 >>> st) >>> (8 - st) ∧
      128 / (128 >>> st) + (i + 128 >>> st) / (2 * (128 >>> st)) = 2 ^ st + (i + 128 >>> st) >>> (8 - st) ∧
      2 ^ st + (i + 128 >>> st) >>> (8 - st) < 128 ∧ ¬ (i + 128 >>> st) % (2 * (128 >>> st)) < 128 >>> st := by
    match st, hs with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub] at hm hj ⊢
      omega_using [hm, hj]
  have hj' : i < 256 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj
  rw [κ_zeta hk.2.2.1, nttL_succ F hs, nttLayer_get _ hl.1 hl.2 hj', nttLayer_get _ hl.1 hl.2 hj, ifp hm, ifn hk.2.2.2, hk.1, hk.2.1,
    Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem fwd_ok (F : Poly) : fwdR.Ok (fun st => nttL st F) fun st j => κ (2 ^ st + j >>> (8 - st)) * (nttL st F)[j]! where
  add a b x y ha hb := by
    unfold fwdR
    simp only []
    split
    · simp only [cond_eq_ite]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
        obtain ⟨⟨⟨rfl, hp⟩, hb9⟩, hs⟩ := h
        change Rep _ _ _
        rw [(nttL_pair F hs hp).1]
        exact rep_add ha hb hb9
      · trivial
    · trivial
  sub a b x y ha hb := by
    unfold fwdR
    simp only []
    split
    · simp only [cond_eq_ite]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
        obtain ⟨⟨⟨rfl, hp⟩, hb9⟩, hs⟩ := h
        change Rep _ _ _
        rw [(nttL_pair F hs hp).2]
        exact rep_sub ha hb hb9
      · trivial
    · trivial
  pr a k x ha := by
    unfold fwdR
    simp only []
    split
    · simp only [cond_eq_ite]
      split
      · rename_i h
        obtain rfl := Nat.eq_of_beq_eq_true h
        exact mont_rep _ ha.2.2
      · split
        · rename_i h
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
          obtain ⟨rfl, _⟩ := h
          exact mont_rep _ ha.2.2
        · trivial
    · trivial

/-! ## `NTT⁻¹` -/

/-- A butterfly of layer `st` of `NTT⁻¹`. -/
theorem nttInvL_pair (F : Poly) {st i j : Nat} (hs : st < 7) (h : pair (2 <<< st) i j = true) :
    (nttInvL (st + 1) F)[i]! = (nttInvL st F)[i]! + (nttInvL st F)[j]! ∧
    (nttInvL (st + 1) F)[j]! = κ (128 >>> st - 1 - j >>> (st + 2)) * ((nttInvL st F)[j]! - (nttInvL st F)[i]!) := by
  obtain ⟨rfl, hm, hj⟩ := pair_iff.mp h
  have hk : 256 / (2 <<< st) - 1 - (i + 2 <<< st) / (2 * (2 <<< st)) = 128 >>> st - 1 - (i + 2 <<< st) >>> (st + 2) ∧
      128 >>> st - 1 - (i + 2 <<< st) >>> (st + 2) < 128 ∧ ¬ (i + 2 <<< st) % (2 * (2 <<< st)) < 2 <<< st := by
    match st, hs with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub,
        Nat.reduceAdd] at hm hj ⊢
      omega_using [hm, hj]
  have hj' : i < 256 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj
  rw [κ_zeta hk.2.1, nttInvL_succ_get F hs hj', nttInvL_succ_get F hs hj, ifp hm, ifn hk.2.2, hk.1, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- The last layer's zeta with the final factor. -/
theorem nttInvL_last (F : Poly) {i j : Nat} (h : pair (2 <<< 6) i j = true) :
    κ 130 * ((nttInvL 6 F)[j]! - (nttInvL 6 F)[i]!) = κ 129 * (nttInvL 7 F)[j]! := by
  have hj : 128 >>> 6 - 1 - j >>> (6 + 2) = 1 := by
    have := (pair_iff.mp h).2.2
    simp only [Nat.shiftRight_eq_div_pow]
    omega_using [this]
  rw [(nttInvL_pair F (by decide) h).2, hj, ← zq_mul_assoc, κ_last]

theorem hold_last {F : Poly} {P : Nat → Nat → Zq} {b st j : Nat} {x : BitVec 16} (h6 : st = 6)
    (h : pair (2 <<< st) (j - 2 <<< st) j = true) (hx : Rep b x ((nttInvL st F)[j]! - (nttInvL st F)[j - 2 <<< st]!)) :
    Hold (fun st => nttInvL st F) P (.m 129 j) (W.montW x (zw (κ 130))) := by
  have := mont_rep (κ 130) hx.2.2
  subst h6
  rw [nttInvL_last F h] at this
  exact this

theorem inv_ok (F : Poly) : invR.Ok (fun st => nttInvL st F) fun st j => (nttInvL st F)[j]! - (nttInvL st F)[j - 2 <<< st]! where
  add a b x y ha hb := by
    unfold invR
    simp only []
    split
    · simp only [cond_eq_ite]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
        obtain ⟨⟨rfl, hb9⟩, hs⟩ := h
        split
        · rename_i hp
          change Rep _ _ _
          rw [(nttInvL_pair F hs hp).1]
          exact rep_add ha hb hb9
        · split
          · rename_i hp
            change Rep _ _ _
            rw [(nttInvL_pair F hs hp).1, zq_add_comm]
            exact rep_add ha hb hb9
          · trivial
      · trivial
    · trivial
  sub a b x y ha hb := by
    unfold invR
    simp only []
    split
    · simp only [cond_eq_ite]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
        obtain ⟨⟨⟨rfl, hp⟩, hb9⟩, hs⟩ := h
        obtain ⟨rfl, -, -⟩ := pair_iff.mp hp
        change Rep _ _ _
        simp only [Nat.add_sub_cancel]
        exact rep_sub ha hb hb9
      · trivial
    · trivial
  pr a k x ha := by
    unfold invR
    simp only []
    split
    · simp only [cond_eq_ite]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Nat.blt_eq] at h
        split
        · rename_i hk
          obtain rfl := Nat.eq_of_beq_eq_true hk
          change Rep _ _ _
          rw [(nttInvL_pair F h.2 h.1).2]
          exact mont_rep _ ha.2.2
        · split
          · rename_i hk
            simp only [Bool.and_eq_true, Nat.beq_eq] at hk
            obtain ⟨rfl, h6⟩ := hk
            exact hold_last h6 h.1 ha
          · trivial
      · trivial
    · simp only [cond_eq_ite]
      split
      · rename_i h
        obtain rfl := Nat.eq_of_beq_eq_true h
        have := mont_rep (κ 128) ha.2.2
        rwa [zq_one_mul] at this
      · split
        · rename_i h
          simp only [Bool.and_eq_true, Nat.beq_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact mont_rep _ ha.2.2
        · trivial
    · trivial

/-! ## The functions -/

kernel_fn St.run fwdR, St.run invR

theorem fwd_run : outOk outF (init.run fwdR fwd) = true := by lit_decide
theorem inv_run : outOk outI (init.run invR inv) = true := by lit_decide
theorem fwd_all : fwd.all M.ok = true := by lit_decide
theorem inv_all : inv.all M.ok = true := by lit_decide

theorem fwd_fn (p o : Reg) : nttG p o = load8 p ++ fwd.flatMap (M.code o) := by kernel_rfl
theorem inv_fn (p : Reg) : nttInv p = load8 p ++ inv.flatMap (M.code p) := by kernel_rfl

theorem regs0_inj : ∀ b < 8, ∀ b' < 8, regs0.at b = regs0.at b' → b = b' := by decide
theorem regs0_mem : ∀ b < 8, regs0.at b ∈ regs0.take 8 := by decide

theorem loads_ok {s : State} {p : Reg} (hr : Covers [⟨s.gpr p, 512⟩] (s.rd ++ s.wr)) : ∀ {m : Nat}, m ≤ 8 →
    WP isa (.block ((List.range m).map fun b => .vmovdqu32Load (regs0.at b) (at_ p (64 * b)))) s fun s' =>
      Same (regs0.take 8) s s' ∧ ∀ b < m, ∀ e < 32, s'.zword (regs0.at b) e = wordAt s.mem (s.gpr p) (32 * b + e)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (loads_ok hr (Nat.le_of_succ_le hm)) fun s1 ⟨h1, v1⟩ => ?_
    have ha : s1.ea (at_ p (64 * m)) = s.gpr p + BitVec.ofNat 64 (64 * m) := by rw [ea_at, h1.gpr]
    refine WP.mono (zload_ok (s := s1) (by
      rw [ha, h1.rd, h1.wr]
      exact hr _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hm]) (by omega_using [hm])⟩)) fun s2 u2 => ?_
    refine ⟨(h1.trans u2.same).mono fun r hr => ?_, fun b hb e he => ?_⟩
    · rcases List.mem_append.mp hr with h | h
      · exact h
      · rw [List.mem_singleton.mp h]; exact regs0_mem m hm
    · by_cases h : b = m
      · subst h
        rw [u2.val e he, ha, h1.mem, wordAt, wordAt, wAddr, wAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 64 * b + 2 * e = 2 * (32 * b + e) by omega_using []]
      · rw [u2.other _ (fun h' => h (regs0_inj _ (by omega_using [hb, hm]) _ hm h')) e he, v1 b (by omega_using [hb, h]) e he]

theorem init_mem (j e : Nat) : Y.get (init.mem.getD j []) e = .junk := by
  have h : init.mem.getD j [] = [] := by
    rw [init, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [h]; rfl

/-- The registers at the start. -/
theorem init_reg (r : XReg) (e : Nat) (he : e < 32) : (∃ b < 8, r = regs0.at b ∧ (init.reg r).get e = .v 1 0 (32 * b + e)) ∨
    (init.reg r).get e = .junk := by
  have h : ∀ b, Y.get ((List.range 32).map fun e => E.v 1 0 (32 * b + e)) e = .v 1 0 (32 * b + e) := fun b => by
    rw [Y.get, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]; rfl
  cases r
  iterate 8 exact .inl ⟨_, by decide, rfl, h _⟩
  all_goals exact .inr rfl

/-- A transform's code, on the words of `F` at `p`, to `o`. -/
theorem body_ok {R : Rules} {L : Nat → Poly} {P : Nat → Nat → Zq} (hR : R.Ok L P) {l : List M} (ho : l.all M.ok = true)
    {f : Nat → Nat → E} (hr : outOk f (init.run R l) = true) {s : State} {p o : Reg} (h9 : s.gpr .r9 = s.syms zTbl)
    (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16) (hp : Covers [⟨s.gpr p, 512⟩] (s.rd ++ s.wr)) (hw : Covers [pR (s.gpr o)] s.wr)
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) (L 0)[i]!) :
    WP isa (.block (load8 p ++ l.flatMap (M.code o))) s fun s' =>
      (∀ j < 16, ∀ e < 32, Hold L P (f j e) (wordAt s'.mem (s.gpr o) (32 * j + e))) ∧
      (∀ e < 32, s'.zword .xmm15 e = 3329#16) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.syms = s.syms ∧
      Frame [pR (s.gpr o)] s.mem s'.mem := by
  obtain ⟨σ, hσ, hr⟩ : ∃ σ, init.run R l = some σ ∧ outOk f (some σ) = true := by
    cases h : init.run R l with
    | none => rw [h] at hr; exact Bool.noConfusion hr
    | some σ => exact ⟨σ, rfl, by rw [← h]; exact hr⟩
  refine WP.block_append_iff.mpr (WP.mono (loads_ok hp (Nat.le_refl 8)) fun s1 ⟨h1, v1⟩ => ?_)
  refine WP.mono (run_ok (s₀ := s1) (p := s.gpr o) hR (by rw [h1.gpr]) (by rw [h1.gpr, h1.syms]; exact h9) (by rw [h1.wr]; exact hw) ho hσ
    { reg := fun r e he => ?_
      out := fun j hj e he => by rw [init_mem]; trivial
      q := fun e he => by rw [h1.other _ (by decide) e he]; exact hq e he
      len := rfl
      lenm := rfl
      gpr := rfl
      rd := rfl
      wr := rfl
      syms := rfl
      frame := Frame.refl _ _ }) fun s2 h2 => ?_
  · rcases init_reg r e he with ⟨b, hb, rfl, h⟩ | h
    · rw [h, v1 b hb e he]; exact hF _ (by omega_using [hb, he])
    · rw [h]; trivial
  · refine ⟨fun j hj e he => ?_, h2.q, h2.gpr.trans h1.gpr, h2.rd.trans h1.rd, h2.wr.trans h1.wr, h2.syms.trans h1.syms, by
      rw [← h1.mem]; exact h2.frame⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp hr j (List.mem_range.mpr hj)) e (List.mem_range.mpr he)
    rw [← eq_of_beq h]
    exact h2.out j hj e he

/-- The second factor of products (`nttG`) for `G`, at `p`. -/
def Fac (m : Mem) (p : Addr) (G : Poly) : Prop := ∀ i < 256,
  Rep 1 (wordAt m p i) (κ (bif Nat.beq (i % 2) 0 then 131 else 132 + i / 2) * G[i]!) ∧
  Rep 1 (wordAt m p (256 + i)) (κ 131 * G[i + 1 - 2 * (i % 2)]!)

/-- What a transform leaves. -/
structure Kept (o : Addr) (s s' : State) : Prop where
  q : ∀ e < 32, s'.zword .xmm15 e = 3329#16
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  frame : Frame [pR o] s.mem s'.mem

theorem nttG_ok {F : Poly} {s : State} {p o : Reg} (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16)
    (hp : Covers [⟨s.gpr p, 512⟩] (s.rd ++ s.wr)) (hw : Covers [pR (s.gpr o)] s.wr)
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) F[i]!) :
    WP isa (.block (nttG p o)) s fun s' => Fac s'.mem (s.gpr o) (VG.Spec.MlKem.ntt F) ∧ Kept (s.gpr o) s s' := by
  rw [fwd_fn, ntt_eq_nttL]
  refine WP.mono (body_ok (fwd_ok F) fwd_all fwd_run h9 hq hp hw hF) fun s' ⟨h, k1, k2, k3, k4, k5, k6⟩ =>
    ⟨fun i hi => ⟨?_, ?_⟩, k1, k2, k3, k4, k5, k6⟩
  · have := h (i / 32) (by omega_using [hi]) (i % 32) (by omega_using [])
    rw [outF, Nat.blt_eq.mpr (show i / 32 < 8 by omega_using [hi]), show 32 * (i / 32) + i % 32 = i by omega_using [],
      show i % 32 % 2 = i % 2 by omega_using [], show 132 + 16 * (i / 32) + i % 32 / 2 = 132 + i / 2 by omega_using []] at this
    exact this
  · have := h (8 + i / 32) (by omega_using [hi]) (i % 32) (by omega_using [])
    rw [outF, Bool.eq_false_iff.mpr (fun h => absurd (Nat.blt_eq.mp h) (by omega_using []) : Nat.blt (8 + i / 32) 8 ≠ true), show 32 * (8 + i / 32) + i % 32 = 256 + i by omega_using [],
      show 32 * (8 + i / 32 - 8) + (i % 32 + 1 - 2 * (i % 32 % 2)) = i + 1 - 2 * (i % 2) by omega_using []] at this
    exact this

theorem map_mul_get (F : Poly) (c : Zq) {i : Nat} (hi : i < 256) : (F.map (· * c))[i]! = c * F[i]! := by
  rw [getElem!_pos (F.map (· * c)) i hi, getElem!_pos F i hi, Vector.getElem_map]
  exact Fin.ext (by rw [VG.Proof.MlKem.val_mul, VG.Proof.MlKem.val_mul, Nat.mul_comm])

/-- A coefficient of `u32` and its words. -/
theorem coeffAt_words (m : Mem) (p : Addr) (i : Nat) :
    (coeffAt m p i).toNat = (wordAt m p (2 * i)).toNat + 65536 * (wordAt m p (2 * i + 1)).toNat := by
  have h0 := readW_extract m (p + BitVec.ofNat 64 (4 * i)) (w := 32) (k := 0) (n := 2) (by decide)
  have h1 := readW_extract m (p + BitVec.ofNat 64 (4 * i)) (w := 32) (k := 2) (n := 2) (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h0 h1
  rw [wordAt, wordAt, wAddr, wAddr, show 2 * (2 * i) = 4 * i + 0 by omega_using [], show 2 * (2 * i + 1) = 4 * i + 2 by omega_using []]
  refine Eq.trans ?_ (congr (congrArg _ (congrArg BitVec.toNat h0)) (congrArg (65536 * BitVec.toNat ·) h1))
  change (m.readW (p + BitVec.ofNat 64 (4 * i)) 32).toNat = _
  generalize m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = x
  have := x.isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega_using [this]

theorem nttInv_ok {F : Poly} {s : State} {p : Reg} (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16)
    (hw : Covers [pR (s.gpr p)] s.wr) (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) F[i]!) :
    WP isa (.block (nttInv p)) s fun s' => PolyIs s'.mem (s.gpr p) (VG.Spec.MlKem.nttInv F) ∧ Kept (s.gpr p) s s' := by
  rw [inv_fn, nttInv_eq_nttInvL]
  have hp : Covers [⟨s.gpr p, 512⟩] (s.rd ++ s.wr) := ((Covers.of_sub fun r hr => ⟨_, List.mem_singleton_self _, 0, by
    rw [List.mem_singleton.mp hr, BitVec.add_zero], by rw [List.mem_singleton.mp hr]; exact (by decide : 0 + 512 ≤ 1024)⟩).trans hw).right
  refine WP.mono (body_ok (inv_ok F) inv_all inv_run h9 hq hp hw hF) fun s' ⟨h, k1, k2, k3, k4, k5, k6⟩ =>
    ⟨polyIs_of_toNat fun i hi => ?_, k1, k2, k3, k4, k5, k6⟩
  change i < 256 at hi
  have h0 := h (i / 16) (by omega_using [hi]) (2 * (i % 16)) (by omega_using [])
  have h1 := h (i / 16) (by omega_using [hi]) (2 * (i % 16) + 1) (by omega_using [])
  rw [outI, show 2 * (i % 16) % 2 = 0 by omega_using [], show 16 * (i / 16) + 2 * (i % 16) / 2 = i by omega_using [],
    show 32 * (i / 16) + 2 * (i % 16) = 2 * i by omega_using []] at h0
  rw [outI, show (2 * (i % 16) + 1) % 2 = 1 by omega_using [], show 32 * (i / 16) + (2 * (i % 16) + 1) = 2 * i + 1 by omega_using []] at h1
  have h0 : _ = _ := h0
  have h1 : _ = _ := h1
  rw [coeffAt_words, h0, h1, κ_inv, map_mul_get _ _ hi]
  rfl

end VG.Proof.MlKem.X86_64.Z
