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
public import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
public import VerifiedGarbage.Proof.MlKem.X86_64.RowY
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMul16
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.PolyW
import VerifiedGarbage.Proof.MlKem.X86_64.AccY
import VerifiedGarbage.Proof.MlKem.X86_64.AddSub

-- separate module: a change to the proof of K-PKE encryption, which imports it, does not check the products' again
/-!
# ML-KEM on x86-64: K-PKE encryption's products with AVX-512

`encryptMul k` meets `encMulK16 k` (`wp_enc`): `nttG` stores `NTT` of a
polynomial of words as the second factor of products (`nttG_ok`), each row is
a sum of products of 16 pairs of coefficients at a time, reduced once, and
`nttInv` makes `NTT⁻¹` of one its canonical `u32`s (`nttInv_ok`).

The transforms are followed word by word: `E` says what a word is (a
coefficient after some layers, its product by a zeta, a constant of the
table), and each instruction's effect on these is checked on a description of
the registers that the kernel evaluates, once for each transform.
-/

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
  | .row d k => bif Nat.blt k 118 then some (σ.set d ((rows.getD k []).map .c)) else none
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

def minvL : List P :=
  [mix 3] ++ (List.range 4).map (fun j => minv false j (55 + 2 * (3 - j))) ++ [mix 7] ++
  (List.range 4).map (fun j => minv false j (47 + 2 * (3 - j))) ++
  (List.range 4).map (fun j => minv true j (39 + 2 * (3 - j))) ++
  (List.range 4).map (fun j => minv false j (31 + 2 * (3 - j))) ++ [mix 5] ++ (List.range 4).map mlast ++
  [mzz 29, (mgs 0 1 ·), mzz 27, (mgs 2 3 ·), mzz 25, (mgs 4 5 ·), mzz 23, (mgs 6 7 ·),
   mzz 21, (mgs 0 2 ·), (mgs 1 3 ·), mzz 19, (mgs 4 6 ·), (mgs 5 7 ·), mred 0, mzz 13, mix 15] ++
  (List.range 4).map mfin

/-- `nttInv` after its loads. -/
def inv : List M :=
  (mpieces regs0 (minvL ++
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

theorem rows_length : rows.length = 118 := by decide +kernel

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

theorem zTab_length : zTab.length = 944 := by
  rw [zTab, length_flatMap (m := 8) fun _ => by simp, rows_length]

theorem zTab_get {k i : Nat} (hk : k < 118) (hi : i < 8) {j : Nat} (hj : j < 4) :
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

theorem ztbl_ok {s : State} {d : XReg} {k : Nat} (hk : k < 118) (hb : s.gpr .r9 = s.syms zTbl) :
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

theorem wordAt_write512 (m : Mem) (p : Addr) {j : Nat} (hj : j < 1024) (x : BitVec 512) {i : Nat} (hi : i < 32768) :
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
        rw [wordAt_write512 _ _ (Nat.lt_trans hk (by decide)) _ (by omega_using [hj, he]), show (32 * j + e) / 32 = j by omega_using [he],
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

open VG.Spec.MlKem (Zq Poly multiplyNTTs)
open VG.Proof.MlKem (gamma)

/-! ## A product and its reduction -/

theorem zc_pair : ∀ t < 128, zc (132 + t) * 169 % 3329 = 2285 * gammas.getD t 0 % 3329 := by decide +kernel

theorem κ_pair {t : Nat} (ht : t < 128) : κ (132 + t) = κ 131 * gamma t := by
  apply Fin.ext
  rw [val_mul, ← gammas_getD ht]
  exact zc_pair t ht

theorem κ_R : (κ 131).val = 2285 := by decide

/-- The word `w` is congruent to `x`, in `[-q, q]`. -/
def Near (w : BitVec 16) (x : Zq) : Prop := -3329 ≤ w.toInt ∧ w.toInt ≤ 3329 ∧ (w.toInt - (x.val : Int)) % 3329 = 0

theorem Near.of_can {w : BitVec 16} {x : Zq} (h : w.toNat = x.val) : Near w x := by
  obtain ⟨h0, h1, h2⟩ := W.toInt_lt_q h
  exact ⟨by omega_using [h1], by omega_using [h2], by rw [h0, Int.sub_self]; rfl⟩

/-- The product of a word in `[-q, q]` and one in `(-q, q)`. -/
theorem near_mul {a b : Int} (ha1 : -3329 < a) (ha2 : a < 3329) (hb1 : -3329 ≤ b) (hb2 : b ≤ 3329) :
    -11082241 < b * a ∧ b * a < 11082241 := by
  have hn : (b * a).natAbs ≤ 3329 * 3328 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega_using [hb1, hb2]) (by omega_using [ha1, ha2])
  omega_using [hn]

/-- `vpmaddwd` of two words and two factors. -/
theorem madd_rep {f0 f1 a0 a1 : BitVec 16} {x0 x1 y0 y1 : Zq} (h0 : Near f0 x0) (h1 : Near f1 x1)
    (g0 : Rep 1 a0 y0) (g1 : Rep 1 a1 y1) :
    RepD 2 (mulWordsSigned f0 a0 + mulWordsSigned f1 a1) (x0 * y0 + x1 * y1) := by
  obtain ⟨F0l, F0h, F0⟩ := h0
  obtain ⟨F1l, F1h, F1⟩ := h1
  obtain ⟨A0l, A0h, A0⟩ := g0
  obtain ⟨A1l, A1h, A1⟩ := g1
  have p0 := near_mul (a := a0.toInt) (b := f0.toInt) (by omega_using [A0l]) (by omega_using [A0h]) F0l F0h
  have p1 := near_mul (a := a1.toInt) (b := f1.toInt) (by omega_using [A1l]) (by omega_using [A1h]) F1l F1h
  have S := toInt_add32 (a := mulWordsSigned f0 a0) (b := mulWordsSigned f1 a1)
    (by rw [W.toInt_mulWordsSigned, W.toInt_mulWordsSigned]; omega_using [p0, p1])
    (by rw [W.toInt_mulWordsSigned, W.toInt_mulWordsSigned]; omega_using [p0, p1])
  rw [W.toInt_mulWordsSigned, W.toInt_mulWordsSigned] at S
  refine ⟨by rw [S]; omega_using [p0, p1], by rw [S]; omega_using [p0, p1], ?_⟩
  have v1 : ((x0 * y0 + x1 * y1).val : Int) = ((x0.val : Int) * y0.val + x1.val * y1.val) % 3329 := by
    rw [val_add', val_mul, val_mul, ← Nat.add_mod]; exact Int.natCast_emod _ _
  obtain ⟨k0, e0⟩ : ∃ k, a0.toInt = y0.val + 3329 * k := ⟨(a0.toInt - y0.val) / 3329, by omega_using [A0]⟩
  obtain ⟨k1, e1⟩ : ∃ k, a1.toInt = y1.val + 3329 * k := ⟨(a1.toInt - y1.val) / 3329, by omega_using [A1]⟩
  obtain ⟨l0, g0⟩ : ∃ l, f0.toInt = x0.val + 3329 * l := ⟨(f0.toInt - x0.val) / 3329, by omega_using [F0]⟩
  obtain ⟨l1, g1⟩ : ∃ l, f1.toInt = x1.val + 3329 * l := ⟨(f1.toInt - x1.val) / 3329, by omega_using [F1]⟩
  rw [S, v1, e0, e1, g0, g1, show ((x0.val : Int) + 3329 * l0) * (y0.val + 3329 * k0) + (x1.val + 3329 * l1) * (y1.val + 3329 * k1) =
    (x0.val * y0.val + x1.val * y1.val) + 3329 * (x0.val * k0 + l0 * y0.val + 3329 * (l0 * k0) +
      (x1.val * k1 + l1 * y1.val + 3329 * (l1 * k1))) by grind]
  generalize (x0.val : Int) * y0.val + x1.val * y1.val = X
  generalize (x0.val : Int) * k0 + l0 * y0.val + 3329 * (l0 * k0) + (x1.val * k1 + l1 * y1.val + 3329 * (l1 * k1)) = K
  omega_using []

/-- What `sumOut` leaves in a doubleword. -/
def sumD (x : BitVec 32) : BitVec 32 :=
  x - mulWordsSigned ((mulWordsSigned (x.extractLsb' 0 16) W.qinvW).extractLsb' 0 16) W.qW

theorem sumD_lo (x : BitVec 32) : (sumD x).extractLsb' 0 16 = 0#16 := by
  have h : ∀ a b : BitVec 32, (a - b).extractLsb' 0 16 = a.extractLsb' 0 16 - b.extractLsb' 0 16 := fun a b => by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt; have := b.isLt
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_sub, Nat.shiftRight_zero, Nat.reducePow]
    omega_arith
  rw [sumD, h, NttR.lo_mul, NttR.lo_mul, BitVec.mul_assoc, show W.qinvW * W.qW = 1#16 by decide, BitVec.mul_one,
    BitVec.sub_self]

theorem sat_hi (y : BitVec 32) : satSignedWord (y.sshiftRight 16) = y.extractLsb' 16 16 := by
  have h := y.isLt
  have hy := W.toInt32 y
  have e : (y.sshiftRight 16).toInt = y.toInt / 65536 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show ((2 ^ 16 : Nat) : Int) = 65536 from rfl]
  rw [satSignedWord, ifn (by rw [e, hy]; split <;> omega_arith), ifn (by rw [e, hy]; split <;> omega_arith)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and, show 16 + i < 32 by omega_using [hi], show ¬ 32 ≤ i by omega_using [hi],
    decide_false, Bool.not_false, ite_true]

theorem redD_eq (x : BitVec 32) : redD x = (sumD x).sshiftRight 16 := by rw [redD, sumD]

theorem unR {w : BitVec 16} {u v : Zq} {b : Nat} (r : RepR b w u) (hv : u.val = 2285 * v.val % 3329) : Rep b w v := by
  obtain ⟨r1, r2, r3⟩ := r
  refine ⟨r1, r2, ?_⟩
  omega_using [r3, hv]

theorem κR_mul (v : Zq) : (κ 131 * v).val = 2285 * v.val % 3329 := by rw [val_mul, κ_R]

theorem sumD_rep {b : Nat} {x : BitVec 32} {v : Zq} (h : RepD b x (κ 131 * v)) (hb : b ≤ 8) :
    Rep 1 ((sumD x).extractLsb' 16 16) v := by
  have r := redD_rep h hb
  rw [redD_eq, sat_hi] at r
  exact unR r (κR_mul v)

/-! ## The doublewords -/

theorem Same.zd {ds : List XReg} {s s' : State} (h : Same ds s s') {r : XReg} (hr : r ∉ ds) {j : Nat} (hj : j < 16) :
    s'.zdword r j = s.zdword r j :=
  BitVec.eq_of_toNat_eq (by rw [zdword_toNat, zdword_toNat, h.other r hr _ (by omega_using [hj]), h.other r hr _ (by omega_using [hj])])

/-- `s'` is `s` with the doublewords of `d` set to `v 0` to `v 15`. -/
structure DUpd (s s' : State) (d : XReg) (v : Nat → BitVec 32) : Prop where
  val : ∀ j < 16, s'.zdword d j = v j
  same : Same [d] s s'

theorem wp_dop {o : ZOp} {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {v : Nat → BitVec 32}
    (h : DUpd s (o.exec s) d v) (k : ∀ s', DUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.zop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

theorem dupd_bin (op : ZBinOp) {v : Nat → BitVec 32} (s : State) (d a b : XReg)
    (hf : ∀ j < 16, dword (op.sse.eval (s.zlane a (j / 4)) (s.zlane b (j / 4))) (j % 4) = v j) :
    DUpd s ((ZOp.zbin op d a b).exec s) d v :=
  ⟨fun j hj => by rw [State.zdword, zlane_zbin _ _ _ _ _ _ (by omega_using [hj]), ifp rfl, hf j hj],
    (WUpd.setZ s d fun l => op.sse.eval (s.zlane a l) (s.zlane b l)).same⟩

theorem dupd_add (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin .vpaddd d a b).exec s) d fun j => s.zdword a j + s.zdword b j :=
  dupd_bin .vpaddd s d a b fun _ _ => dword_paddd _ _ (Nat.mod_lt _ (by decide))

theorem dupd_sub (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin .vpsubd d a b).exec s) d fun j => s.zdword a j - s.zdword b j :=
  dupd_bin .vpsubd s d a b fun _ _ => dword_psubd _ _ (Nat.mod_lt _ (by decide))

theorem dupd_madd (s : State) (d a b : XReg) : DUpd s ((ZOp.zbin .vpmaddwd d a b).exec s) d fun j =>
    mulWordsSigned (s.zword a (2 * j)) (s.zword b (2 * j)) + mulWordsSigned (s.zword a (2 * j + 1)) (s.zword b (2 * j + 1)) :=
  dupd_bin .vpmaddwd s d a b fun j _ => by
    simp only [State.zword, show 2 * j / 8 = j / 4 by omega_using [], show (2 * j + 1) / 8 = j / 4 by omega_using [],
      show 2 * j % 8 = 2 * (j % 4) by omega_using [], show (2 * j + 1) % 8 = 2 * (j % 4) + 1 by omega_using []]
    exact dword_pmaddwd _ _ (Nat.mod_lt _ (by decide))

/-! ## A term -/

/-- The sums in `xmm3` and `xmm4`. -/
def Sums (b : Nat) (s : State) (u v : Nat → Zq) : Prop :=
  ∀ d < 16, RepD b (s.zdword .xmm3 d) (κ 131 * u d) ∧ RepD b (s.zdword .xmm4 d) (κ 131 * v d)

theorem lin2 (k a b c d : Zq) : a * (k * b) + c * (k * d) = k * (a * b + c * d) := by grind
theorem lin1 (k a b : Zq) : k * a + k * b = k * (a + b) := by grind

theorem term_ok {g : Reg} {o b : Nat} {first : Bool} {s : State} {x0 x1 y0 y1 z1 u v : Nat → Zq}
    (hA : InRegions (s.rd ++ s.wr) (s.ea (ax g o)) 64) (hB : InRegions (s.rd ++ s.wr) (s.ea (ax g (o + 512))) 64)
    (hx : ∀ d < 16, Near (s.zword .xmm0 (2 * d)) (x0 d) ∧ Near (s.zword .xmm0 (2 * d + 1)) (x1 d))
    (ha : ∀ d < 16, Rep 1 (wordAt s.mem (s.ea (ax g o)) (2 * d)) (κ 131 * y0 d) ∧
      Rep 1 (wordAt s.mem (s.ea (ax g o)) (2 * d + 1)) (κ 131 * z1 d))
    (hb : ∀ d < 16, Rep 1 (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d)) (κ 131 * y1 d) ∧
      Rep 1 (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d + 1)) (κ 131 * y0 d))
    (hb6 : b ≤ 6) (hs : bif first then b = 0 ∧ ∀ d < 16, u d = 0 ∧ v d = 0 else Sums b s u v) :
    WP isa (.block (term g o first)) s fun s' => Same [.xmm1, .xmm2, .xmm3, .xmm4] s s' ∧
      Sums (b + 2) s' (fun d => u d + (x0 d * y0 d + x1 d * z1 d)) fun d => v d + (x0 d * y1 d + x1 d * y0 d) := by
  rw [term, WP.block_append_iff]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm1 (ax g o)] : List Instr))
    (l₂ := ([.vmovdqu32Load .xmm2 (ax g (o + 512))] : List Instr))).mpr (WP.mono (zload_ok hA) fun s1 u1 => ?_)
  have e1 : s1.ea (ax g (o + 512)) = s.ea (ax g (o + 512)) := by simp only [State.ea, ax, u1.gpr]
  refine WP.mono (zload_ok (by rw [e1, u1.rd, u1.wr]; exact hB)) fun s2 u2 => ?_
  have hp : ∀ d < 16, RepD 2 (mulWordsSigned (s2.zword .xmm0 (2 * d)) (s2.zword .xmm1 (2 * d)) +
        mulWordsSigned (s2.zword .xmm0 (2 * d + 1)) (s2.zword .xmm1 (2 * d + 1))) (κ 131 * (x0 d * y0 d + x1 d * z1 d)) ∧
      RepD 2 (mulWordsSigned (s2.zword .xmm0 (2 * d)) (s2.zword .xmm2 (2 * d)) +
        mulWordsSigned (s2.zword .xmm0 (2 * d + 1)) (s2.zword .xmm2 (2 * d + 1))) (κ 131 * (x0 d * y1 d + x1 d * y0 d)) := fun d hd => by
    have h0 : 2 * d < 32 := by omega_using [hd]
    have h1 : 2 * d + 1 < 32 := by omega_using [hd]
    rw [u2.other .xmm0 (by decide) _ h0, u2.other .xmm0 (by decide) _ h1, u1.other .xmm0 (by decide) _ h0, u1.other .xmm0 (by decide) _ h1,
      u2.other .xmm1 (by decide) _ h0, u2.other .xmm1 (by decide) _ h1, u1.val _ h0, u1.val _ h1, u2.val _ h0, u2.val _ h1, e1, u1.mem,
      ← lin2, ← lin2]
    exact ⟨madd_rep (hx d hd).1 (hx d hd).2 (ha d hd).1 (ha d hd).2, madd_rep (hx d hd).1 (hx d hd).2 (hb d hd).1 (hb d hd).2⟩
  have h12 := u1.same.trans u2.same
  cases first with
  | true =>
    refine wp_dop (dupd_madd s2 .xmm3 .xmm0 .xmm1) fun s3 u3 => wp_dop (dupd_madd s3 .xmm4 .xmm0 .xmm2) fun s4 u4 => WP.block_nil ?_
    refine ⟨((h12.trans u3.same).trans u4.same).mono (by simp), fun d hd => ?_⟩
    obtain ⟨rfl, hs⟩ := hs
    have h0 : 2 * d < 32 := by omega_using [hd]
    have h1 : 2 * d + 1 < 32 := by omega_using [hd]
    rw [u4.same.zd (by decide) hd, u3.val d hd, u4.val d hd, u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1,
      u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1]
    simp only [(hs d hd).1, (hs d hd).2, Fin.zero_add]
    exact hp d hd
  | false =>
    refine wp_dop (dupd_madd s2 .xmm1 .xmm0 .xmm1) fun s3 u3 => wp_dop (dupd_madd s3 .xmm2 .xmm0 .xmm2) fun s4 u4 =>
      wp_dop (dupd_add s4 .xmm3 .xmm3 .xmm1) fun s5 u5 => wp_dop (dupd_add s5 .xmm4 .xmm4 .xmm2) fun s6 u6 => WP.block_nil ?_
    refine ⟨((((h12.trans u3.same).trans u4.same).trans u5.same).trans u6.same).mono (by simp), fun d hd => ?_⟩
    have h0 : 2 * d < 32 := by omega_using [hd]
    have h1 : 2 * d + 1 < 32 := by omega_using [hd]
    rw [u6.same.zd (by decide) hd, u5.val d hd, u6.val d hd, u5.same.zd (by decide) hd, u5.same.zd (by decide) hd,
      u4.same.zd (r := .xmm3) (by decide) hd, u4.same.zd (r := .xmm1) (by decide) hd, u4.same.zd (r := .xmm4) (by decide) hd,
      u3.same.zd (r := .xmm3) (by decide) hd, u3.same.zd (r := .xmm4) (by decide) hd,
      u3.val d hd, u4.val d hd, u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1,
      u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1, h12.zd (by decide) hd, h12.zd (by decide) hd, ← lin1 _ (u d), ← lin1 _ (v d)]
    exact ⟨(hs d hd).1.add (hp d hd).1 (by omega_using [hb6]), (hs d hd).2.add (hp d hd).2 (by omega_using [hb6])⟩

theorem upd_or (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vporq d a b).exec s) d fun e => s.zword a e ||| s.zword b e :=
  upd_bin .vporq (f := (· ||| ·)) (fun a b i _ => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [ZBinOp.sse, XBinOp.eval, word, hj]) s d a b

/-- The constants of `sumOut`. -/
structure SumC (s : State) : Prop where
  c13 : ∀ e < 32, s.zword .xmm13 e = W.qinvW
  c14 : ∀ d < 16, s.zword .xmm14 (2 * d) = W.qW ∧ s.zword .xmm14 (2 * d + 1) = 0

theorem sumOut_ok {p : Reg} {b : Nat} {s : State} {u v : Nat → Zq} (hc : SumC s) (hb : b ≤ 8) (hs : Sums b s u v)
    (hw : InRegions s.wr (s.ea (ax p 0)) 64) :
    WP isa (.block (sumOut p)) s fun s' => ∃ s1 : State, ∃ x : BitVec 512, Same [.xmm1, .xmm2, .xmm3, .xmm4] s s1 ∧
      s' = { s1 with mem := s.mem.writeW (s.ea (ax p 0)) x } ∧
      ∀ d < 16, Rep 1 (x.extractLsb' (8 * (2 * (2 * d))) (8 * 2)) (u d) ∧ Rep 1 (x.extractLsb' (8 * (2 * (2 * d + 1))) (8 * 2)) (v d) := by
  refine wp_zop (upd_mullw s .xmm1 .xmm3 .xmm13) fun s1 u1 => wp_zop (upd_mullw s1 .xmm2 .xmm4 .xmm13) fun s2 u2 =>
    wp_dop (dupd_madd s2 .xmm1 .xmm1 .xmm14) fun s3 u3 => wp_dop (dupd_madd s3 .xmm2 .xmm2 .xmm14) fun s4 u4 =>
    wp_dop (dupd_sub s4 .xmm3 .xmm3 .xmm1) fun s5 u5 => wp_dop (dupd_sub s5 .xmm4 .xmm4 .xmm2) fun s6 u6 =>
    wp_zop (upd_rol s6 .xmm3 .xmm3) fun s7 u7 => wp_zop (upd_or s7 .xmm3 .xmm3 .xmm4) fun s8 u8 => ?_
  have h8 : Same [.xmm1, .xmm2, .xmm3, .xmm4] s s8 := (((((((u1.same.trans u2.same).trans u3.same).trans u4.same).trans u5.same).trans
    u6.same).trans u7.same).trans u8.same).mono (by simp)
  have ha : s8.ea (ax p 0) = s.ea (ax p 0) := by simp only [State.ea, ax, h8.gpr]
  refine WP.mono (zstore_ok (by rw [ha, h8.wr]; exact hw)) fun s' h => ⟨s8, s8.zmm .xmm3, h8, by rw [h, ha, h8.mem], fun d hd => ?_⟩
  have h0 : 2 * d < 32 := by omega_using [hd]
  have h1 : 2 * d + 1 < 32 := by omega_using [hd]
  have w : ∀ r, (s.zdword r d).extractLsb' 0 16 = s.zword r (2 * d) := fun r => by
    rw [zdword_word, show 2 * d / 2 = d by omega_using [], show 2 * d % 2 = 0 by omega_using []]
  have d3 : s6.zdword .xmm3 d = sumD (s.zdword .xmm3 d) := by
    rw [u6.same.zd (by decide) hd, u5.val d hd, u4.same.zd (by decide) hd, u3.same.zd (by decide) hd, u2.same.zd (by decide) hd,
      u1.same.zd (by decide) hd, u4.same.zd (by decide) hd, u3.val d hd, u2.other _ (by decide) _ h0, u2.other _ (by decide) _ h0,
      u2.other _ (by decide) _ h1, u2.other _ (by decide) _ h1, u1.other .xmm14 (by decide) _ h0, u1.other .xmm14 (by decide) _ h1,
      (hc.c14 d hd).1, (hc.c14 d hd).2, mulWordsSigned_zero, u1.val _ h0, hc.c13 _ h0, sumD, w]
    exact congrArg _ (BitVec.add_zero _)
  have d4 : s6.zdword .xmm4 d = sumD (s.zdword .xmm4 d) := by
    rw [u6.val d hd, u5.same.zd (by decide) hd, u5.same.zd (by decide) hd, u4.same.zd (by decide) hd, u3.same.zd (by decide) hd,
      u2.same.zd (by decide) hd, u1.same.zd (by decide) hd, u4.val d hd, u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h0,
      u3.same.other _ (by decide) _ h1, u3.same.other _ (by decide) _ h1, u2.other .xmm14 (by decide) _ h0, u2.other .xmm14 (by decide) _ h1,
      u1.other .xmm14 (by decide) _ h0, u1.other .xmm14 (by decide) _ h1, (hc.c14 d hd).1, (hc.c14 d hd).2, mulWordsSigned_zero,
      u2.val _ h0, u1.other .xmm4 (by decide) _ h0, u1.other .xmm13 (by decide) _ h0, hc.c13 _ h0, sumD, w]
    exact congrArg _ (BitVec.add_zero _)
  rw [zmm_word _ _ h0, zmm_word _ _ h1, u8.val _ h0, u8.val _ h1, u7.val _ h0, u7.val _ h1, u7.other .xmm4 (by decide) _ h0,
    u7.other .xmm4 (by decide) _ h1, show 2 * d + 1 - 2 * (2 * d % 2) = 2 * d + 1 by omega_using [],
    show 2 * d + 1 + 1 - 2 * ((2 * d + 1) % 2) = 2 * d by omega_using []]
  simp only [zdword_word, show 2 * d / 2 = d by omega_using [], show (2 * d + 1) / 2 = d by omega_using [],
    show 2 * d % 2 = 0 by omega_using [], show (2 * d + 1) % 2 = 1 by omega_using [], d3, d4, Nat.mul_zero, Nat.mul_one, sumD_lo,
    BitVec.or_zero, BitVec.zero_or]
  exact ⟨sumD_rep (hs d hd).1 hb, sumD_rep (hs d hd).2 hb⟩

/-! ## The terms of a row -/

theorem ea_ax {s : State} {b : Nat} (hr : s.gpr .rax = BitVec.ofNat 64 (64 * b)) (g : Reg) (o : Nat) :
    s.ea (ax g o) = s.gpr g + BitVec.ofNat 64 (o + 64 * b) := by
  simp only [State.ea, ax, hr]
  rw [show BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o from BitVec.ofInt_natCast .., show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.mul_one,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

theorem wordAt_off (m : Mem) (p : Addr) (o i : Nat) : wordAt m (p + BitVec.ofNat 64 (2 * o)) i = wordAt m p (o + i) := by
  rw [wordAt, wordAt, wAddr, wAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- The partial sums of a row. -/
structure Acc (f g acc : Nat → Poly) (k : Nat) : Prop where
  zero : acc 0 = Spec.MlKem.zero
  succ : ∀ j < k, acc (j + 1) = Spec.MlKem.add (acc j) (multiplyNTTs (f j) (g j))

theorem Acc.get {f g acc : Nat → Poly} {k n b d : Nat} (hA : Acc f g acc k) (hn : n < k) (hb : b < 8) (hd : d < 16) :
    (acc (n + 1))[32 * b + 2 * d]! = (acc n)[32 * b + 2 * d]! + ((f n)[32 * b + 2 * d]! * (g n)[32 * b + 2 * d]! +
      (f n)[32 * b + 2 * d + 1]! * (gamma (16 * b + d) * (g n)[32 * b + 2 * d + 1]!)) ∧
    (acc (n + 1))[32 * b + 2 * d + 1]! = (acc n)[32 * b + 2 * d + 1]! + ((f n)[32 * b + 2 * d]! * (g n)[32 * b + 2 * d + 1]! +
      (f n)[32 * b + 2 * d + 1]! * (g n)[32 * b + 2 * d]!) := by
  have hi : 16 * b + d < 128 := by omega_using [hb, hd]
  have m0 := multiplyNTTs_even (f n) (g n) hi
  have m1 := multiplyNTTs_odd (f n) (g n) hi
  rw [show 2 * (16 * b + d) = 32 * b + 2 * d by omega_using []] at m0 m1
  rw [hA.succ n hn, add_get _ _ (by rw [n_eq]; omega_using [hi]), add_get _ _ (by rw [n_eq]; omega_using [hi]), m0, m1]
  refine ⟨?_, rfl⟩
  generalize (f n)[32 * b + 2 * d]! = a, (f n)[32 * b + 2 * d + 1]! = c, (g n)[32 * b + 2 * d]! = e, (g n)[32 * b + 2 * d + 1]! = h
  grind

abbrev tmps : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4]

/-- `ld` puts register `b` of `f` in `xmm0`. -/
def LdOk (ld : List Instr) (f : Poly) (b : Nat) (s : State) : Prop := ∀ s1, Same tmps s s1 →
  WP isa (.block ld) s1 fun s2 => Same [.xmm0, .xmm1, .xmm2] s1 s2 ∧ ∀ e < 32, Near (s2.zword .xmm0 e) f[32 * b + e]!

/-- A doubleword of the factor's first half. -/
theorem fac_a {m : Mem} {p : Addr} {G : Poly} (hG : Fac m p G) {b d : Nat} (hb : b < 8) (hd : d < 16) :
    Rep 1 (wordAt m p (32 * b + 2 * d)) (κ 131 * G[32 * b + 2 * d]!) ∧
    Rep 1 (wordAt m p (32 * b + (2 * d + 1))) (κ 131 * (gamma (16 * b + d) * G[32 * b + 2 * d + 1]!)) := by
  have g0 := (hG (32 * b + 2 * d) (by omega_using [hb, hd])).1
  have g1 := (hG (32 * b + 2 * d + 1) (by omega_using [hb, hd])).1
  rw [show (32 * b + 2 * d) % 2 = 0 by omega_using [], show Nat.beq 0 0 = true from rfl, Bool.cond_true] at g0
  rw [show (32 * b + 2 * d + 1) % 2 = 1 by omega_using [], show (32 * b + 2 * d + 1) / 2 = 16 * b + d by omega_using [],
    show Nat.beq 1 0 = false from rfl, Bool.cond_false, κ_pair (by omega_using [hb, hd]), zq_mul_assoc] at g1
  exact ⟨g0, g1⟩

/-- One of its second half. -/
theorem fac_b {m : Mem} {p : Addr} {G : Poly} (hG : Fac m p G) {b d : Nat} (hb : b < 8) (hd : d < 16) :
    Rep 1 (wordAt m p (256 + 32 * b + 2 * d)) (κ 131 * G[32 * b + 2 * d + 1]!) ∧
    Rep 1 (wordAt m p (256 + 32 * b + (2 * d + 1))) (κ 131 * G[32 * b + 2 * d]!) := by
  have g0 := (hG (32 * b + 2 * d) (by omega_using [hb, hd])).2
  have g1 := (hG (32 * b + 2 * d + 1) (by omega_using [hb, hd])).2
  rw [show 32 * b + 2 * d + 1 - 2 * ((32 * b + 2 * d) % 2) = 32 * b + 2 * d + 1 by omega_using [], ← Nat.add_assoc] at g0
  rw [show 32 * b + 2 * d + 1 + 1 - 2 * ((32 * b + 2 * d + 1) % 2) = 32 * b + 2 * d by omega_using [],
    show 256 + (32 * b + 2 * d + 1) = 256 + 32 * b + (2 * d + 1) by omega_using []] at g1
  exact ⟨g0, g1⟩

theorem terms_ok {ld : Nat → List Instr} {f g acc : Nat → Poly} {k b : Nat} (hk : k ≤ 4) (hb : b < 8) (hA : Acc f g acc k) {s : State}
    (hr : s.gpr .rax = BitVec.ofNat 64 (64 * b)) (hg : ∀ j < k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (g j))
    (hc : Covers [⟨s.gpr .r8, 1024 * k⟩] (s.rd ++ s.wr)) (hl : ∀ j < k, LdOk (ld j) (f j) b s) : ∀ {n : Nat}, n ≤ k →
    WP isa (.block ((List.range n).flatMap fun j => ld j ++ term .r8 (1024 * j) (j == 0))) s fun s' => Same tmps s s' ∧
      (n ≠ 0 → Sums (2 * n) s' (fun d => (acc n)[32 * b + 2 * d]!) fun d => (acc n)[32 * b + 2 * d + 1]!)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (terms_ok hk hb hA hr hg hc hl (Nat.le_of_succ_le hn)) fun s1 ⟨h1, v1⟩ => ?_
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (hl n hn s1 h1) fun s2 ⟨h2, v2⟩ => ?_
    have h12 : Same tmps s s2 := (h1.trans h2).mono (by decide)
    have hr2 : s2.gpr .rax = BitVec.ofNat 64 (64 * b) := by rw [h12.gpr]; exact hr
    have eA : s2.ea (ax .r8 (1024 * n)) = s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * (32 * b)) := by
      rw [ea_ax hr2, h12.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * (32 * b) = 64 * b by omega_using []]
    have eB : s2.ea (ax .r8 (1024 * n + 512)) = s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * (256 + 32 * b)) := by
      rw [ea_ax hr2, h12.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * n + 512 + 64 * b = 1024 * n + 2 * (256 + 32 * b) by omega_using []]
    have hin : ∀ o, o ≤ 480 → InRegions (s2.rd ++ s2.wr) (s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * o)) 64 := fun o ho => by
      rw [h12.rd, h12.wr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hn, ho]) (by omega_using [hn, hk, ho])⟩
    have hG := hg n hn
    refine WP.mono (term_ok (b := 2 * n) (u := fun d => (acc n)[32 * b + 2 * d]!) (v := fun d => (acc n)[32 * b + 2 * d + 1]!)
      (x0 := fun d => (f n)[32 * b + 2 * d]!) (x1 := fun d => (f n)[32 * b + 2 * d + 1]!)
      (y0 := fun d => (g n)[32 * b + 2 * d]!) (y1 := fun d => (g n)[32 * b + 2 * d + 1]!)
      (z1 := fun d => gamma (16 * b + d) * (g n)[32 * b + 2 * d + 1]!)
      (by rw [eA]; exact hin _ (by omega_using [hb])) (by rw [eB]; exact hin _ (by omega_using [hb]))
      (fun d hd => ⟨v2 _ (by omega_using [hd]), v2 _ (by omega_using [hd])⟩) (fun d hd => ?_) (fun d hd => ?_) (by omega_using [hn, hk]) ?_)
      fun s3 ⟨h3, v3⟩ => ⟨(h12.trans h3).mono (by decide), fun _ d hd => ?_⟩
    · rw [eA, h12.mem, wordAt_off, wordAt_off]; exact fac_a hG hb hd
    · rw [eB, h12.mem, wordAt_off, wordAt_off]; exact fac_b hG hb hd
    · by_cases h0 : n = 0
      · subst h0
        refine ⟨rfl, fun d hd => ?_⟩
        rw [hA.zero]
        exact ⟨zero_get (by rw [n_eq]; omega_using [hb, hd]), zero_get (by rw [n_eq]; omega_using [hb, hd])⟩
      · rw [beq_false_of_ne h0]
        intro d hd
        rw [h2.zd (by decide) hd, h2.zd (by decide) hd]
        exact v1 h0 d hd
    · have a0 := hA.get hn hb hd
      change RepD _ _ (κ 131 * (acc (n + 1))[32 * b + 2 * d]!) ∧ RepD _ _ (κ 131 * (acc (n + 1))[32 * b + 2 * d + 1]!)
      rw [a0.1, a0.2]
      exact v3 d hd

/-! ## General registers -/

/-- `s'` is `s` with `v` in `r`, and other flags. -/
structure One (r : Reg) (v : BitVec 64) (s s' : State) : Prop where
  val : s'.gpr r = v
  keep : Keep [r] s s'
  mem : s'.mem = s.mem
  zw : ∀ r e, s'.zword r e = s.zword r e
  syms : s'.syms = s.syms

theorem add_ok (s : State) (r : Reg) {c : Nat} (hc : c < 2 ^ 31) :
    WP isa (.block [.alu .add r (.imm (BitVec.ofNat 32 c))]) s (One r (s.gpr r + BitVec.ofNat 64 c) s) := by
  rw [← sx_ofNat hc]
  vrunm
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem sub_ok (s : State) (r : Reg) {c : Nat} (hc : c < 2 ^ 31) :
    WP isa (.block [.alu .sub r (.imm (BitVec.ofNat 32 c))]) s (One r (s.gpr r - BitVec.ofNat 64 c) s) := by
  rw [← sx_ofNat hc]
  vrunm
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem dec_ok (s : State) (r : Reg) : WP isa (.block [.alu .sub r (.imm 1)]) s fun s' =>
    One r (s.gpr r - 1) s s' ∧ s'.zf = some (s.gpr r - 1 == 0) := by
  vrunm
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem one_of (s : State) (r : Reg) (v : BitVec 64) : One r v s (s.setReg r v) :=
  ⟨by rw [RegUpd.gpr_setReg, ifp rfl], ⟨fun r' hr => by rw [RegUpd.gpr_setReg, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem mov_ok (s : State) (r r' : Reg) : WP isa (.block [.mov r (.reg r')]) s (One r (s.gpr r') s) :=
  WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

theorem cnt_ok (s : State) (r : Reg) {n : Nat} (hn : n < 256) :
    WP isa (.block [.mov32 r (.imm (BitVec.ofNat 32 n))]) s (One r (BitVec.ofNat 64 n) s) := by
  have h : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hn]
  rw [← h]
  exact WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

theorem add2_ok (s : State) (r r' : Reg) {c c' : Nat} (hc : c < 2 ^ 31) (hc' : c' < 2 ^ 31) :
    WP isa (.block [.alu .add r (.imm (BitVec.ofNat 32 c)), .alu .add r' (.imm (BitVec.ofNat 32 c'))]) s fun s' =>
      ∃ s1, One r (s.gpr r + BitVec.ofNat 64 c) s s1 ∧ One r' (s1.gpr r' + BitVec.ofNat 64 c') s1 s' :=
  (WP.block_append_iff (M := isa) (l₁ := ([.alu .add r (.imm (BitVec.ofNat 32 c))] : List Instr))).mpr
    (WP.mono (add_ok s r hc) fun s1 o1 => WP.mono (add_ok s1 r' hc') fun _ o2 => ⟨s1, o1, o2⟩)

/-- A counted loop. -/
theorem count_ok {cnt : Reg} {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) {c : Prog isa} (I : Nat → State → Prop)
    (hI : ∀ i v s s', One cnt v s s' → I i s → I i s')
    (hc : ∀ i < n, ∀ s, I i s → ∀ {Q}, (∀ s1 s', I (i + 1) s1 → s1.gpr cnt = s.gpr cnt → One cnt (s1.gpr cnt - 1) s1 s' →
      s'.zf = some (s1.gpr cnt - 1 == 0) → Q s') → WP isa c s Q) {s : State} (h0 : I 0 s) :
    WP isa (.seq (.block [.mov32 cnt (.imm (BitVec.ofNat 32 n))]) (.loop c .ne)) s (I n) := by
  refine WP.seq (WP.mono (cnt_ok s cnt hn') fun s1 o => ?_)
  refine wp_countdown (N := n) (by omega_using [hn']) hn I (fun i hi s2 h2 _ => hc i hi s2 h2 fun s3 s' h3 e3 o3 z3 => ?_) (fun _ h => h)
    (hI _ _ _ _ o h0) o.val
  rw [← e3]
  exact ⟨hI _ _ _ _ o3 h3, o3.val, z3⟩

theorem rcxLoop_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) {body : List Instr} (I : Nat → State → Prop)
    (hI : ∀ i v s s', One .rcx v s s' → I i s → I i s')
    (hc : ∀ i < n, ∀ s, I i s → WP isa (.block body) s fun s' => I (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx) {s : State} (h0 : I 0 s) :
    WP isa (rcxLoop n body) s (I n) :=
  count_ok hn hn' I hI (fun i hi s hs _ hQ => WP.block_append_iff.mpr (WP.mono (hc i hi s hs) fun s1 ⟨h1, e1⟩ =>
    WP.mono (dec_ok s1 .rcx) fun s2 ⟨o, z⟩ => hQ s1 s2 h1 e1 o z)) h0

theorem r10Loop_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) {c : Prog isa} (I : Nat → State → Prop)
    (hI : ∀ i v s s', One .r10 v s s' → I i s → I i s')
    (hc : ∀ i < n, ∀ s, I i s → WP isa c s fun s' => I (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10) {s : State} (h0 : I 0 s) :
    WP isa (r10Loop n c) s (I n) :=
  count_ok hn hn' I hI (fun i hi s hs _ hQ => WP.seq (WP.mono (hc i hi s hs) fun s1 ⟨h1, e1⟩ =>
    WP.mono (dec_ok s1 .r10) fun s2 ⟨o, z⟩ => hQ s1 s2 h1 e1 o z)) h0

/-! ## A row -/

theorem Fac.frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (pR p).Disjoint r) {G : Poly}
    (h : Fac m p G) : Fac m' p G := fun i hi => by
  rw [wordAt_frame hf hd (by omega_using [hi]), wordAt_frame hf hd (by omega_using [hi])]; exact h i hi

/-- After `i` registers of the row `S` at `rdi`, from `s₀`; `rdx` is `D i`. -/
structure RInv (s₀ : State) (D : Nat → Addr) (S : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx] s₀ s
  syms : s.syms = s₀.syms
  rax : s.gpr .rax = BitVec.ofNat 64 (64 * i)
  rdx : s.gpr .rdx = D i
  vec : ∀ r, r ∉ tmps → ∀ e < 32, s.zword r e = s₀.zword r e
  frame : Frame [pR (s₀.gpr .rdi)] s₀.mem s.mem
  done : ∀ j < 32 * i, Rep 1 (wordAt s.mem (s₀.gpr .rdi) j) S[j]!

theorem RInv.one {s₀ : State} {D : Nat → Addr} {S : Poly} {i i' : Nat} {s s' : State} {r : Reg} {v : BitVec 64} (h : RInv s₀ D S i s)
    (o : One r v s s') (hr : r ∈ [Reg.rax, .rcx, .rdx]) (ha : s'.gpr .rax = BitVec.ofNat 64 (64 * i')) (hd : s'.gpr .rdx = D i')
    (hi : i' ≤ i) : RInv s₀ D S i' s' where
  keep := (h.keep.trans o.keep).mono (by
    intro r' hr'; rcases List.mem_append.mp hr' with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hr)
  syms := o.syms.trans h.syms
  rax := ha
  rdx := hd
  vec r hr e he := by rw [o.zw]; exact h.vec r hr e he
  frame := by rw [o.mem]; exact h.frame
  done j hj := by rw [o.mem]; exact h.done j (by omega_using [hj, hi])

theorem rowLoop_ok {ld : Nat → List Instr} {ex : List Instr} {f g acc : Nat → Poly} {D : Nat → Addr} {k : Nat} (hk : k ≤ 4) (hk0 : k ≠ 0)
    (hA : Acc f g acc k) {s₀ : State} (hD : s₀.gpr .rdx = D 0) (hc : SumC s₀)
    (hg : ∀ j < k, Fac s₀.mem (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (g j))
    (hgd : ∀ j < k, (pR (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j))).Disjoint (pR (s₀.gpr .rdi)))
    (hgc : Covers [⟨s₀.gpr .r8, 1024 * k⟩] (s₀.rd ++ s₀.wr)) (hw : Covers [pR (s₀.gpr .rdi)] s₀.wr)
    (hl : ∀ i < 8, ∀ s, RInv s₀ D (acc k) i s → ∀ j < k, LdOk (ld j) (f j) i s)
    (hex : ∀ i < 8, ∀ s, s.gpr .rdx = D i → WP isa (.block ex) s fun s' => One .rdx (D (i + 1)) s s') :
    WP isa (rowLoop ((List.range k).flatMap (fun j => ld j ++ term .r8 (1024 * j) (j == 0)) ++ sumOut .rdi ++ ex)) s₀ fun s =>
      RInv s₀ D (acc k) 8 s := by
  refine WP.seq (WP.mono (cnt_ok s₀ .rax (n := 0) (by decide)) fun s1 o => ?_)
  have h0 : RInv s₀ D (acc k) 0 s1 := {
    keep := o.keep.mono (by simp), syms := o.syms, rax := o.val, rdx := by rw [o.keep.gpr (by decide)]; exact hD,
    vec := fun r _ e _ => o.zw r e, frame := by rw [o.mem]; exact Frame.refl _ _, done := fun j hj => absurd hj (Nat.not_lt_zero _) }
  refine rcxLoop_ok (by decide) (by decide) (RInv s₀ D (acc k)) (fun i v s s' o h => h.one o (by decide) (by
    rw [o.keep.gpr (by decide)]; exact h.rax) (by rw [o.keep.gpr (by decide)]; exact h.rdx) (Nat.le_refl _)) (fun i hi s h => ?_) h0
  have g8 : s.gpr .r8 = s₀.gpr .r8 := h.keep.gpr (by decide)
  have gdi : s.gpr .rdi = s₀.gpr .rdi := h.keep.gpr (by decide)
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (terms_ok hk hi hA h.rax (fun j hj => by
    rw [g8]; exact (hg j hj).frame h.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact hgd j hj)
    (by rw [g8, h.keep.2.1, h.keep.2.2]; exact hgc) (hl i hi s h) (Nat.le_refl k)) fun s1 ⟨h1, v1⟩ => ?_
  have ea1 : s1.ea (ax .rdi 0) = s₀.gpr .rdi + BitVec.ofNat 64 (64 * i) := by
    rw [ea_ax (by rw [h1.gpr]; exact h.rax), h1.gpr, gdi, Nat.zero_add]
  have hin : (pR (s₀.gpr .rdi)).Contains (s₀.gpr .rdi + BitVec.ofNat 64 (64 * i)) 64 :=
    Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  refine WP.mono (sumOut_ok (s := s1) (b := 2 * k) ?_ (by omega_using [hk]) (v1 hk0) ?_) fun s2 ⟨s3, x, h3, e2, hx⟩ => ?_
  · refine ⟨fun e he => ?_, fun d hd => ⟨?_, ?_⟩⟩
    · rw [h1.other _ (by decide) e he, h.vec _ (by decide) e he]; exact hc.c13 e he
    · rw [h1.other _ (by decide) _ (by omega_using [hd]), h.vec _ (by decide) _ (by omega_using [hd])]; exact (hc.c14 d hd).1
    · rw [h1.other _ (by decide) _ (by omega_using [hd]), h.vec _ (by decide) _ (by omega_using [hd])]; exact (hc.c14 d hd).2
  · rw [ea1, h1.wr, h.keep.2.2]; exact hw _ _ ⟨_, List.mem_singleton_self _, hin⟩
  rw [ea1, h1.mem] at e2
  have h13 : Same tmps s s3 := (h1.trans h3).mono (by decide)
  have z2 : ∀ r e, s2.zword r e = s3.zword r e := fun r e => by rw [e2]; rfl
  have g2 : s2.gpr = s.gpr := by rw [e2]; exact h13.gpr
  have m2 : s2.mem = s.mem.writeW (s₀.gpr .rdi + BitVec.ofNat 64 (64 * i)) x := by rw [e2]
  have k2 : s2.rd = s.rd ∧ s2.wr = s.wr ∧ s2.syms = s.syms := by rw [e2]; exact ⟨h13.rd, h13.wr, h13.syms⟩
  clear e2
  refine WP.mono (hex i hi s2 (by rw [g2]; exact h.rdx)) fun s4 o4 => ?_
  refine WP.mono (add_ok s4 .rax (c := 64) (by decide)) fun s5 o5 => ⟨?_, by
    rw [o5.keep.gpr (by decide), o4.keep.gpr (by decide), g2]⟩
  refine {
    keep := ((((h.keep.trans (show Keep [] s s2 from ⟨fun r _ => by rw [g2], k2.1, k2.2.1⟩)).trans o4.keep).trans o5.keep)).mono (by decide)
    syms := by rw [o5.syms, o4.syms, k2.2.2, h.syms]
    rax := by
      rw [o5.val, o4.keep.gpr (by decide), g2, h.rax, ← BitVec.ofNat_add, Nat.mul_succ]
    rdx := by rw [o5.keep.gpr (by decide), o4.val]
    vec := fun r hr e he => by rw [o5.zw, o4.zw, z2, h13.other r hr e he, h.vec r hr e he]
    frame := by
      rw [o5.mem, o4.mem, m2]; exact h.frame.writeW (List.mem_singleton_self _) x hin
    done := fun j hj => ?_ }
  rw [o5.mem, o4.mem, m2, wordAt_write512 _ _ (by omega_using [hi]) _ (by omega_using [hi, hj])]
  split
  · rename_i hji
    have w := hx (j % 32 / 2) (by omega_using [])
    rcases (by omega_using [] : j % 2 = 0 ∨ j % 2 = 1) with h' | h'
    · have w := w.1
      rw [show 2 * (j % 32 / 2) = j % 32 by omega_using [h'], show 32 * i + j % 32 = j by omega_using [hji]] at w
      exact w
    · have w := w.2
      rw [show 2 * (j % 32 / 2) + 1 = j % 32 by omega_using [h'], show 32 * i + 2 * (j % 32 / 2) + 1 = j by omega_using [hji, h']] at w
      exact w
  · rename_i hji
    exact h.done j (by omega_using [hj, hji])

/-! ## What holds throughout a function -/

/-- `s₀` with other values in the registers `rs` and the memory `W`, the address of the table, and `q`. -/
structure Base (rs : List Reg) (W : List Region) (s₀ s : State) : Prop where
  keep : Keep rs s₀ s
  frame : Frame W s₀.mem s.mem
  r9 : s.gpr .r9 = s.syms zTbl
  q : ∀ e < 32, s.zword .xmm15 e = 3329#16

section
variable {rs : List Reg} {W : List Region} {s₀ s s' : State}

theorem Base.one (h : Base rs W s₀ s) {r : Reg} {v : BitVec 64} (o : One r v s s') (hr : r ∈ rs) (h9 : r ≠ .r9) : Base rs W s₀ s' where
  keep := (h.keep.trans o.keep).mono fun r' hr' => (List.mem_append.mp hr').elim id fun h => by rw [List.mem_singleton.mp h]; exact hr
  frame := by rw [o.mem]; exact h.frame
  r9 := by rw [o.keep.gpr (by simpa using Ne.symm h9), o.syms]; exact h.r9
  q e he := by rw [o.zw]; exact h.q e he

theorem Base.same (h : Base rs W s₀ s) {ds : List XReg} (u : Same ds s s') (hd : .xmm15 ∉ ds) : Base rs W s₀ s' where
  keep := (h.keep.trans (show Keep [] s s' from ⟨fun r _ => by rw [u.gpr], u.rd, u.wr⟩)).mono (by simp)
  frame := by rw [u.mem]; exact h.frame
  r9 := by rw [u.gpr, u.syms]; exact h.r9
  q e he := by rw [u.other _ hd e he]; exact h.q e he

theorem Base.kept (h : Base rs W s₀ s) {o : Addr} (K : Kept o s s') (ho : ∃ r ∈ W, Region.Sub (pR o) r) : Base rs W s₀ s' where
  keep := (h.keep.trans (show Keep [] s s' from ⟨fun r _ => by rw [K.gpr], K.rd, K.wr⟩)).mono (by simp)
  frame := h.frame.trans (K.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ho)
  r9 := by rw [K.gpr, K.syms]; exact h.r9
  q := K.q

end

/-! ## The first factors -/

theorem ld16_ok {s : State} {i o : Nat} {P : Addr} {f : Poly} {r : Reg} (hi : i < 8) (hr : s.gpr .rax = BitVec.ofNat 64 (64 * i))
    (hP : s.gpr r + BitVec.ofNat 64 o = P) (hc : Covers [⟨P, 512⟩] (s.rd ++ s.wr)) (hf : ∀ e < 256, (wordAt s.mem P e).toNat = (f[e]!).val) :
    LdOk [.vmovdqu32Load .xmm0 (ax r o)] f i s := fun s1 h1 => by
  have ea1 : s1.ea (ax r o) = P + BitVec.ofNat 64 (2 * (32 * i)) := by
    rw [ea_ax (by rw [h1.gpr]; exact hr), h1.gpr, BitVec.ofNat_add, ← BitVec.add_assoc, hP, show 2 * (32 * i) = 64 * i by omega_using []]
  refine WP.mono (zload_ok (by
    rw [ea1, h1.rd, h1.wr]
    exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩)) fun s2 u2 =>
      ⟨u2.same.mono (by decide), fun e he => ?_⟩
  rw [u2.val e he, ea1, h1.mem, wordAt_off]
  exact .of_can (hf _ (by omega_using [hi, he]))

/-- The indices of `pack`. -/
structure PackC (s : State) : Prop where
  c11 : ∀ d < 16, s.zword .xmm11 (2 * d) = BitVec.ofNat 16 (2 * d) ∧ s.zword .xmm11 (2 * d + 1) = 0
  c12 : ∀ d < 16, s.zword .xmm12 (2 * d) = BitVec.ofNat 16 (2 * d + 1) ∧ s.zword .xmm12 (2 * d + 1) = 0

theorem pack_ok {s : State} {i o : Nat} {T P : Addr} {f : Poly} (hi : i < 8) (hp : PackC s) (hr : s.gpr .rax = BitVec.ofNat 64 (64 * i))
    (hT : s.gpr .rdx = T + BitVec.ofNat 64 (64 * i)) (hP : T + BitVec.ofNat 64 o = P) (hc : Covers [pR P] (s.rd ++ s.wr)) (hf : PolyIs s.mem P f) :
    LdOk (pack o) f i s := fun s1 h1 => by
  have hr1 : s1.gpr .rax = BitVec.ofNat 64 (64 * i) := by rw [h1.gpr]; exact hr
  have ea1 : s1.ea (ax .rdx o) = P + BitVec.ofNat 64 (2 * (64 * i)) := by
    rw [ea_ax hr1, h1.gpr, hT, ← hP, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 64 * i + (o + 64 * i) = o + 2 * (64 * i) by omega_using []]
  have ea2 : s1.ea (ax .rdx (o + 64)) = P + BitVec.ofNat 64 (2 * (64 * i + 32)) := by
    rw [ea_ax hr1, h1.gpr, hT, ← hP, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 64 * i + (o + 64 + 64 * i) = o + 2 * (64 * i + 32) by omega_using []]
  have hin : ∀ j, j ≤ 480 → InRegions (s1.rd ++ s1.wr) (P + BitVec.ofNat 64 (2 * j)) 64 := fun j hj => by
    rw [h1.rd, h1.wr]
    exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm0 (ax .rdx o)] : List Instr))
    (l₂ := ([.vmovdqu32Load .xmm2 (ax .rdx (o + 64)), zmov .xmm1 .xmm0, .zop (.vpermt2d .xmm1 .xmm12 .xmm2),
      .zop (.vpermt2d .xmm0 .xmm11 .xmm2), .zop (.vprold .xmm1 .xmm1 16), zb .vporq .xmm0 .xmm0 .xmm1] : List Instr))).mpr
    (WP.mono (zload_ok (by rw [ea1]; exact hin _ (by omega_using [hi]))) fun s2 u2 => ?_)
  have ea2' : s2.ea (ax .rdx (o + 64)) = s1.ea (ax .rdx (o + 64)) := by simp only [State.ea, ax, u2.gpr]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm2 (ax .rdx (o + 64))] : List Instr))
    (l₂ := ([zmov .xmm1 .xmm0, .zop (.vpermt2d .xmm1 .xmm12 .xmm2),
      .zop (.vpermt2d .xmm0 .xmm11 .xmm2), .zop (.vprold .xmm1 .xmm1 16), zb .vporq .xmm0 .xmm0 .xmm1] : List Instr))).mpr
    (WP.mono (zload_ok (by rw [ea2', ea2, u2.rd, u2.wr]; exact hin _ (by omega_using [hi]))) fun s3 u3 => ?_)
  refine wp_zop (upd_mov s3 .xmm1 .xmm0) fun s4 u4 => wp_zop (upd_perm s4 .xmm1 .xmm12 .xmm2) fun s5 u5 =>
    wp_zop (upd_perm s5 .xmm0 .xmm11 .xmm2) fun s6 u6 => wp_zop (upd_rol s6 .xmm1 .xmm1) fun s7 u7 =>
    wp_zop (upd_or s7 .xmm0 .xmm0 .xmm1) fun s8 u8 => WP.block_nil
      ⟨((((((u2.same.trans u3.same).trans u4.same).trans u5.same).trans u6.same).trans u7.same).trans u8.same).mono (by decide), fun e he => ?_⟩
  have w0 : ∀ t < 32, s3.zword .xmm0 t = wordAt s.mem P (64 * i + t) := fun t ht => by
    rw [u3.other _ (by decide) t ht, u2.val t ht, ea1, wordAt_off, h1.mem]
  have w2 : ∀ t < 32, s3.zword .xmm2 t = wordAt s.mem P (64 * i + (32 + t)) := fun t ht => by
    rw [u3.val t ht, ea2', ea2, wordAt_off, u2.mem, h1.mem, Nat.add_assoc]
  have c : ∀ r ∈ [XReg.xmm11, .xmm12], ∀ e < 32, s3.zword r e = s.zword r e := fun r hr e he => by
    rw [u3.other r (by rintro rfl; revert hr; decide) e he, u2.other r (by rintro rfl; revert hr; decide) e he,
      h1.other r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide) e he]
  have pw : ∀ n < 32, (wordAt s.mem P (64 * i + 2 * n)).toNat = (f[32 * i + n]!).val ∧ wordAt s.mem P (64 * i + (2 * n + 1)) = 0 := fun n hn => by
    have h := coeffAt_words s.mem P (32 * i + n)
    have hv : (f[32 * i + n]!).val < 3329 := (f[32 * i + n]!).isLt
    rw [polyIs_toNat hf (by rw [n_eq]; omega_using [hi, hn]), show 2 * (32 * i + n) = 64 * i + 2 * n by omega_using []] at h
    refine ⟨by omega_using [h, hv], BitVec.eq_of_toNat_eq ?_⟩
    rw [← Nat.add_assoc]
    change (wordAt s.mem P (64 * i + 2 * n + 1)).toNat = 0
    omega_using [h, hv]
  have x1 : ∀ e < 32, s5.zword .xmm1 e = wordAt s.mem P (64 * i + (2 * (2 * (e / 2) + 1) + e % 2)) := fun e he => by
    have h := hp.c12 (e / 2) (by omega_using [he])
    rw [← c _ (by decide) _ (by omega_using [he]), ← c _ (by decide) _ (by omega_using [he])] at h
    rw [u5.val e he, perm_word (k := 2 * (e / 2) + 1) (by rw [u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.1)
      (by rw [u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.2) (by omega_using [he])]
    split
    · rename_i h'; rw [u4.val _ (by omega_using [h']), w0 _ (by omega_using [h'])]
    · rename_i h'
      rw [u4.other _ (by decide) _ (by omega_using [he]), w2 _ (by omega_using [he]),
        show 32 + (2 * (2 * (e / 2) + 1 - 16) + e % 2) = 2 * (2 * (e / 2) + 1) + e % 2 by omega_using [h']]
  have x0 : ∀ e < 32, s6.zword .xmm0 e = wordAt s.mem P (64 * i + (2 * (2 * (e / 2)) + e % 2)) := fun e he => by
    have h := hp.c11 (e / 2) (by omega_using [he])
    rw [← c _ (by decide) _ (by omega_using [he]), ← c _ (by decide) _ (by omega_using [he])] at h
    rw [u6.val e he, perm_word (k := 2 * (e / 2)) (by
        rw [u5.other _ (by decide) _ (by omega_using [he]), u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.1)
      (by rw [u5.other _ (by decide) _ (by omega_using [he]), u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.2)
      (by omega_using [he])]
    split
    · rename_i h'
      rw [u5.other _ (by decide) _ (by omega_using [h']), u4.other _ (by decide) _ (by omega_using [h']), w0 _ (by omega_using [h'])]
    · rename_i h'
      rw [u5.other _ (by decide) _ (by omega_using [he]), u4.other _ (by decide) _ (by omega_using [he]), w2 _ (by omega_using [he]),
        show 32 + (2 * (2 * (e / 2) - 16) + e % 2) = 2 * (2 * (e / 2)) + e % 2 by omega_using [h']]
  refine .of_can ?_
  rw [u8.val e he, u7.other .xmm0 (by decide) e he, u7.val e he, x0 e he, u6.other .xmm1 (by decide) _ (by omega_using [he]), x1 _ (by omega_using [he])]
  rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h
  · rw [show 64 * i + (2 * (2 * (e / 2)) + e % 2) = 64 * i + 2 * e by omega_using [h],
      show 64 * i + (2 * (2 * ((e + 1 - 2 * (e % 2)) / 2) + 1) + (e + 1 - 2 * (e % 2)) % 2) = 64 * i + (2 * (e + 1) + 1) by omega_using [h],
      (pw (e + 1) (by omega_using [he, h])).2]
    exact (congrArg BitVec.toNat (BitVec.or_zero ..)).trans (pw e he).1
  · rw [show 64 * i + (2 * (2 * (e / 2)) + e % 2) = 64 * i + (2 * (e - 1) + 1) by omega_using [h],
      show 64 * i + (2 * (2 * ((e + 1 - 2 * (e % 2)) / 2) + 1) + (e + 1 - 2 * (e % 2)) % 2) = 64 * i + 2 * e by omega_using [h],
      (pw (e - 1) (by omega_using [he, h])).2]
    exact (congrArg BitVec.toNat (BitVec.zero_or ..)).trans (pw e he).1

/-! ## `encrypt_mul` -/

section
open DecMul (cov_one sub_v)
open EncMul (uP aP tP yP cP tv dUC dTC dUU in_vec t_frame rU rC)
open EncMulY (yv16 colW colW_length colW_get a16_addr a16_frame y16_frame vecAtW16_map_get mmtv_length mmtv_getD)

/-- The registers `encryptMul` writes. -/
abbrev emRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11]

/-- What holds throughout. -/
abbrev EB (k : Nat) (s₀ s : State) : Prop := Base emRegs [vR (uP s₀) (k + 1), cR (cP s₀)] s₀ s

theorem EB.kept {k : Nat} {s₀ s s' : State} (h : EB k s₀ s) {o : Addr} (K : Kept o s s')
    (ho : Region.Sub (pR o) (vR (uP s₀) (k + 1)) ∨ Region.Sub (pR o) (cR (cP s₀))) : EB k s₀ s' :=
  Base.kept h K (ho.elim (fun h => ⟨_, by simp, h⟩) fun h => ⟨_, by simp, h⟩)

/-- The first factors of row `i`. -/
abbrev rowL (k : Nat) (s₀ : State) (i : Nat) : List Poly := if i < k then colW s₀.mem (aP s₀) k i else tv k s₀

/-- Sum `i`. -/
abbrev rowS (k : Nat) (s₀ : State) (i : Nat) : Poly := dotP (rowL k s₀ i) (yv16 k s₀) k

theorem rowL_length (k : Nat) (s₀ : State) (i : Nat) : (rowL k s₀ i).length = k := by
  rw [rowL]; split
  · exact colW_length ..
  · exact vecAt_length ..

theorem yv16_length (k : Nat) (s₀ : State) : (yv16 k s₀).length = k := by rw [yv16, List.length_map, vecAtW_length]

theorem row_acc (k : Nat) (s₀ : State) (i : Nat) :
    Acc (fun j => (rowL k s₀ i)[j]!) (fun j => (yv16 k s₀)[j]!) (dotP (rowL k s₀ i) (yv16 k s₀)) k :=
  ⟨dotP_zero _ _, fun j hj => dotP_succ (by rw [rowL_length]; exact hj) (by rw [yv16_length]; exact hj)⟩

/-- After `j` transforms. -/
structure NI (k : Nat) (s₀ : State) (j : Nat) (s : State) : Prop extends Base emRegs [vR (uP s₀) (k + 1), cR (cP s₀)] s₀ s where
  rdi : s.gpr .rdi = uP s₀
  rsi : s.gpr .rsi = aP s₀
  rdx : s.gpr .rdx = tP s₀
  rcx : s.gpr .rcx = yP s₀ + BitVec.ofNat 64 (512 * j)
  r11 : s.gpr .r11 = cP s₀ + BitVec.ofNat 64 (1024 * j)
  fac : ∀ j' < j, Fac s.mem (cP s₀ + BitVec.ofNat 64 (1024 * j')) (yv16 k s₀)[j']!

/-- After `i` rows. -/
structure RI (k : Nat) (s₀ : State) (i : Nat) (s : State) : Prop extends Base emRegs [vR (uP s₀) (k + 1), cR (cP s₀)] s₀ s where
  rdi : s.gpr .rdi = uP s₀ + BitVec.ofNat 64 (1024 * i)
  rsi : s.gpr .rsi = aP s₀ + BitVec.ofNat 64 (512 * i)
  rdx : s.gpr .rdx = tP s₀
  fac : ∀ j < k, Fac s.mem (cP s₀ + BitVec.ofNat 64 (1024 * j)) (yv16 k s₀)[j]!
  sumC : SumC s
  done : ∀ i' < i, ∀ e < 256, Rep 1 (wordAt s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]!

/-- After `i` inverse transforms. -/
structure VI (k : Nat) (s₀ : State) (i : Nat) (s : State) : Prop extends Base emRegs [vR (uP s₀) (k + 1), cR (cP s₀)] s₀ s where
  rdi : s.gpr .rdi = uP s₀ + BitVec.ofNat 64 (1024 * i)
  done : ∀ i' < i, PolyIs s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) (VG.Spec.MlKem.nttInv (rowS k s₀ i'))
  rest : ∀ i', i ≤ i' → i' < k + 1 → ∀ e < 256, Rep 1 (wordAt s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]!

theorem NI.r10 {k : Nat} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : NI k s₀ j s) : NI k s₀ j s' where
  toBase := h.toBase.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  fac := by rw [o.mem]; exact h.fac

theorem SumC.one {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : SumC s) : SumC s' :=
  ⟨fun e he => by rw [o.zw]; exact h.c13 e he, fun d hd => by rw [o.zw, o.zw]; exact h.c14 d hd⟩

theorem RI.r10 {k : Nat} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : RI k s₀ j s) : RI k s₀ j s' where
  toBase := h.toBase.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  fac := by rw [o.mem]; exact h.fac
  sumC := h.sumC.one o
  done := by rw [o.mem]; exact h.done

theorem VI.r10 {k : Nat} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : VI k s₀ j s) : VI k s₀ j s' where
  toBase := h.toBase.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  done := by rw [o.mem]; exact h.done
  rest := by rw [o.mem]; exact h.rest

theorem words_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (pR p).Disjoint r) {f : Poly}
    (h : ∀ e < 256, Rep 1 (wordAt m p e) f[e]!) : ∀ e < 256, Rep 1 (wordAt m' p e) f[e]! := fun e he => by
  rw [wordAt_frame hf hd (by omega_using [he])]; exact h e he

theorem sub_c1 {k j : Nat} (hk : k ≤ 4) (hj : j < k) (p : Addr) : Region.Sub (pR (p + BitVec.ofNat 64 (1024 * j))) (cR p) :=
  Offset.sub_base p (by omega_using [hk, hj])

theorem const_rows :
    (∀ e < 32, BitVec.ofNat 16 ((rows.getD 0 []).getD e default).val = 3329#16 ∧
      BitVec.ofNat 16 ((rows.getD 83 []).getD e default).val = W.qinvW) ∧
    ∀ d < 16, (BitVec.ofNat 16 ((rows.getD 84 []).getD (2 * d) default).val = W.qW ∧
        BitVec.ofNat 16 ((rows.getD 84 []).getD (2 * d + 1) default).val = 0) ∧
      (BitVec.ofNat 16 ((rows.getD 7 []).getD (2 * d) default).val = BitVec.ofNat 16 (2 * d) ∧
        BitVec.ofNat 16 ((rows.getD 7 []).getD (2 * d + 1) default).val = 0) ∧
      BitVec.ofNat 16 ((rows.getD 8 []).getD (2 * d) default).val = BitVec.ofNat 16 (2 * d + 1) ∧
        BitVec.ofNat 16 ((rows.getD 8 []).getD (2 * d + 1) default).val = 0 := by decide +kernel

/-- Two rows of the table. -/
theorem zrow2_ok {s : State} {a b : XReg} (hab : a ≠ b) {m n : Nat} (hm : m < 118) (hn : n < 118) (h9 : s.gpr .r9 = s.syms zTbl) :
    WP isa (.block [zrow a m, zrow b n]) s fun s' => Same [a, b] s s' ∧ ∀ e < 32,
      s'.zword a e = BitVec.ofNat 16 ((rows.getD m []).getD e default).val ∧
      s'.zword b e = BitVec.ofNat 16 ((rows.getD n []).getD e default).val := by
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow a m] : List Instr))).mpr (WP.mono (ztbl_ok hm h9) fun s1 u1 =>
    WP.mono (ztbl_ok hn (by rw [u1.gpr, u1.syms]; exact h9)) fun s2 u2 => ⟨u1.same.trans u2.same, fun e he => ⟨?_, u2.val e he⟩⟩)
  rw [u2.other a hab e he, u1.val e he]

section
variable {k : Nat} {s₀ : State} (hp : (encMulK16 k).pre s₀) (hk : k ≤ 4)
include hp hk

theorem ntt_step {j : Nat} (hj : j < k) {s : State} (h : NI k s₀ j s) :
    WP isa (.block (nttG .rcx .r11 ++ ([.alu .add .rcx (.imm 512), .alu .add .r11 (.imm 1024)] : List Instr))) s fun s' =>
      NI k s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hY := y16_frame hp h.frame hj
  have hrd : s.rd = _ := h.keep.2.1.trans hp.1
  have hwr : s.wr = _ := h.keep.2.2.trans hp.2.1
  rw [WP.block_append_iff]
  refine WP.mono (nttG_ok (F := polyAtW 16 s₀.mem (yP s₀ + BitVec.ofNat 64 (512 * j))) h.r9 h.q (by
    rw [h.rcx, hrd]
    exact (cov_one (R := ⟨yP s₀, 512 * k⟩) (by simp) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hk, hj])))) (by
    rw [h.r11, hwr]
    exact cov_one (R := cR (cP s₀)) (by simp) (Offset.contains_base _ (by omega_using [hk, hj]) (by omega_using [hk, hj]))) (by
    rw [h.rcx]
    exact fun i hi => Rep.of_can (polyIsW_toNat hY hi))) fun s1 ⟨F, K⟩ => ?_
  rw [h.r11] at F K
  have b1 := EB.kept h.toBase K (.inr (sub_c1 hk hj _))
  refine WP.mono (add2_ok s1 .rcx .r11 (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]⟩
  exact {
    toBase := (b1.one o2 (by decide) (by decide)).one o3 (by decide) (by decide)
    rdi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdi
    rsi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rsi
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdx
    rcx := by rw [o3.keep.gpr (by decide), o2.val, K.gpr, h.rcx]; exact ptr_step ..
    r11 := by rw [o3.val, o2.keep.gpr (by decide), K.gpr, h.r11]; exact ptr_step ..
    fac := fun j' hj' => by
      rw [o3.mem, o2.mem]
      by_cases e : j' = j
      · subst e; rw [vecAtW16_map_get _ _ hj]; exact F
      · exact (h.fac j' (by omega_using [hj', e])).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega_using [hj', e]) (by omega_using [hk, hj', hj]) (by omega_using [hk, hj]) }

/-- Row `i`, from `rowLoop_ok` for it. -/
theorem row_end {i : Nat} (hi : i < k + 1) {D : Nat → Addr} {s s1 : State} (h : RI k s₀ i s) (r : RInv s D (rowS k s₀ i) 8 s1) :
    EB k s₀ s1 ∧ (∀ j < k, Fac s1.mem (cP s₀ + BitVec.ofNat 64 (1024 * j)) (yv16 k s₀)[j]!) ∧ SumC s1 ∧
      ∀ i' < i + 1, ∀ e < 256, Rep 1 (wordAt s1.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]! := by
  have hf := r.frame
  have hd := r.done
  rw [h.rdi] at hf hd
  refine ⟨{ keep := (h.keep.trans r.keep).mono (by decide), frame := h.frame.trans (hf.sub fun r hr => ?_), r9 := ?_, q := ?_ },
    fun j hj => (h.fac j hj).frame hf fun r hr => ?_, ⟨fun e he => ?_, fun d hd => ⟨?_, ?_⟩⟩, fun i' hi' => ?_⟩
  · rw [List.mem_singleton.mp hr]; exact ⟨_, by simp, sub_v _ hi⟩
  · rw [r.keep.gpr (by decide), r.syms]; exact h.r9
  · intro e he; rw [r.vec _ (by decide) e he]; exact h.q e he
  · rw [List.mem_singleton.mp hr]; exact (((dUC hp).sub_left (sub_v _ hi)).sub_right (sub_c1 hk hj _)).symm
  · rw [r.vec _ (by decide) e he]; exact h.sumC.c13 e he
  · rw [r.vec _ (by decide) _ (by omega_using [hd])]; exact (h.sumC.c14 d hd).1
  · rw [r.vec _ (by decide) _ (by omega_using [hd])]; exact (h.sumC.c14 d hd).2
  · by_cases e : i' = i
    · subst e; exact hd
    · exact words_frame hf (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact dUU hk (by omega_using [hi, hi', e]) hi e) (h.done i' (by omega_using [hi', e]))


/-- The hypotheses of `rowLoop_ok` about memory. -/
theorem row_mem {i : Nat} (hi : i < k + 1) {s : State} (h : RI k s₀ i s) :
    (∀ j < k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (yv16 k s₀)[j]!) ∧
    (∀ j < k, (pR (s.gpr .r8 + BitVec.ofNat 64 (1024 * j))).Disjoint (pR (s.gpr .rdi))) ∧
    Covers [⟨s.gpr .r8, 1024 * k⟩] (s.rd ++ s.wr) ∧ Covers [pR (s.gpr .rdi)] s.wr := by
  have h8 : s.gpr .r8 = cP s₀ := h.keep.gpr (by decide)
  have hwr : s.wr = _ := h.keep.2.2.trans hp.2.1
  rw [h8, h.rdi, hwr]
  refine ⟨h.fac, fun j hj => (((dUC hp).sub_left (sub_v _ hi)).sub_right (sub_c1 hk hj _)).symm, Covers.right ?_, ?_⟩
  · have := Offset.contains_base (cP s₀) (n := 1024 * k) (d := 0) (k := 4096) (by omega_using [hk]) (by omega_using [])
    rw [add_ofNat_zero] at this
    exact cov_one (by simp) this
  · exact cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)

theorem row_step (hk0 : k ≠ 0) {i : Nat} (hi : i < k) {s : State} (h : RI k s₀ i s) :
    WP isa (.seq (row (512 * k) k) (.block [.alu .add .rsi (.imm 512), .alu .add .rdi (.imm 1024)])) s fun s' =>
      RI k s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨m1, m2, m3, m4⟩ := row_mem hp hk (by omega_using [hi]) h
  have hrd : s.rd = _ := h.keep.2.1.trans hp.1
  have hL : ∀ j < k, (rowL k s₀ i)[j]! = polyAtW 16 s₀.mem (aP s₀ + BitVec.ofNat 64 (512 * (k * j + i))) := fun j hj => by
    rw [rowL, ite_eq_left hi, colW_get _ _ hi hj]
  have hkk : ∀ j < k, k * j + i < k * k := fun j hj =>
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega_using [hi]) (Nat.mul_le_mul_left k (Nat.succ_le_of_lt hj))
  rw [row, ← List.append_nil (_ ++ sumOut .rdi)]
  refine WP.seq (WP.mono (rowLoop_ok (ld := fun j => [.vmovdqu32Load .xmm0 (ax .rsi (512 * k * j))]) (ex := []) (D := fun _ => tP s₀) hk hk0
    (row_acc k s₀ i) h.rdx h.sumC m1 m2 m3 m4 (fun b hb u r j hj => ?_) (fun _ _ u hu => WP.block_nil ?_)) fun s1 r => ?_)
  · change LdOk _ ((rowL k s₀ i)[j]!) b u
    have hsi : u.gpr .rsi = aP s₀ + BitVec.ofNat 64 (512 * i) := (r.keep.gpr (by decide)).trans h.rsi
    have hf := h.frame.trans (r.frame.sub (rs' := [vR (uP s₀) (k + 1), cR (cP s₀)]) fun r hr => by
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_v _ (by omega_using [hi])⟩)
    rw [hL j hj]
    refine ld16_ok hb r.rax (by rw [hsi, a16_addr]) ?_ fun e he => polyIsW_toNat (a16_frame hp hf (hkk j hj)) he
    rw [r.keep.2.1, hrd]
    have h1 := hkk j hj
    have h2 : k * k ≤ 16 := Nat.mul_le_mul hk hk
    exact cov_one (R := ⟨aP s₀, 512 * (k * k)⟩) (by simp) (Offset.contains_base _ (by omega_using [h1]) (by omega_using [h1, h2]))
  · exact ⟨hu, Keep.refl _ _, rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨b1, f1, c1, d1⟩ := row_end hp hk (by omega_using [hi]) h r
  refine WP.mono (add2_ok s1 .rsi .rdi (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), r.keep.gpr (by decide)]⟩
  exact {
    toBase := (b1.one o2 (by decide) (by decide)).one o3 (by decide) (by decide)
    rdi := by rw [o3.val, o2.keep.gpr (by decide), r.keep.gpr (by decide), h.rdi]; exact ptr_step ..
    rsi := by rw [o3.keep.gpr (by decide), o2.val, r.keep.gpr (by decide), h.rsi]; exact ptr_step ..
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide)]; exact r.rdx
    fac := by rw [o3.mem, o2.mem]; exact f1
    sumC := (c1.one o2).one o3
    done := by rw [o3.mem, o2.mem]; exact d1 }

theorem row32_step (hk0 : k ≠ 0) {s : State} (h : RI k s₀ k s) (hP : PackC s) :
    WP isa (row32 k) s fun s' => EB k s₀ s' ∧ s'.gpr .rdi = s.gpr .rdi ∧
      ∀ i' < k + 1, ∀ e < 256, Rep 1 (wordAt s'.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]! := by
  obtain ⟨m1, m2, m3, m4⟩ := row_mem hp hk (by omega_using []) h
  have hrd : s.rd = _ := h.keep.2.1.trans hp.1
  refine WP.mono (rowLoop_ok (ld := fun j => pack (1024 * j)) (ex := [.alu .add .rdx (.imm 64)]) (D := fun b => tP s₀ + BitVec.ofNat 64 (64 * b)) hk hk0
    (row_acc k s₀ k) (by rw [h.rdx, Nat.mul_zero, add_ofNat_zero]) h.sumC m1 m2 m3 m4 (fun b hb u r j hj => ?_) (fun b _ u hu => ?_)) fun s1 r => ?_
  · change LdOk _ ((rowL k s₀ k)[j]!) b u
    have hf := h.frame.trans (r.frame.sub (rs' := [vR (uP s₀) (k + 1), cR (cP s₀)]) fun r hr => by
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_v _ (by omega_using [])⟩)
    rw [rowL, ite_eq_right (Nat.lt_irrefl k), vecAt_get _ _ hj]
    refine pack_ok hb ⟨fun d hd => ?_, fun d hd => ?_⟩ r.rax r.rdx rfl ?_ (t_frame hp hf hj)
    · rw [r.vec _ (by decide) _ (by omega_using [hd]), r.vec _ (by decide) _ (by omega_using [hd])]; exact hP.c11 d hd
    · rw [r.vec _ (by decide) _ (by omega_using [hd]), r.vec _ (by decide) _ (by omega_using [hd])]; exact hP.c12 d hd
    · rw [r.keep.2.1, hrd]
      exact (cov_one (R := vR (tP s₀) k) (by simp) (in_vec _ (by omega_using [hk]) hj)).left
  · have := add_ok u .rdx (c := 64) (by decide)
    rw [hu, ptr_step] at this
    exact this
  · obtain ⟨b1, _, _, d1⟩ := row_end hp hk (by omega_using []) h r
    exact ⟨b1, r.keep.gpr (by decide), d1⟩

theorem inv_step {i : Nat} (hi : i < k + 1) {s : State} (h : VI k s₀ i s) :
    WP isa (.block (nttInv .rdi ++ ([.alu .add .rdi (.imm 1024)] : List Instr))) s fun s' => VI k s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  rw [WP.block_append_iff]
  refine WP.mono (nttInv_ok (F := rowS k s₀ i) h.r9 h.q (by
    rw [h.rdi, show s.wr = _ from h.keep.2.2.trans hp.2.1]
    exact cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)) (by rw [h.rdi]; exact h.rest i (Nat.le_refl _) hi)) fun s1 ⟨F, K⟩ => ?_
  rw [h.rdi] at F K
  refine WP.mono (add_ok s1 .rdi (c := 1024) (by decide)) fun s2 o => ⟨?_, by rw [o.keep.gpr (by decide), K.gpr]⟩
  have hd : ∀ i' < k + 1, i' ≠ i → ∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i))], (pR (uP s₀ + BitVec.ofNat 64 (1024 * i'))).Disjoint r :=
    fun i' hi' e r hr => by rw [List.mem_singleton.mp hr]; exact dUU hk hi' hi e
  exact {
    toBase := (EB.kept h.toBase K (.inl (sub_v _ hi))).one o (by decide) (by decide)
    rdi := by rw [o.val, K.gpr, h.rdi]; exact ptr_step ..
    done := fun i' hi' => by
      rw [o.mem]
      by_cases e : i' = i
      · subst e; exact F
      · exact polyIs_frame K.frame (hd i' (by omega_using [hi, hi']) e) (h.done i' (by omega_using [hi', e]))
    rest := fun i' h1 h2 => by
      rw [o.mem]; exact words_frame K.frame (hd i' h2 (by omega_using [h1])) (h.rest i' (by omega_using [h1]) h2) }

omit hp hk in
theorem start_ok : WP isa (.block (pro ++ ([.mov .r11 (.reg .r8)] : List Instr))) s₀ (NI k s₀ 0) := by
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  have o1 : One .r9 (s₀.syms zTbl) s₀ (s₀.setReg .r9 (s₀.syms zTbl)) := one_of ..
  generalize s₀.setReg .r9 (s₀.syms zTbl) = s1 at o1
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow .xmm15 0] : List Instr))).mpr
    (WP.mono (ztbl_ok (by decide) (by rw [o1.val, o1.syms])) fun s2 u2 => WP.mono (mov_ok s2 .r11 .r8) fun s3 o3 => ?_)
  have g : ∀ r, r ≠ .r9 → r ≠ .r11 → s3.gpr r = s₀.gpr r := fun r h9 h11 => by
    rw [o3.keep.gpr (by simpa using h11), u2.gpr, o1.keep.gpr (by simpa using h9)]
  exact {
    keep := ⟨fun r hr => g r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)), by
      rw [o3.keep.2.1, u2.rd, o1.keep.2.1], by rw [o3.keep.2.2, u2.wr, o1.keep.2.2]⟩
    frame := by rw [o3.mem, u2.mem, o1.mem]; exact Frame.refl _ _
    r9 := by rw [o3.keep.gpr (by decide), u2.gpr, o1.val, o3.syms, u2.syms, o1.syms]
    q := fun e he => by rw [o3.zw, u2.val e he]; exact (const_rows.1 e he).1
    rdi := g _ (by decide) (by decide)
    rsi := g _ (by decide) (by decide)
    rdx := g _ (by decide) (by decide)
    rcx := by rw [g _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [o3.val, u2.gpr, o1.keep.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
    fac := fun _ h => absurd h (Nat.not_lt_zero _) }

theorem wp_enc (hk0 : k ≠ 0) : WP isa (encryptMul k) s₀ fun s' => gprPreserved s₀ s' ∧ (encMulK16 k).post s₀ s' := by
  refine WP.seq (WP.mono (start_ok (k := k) (s₀ := s₀)) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using [hk0]) (by omega_using [hk]) (NI k s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun j hj s h => ntt_step hp hk hj h) h1) fun s2 h2 => ?_)
  refine WP.seq (WP.mono (zrow2_ok (by decide) (by decide) (by decide) h2.r9) fun s3 ⟨u3, v3⟩ => ?_)
  have h3 : RI k s₀ 0 s3 := {
    toBase := h2.toBase.same u3 (by decide)
    rdi := by rw [u3.gpr, h2.rdi, Nat.mul_zero, add_ofNat_zero]
    rsi := by rw [u3.gpr, h2.rsi, Nat.mul_zero, add_ofNat_zero]
    rdx := by rw [u3.gpr]; exact h2.rdx
    fac := by rw [u3.mem]; exact h2.fac
    sumC := ⟨fun e he => by rw [(v3 e he).1]; exact (const_rows.1 e he).2, fun d hd => by
      rw [(v3 _ (by omega_using [hd])).2, (v3 _ (by omega_using [hd])).2]; exact (const_rows.2 d hd).1⟩
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using [hk0]) (by omega_using [hk]) (RI k s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => row_step hp hk hk0 hi h) h3) fun s4 h4 => ?_)
  refine WP.seq (WP.mono (zrow2_ok (by decide) (by decide) (by decide) h4.r9) fun s5 ⟨u5, v5⟩ => ?_)
  have h5 : RI k s₀ k s5 := {
    toBase := h4.toBase.same u5 (by decide)
    rdi := by rw [u5.gpr]; exact h4.rdi
    rsi := by rw [u5.gpr]; exact h4.rsi
    rdx := by rw [u5.gpr]; exact h4.rdx
    fac := by rw [u5.mem]; exact h4.fac
    sumC := ⟨fun e he => by rw [u5.other _ (by decide) e he]; exact h4.sumC.c13 e he, fun d hd => by
      rw [u5.other _ (by decide) _ (by omega_using [hd]), u5.other _ (by decide) _ (by omega_using [hd])]; exact h4.sumC.c14 d hd⟩
    done := by rw [u5.mem]; exact h4.done }
  refine WP.seq (WP.mono (row32_step hp hk hk0 h5 ⟨fun d hd => ?_, fun d hd => ?_⟩) fun s6 ⟨b6, g6, d6⟩ => ?_)
  · rw [(v5 _ (by omega_using [hd])).1, (v5 _ (by omega_using [hd])).1]; exact (const_rows.2 d hd).2.1
  · rw [(v5 _ (by omega_using [hd])).2, (v5 _ (by omega_using [hd])).2]; exact (const_rows.2 d hd).2.2
  refine WP.seq (WP.mono (sub_ok s6 .rdi (c := 1024 * k) (by omega_using [hk])) fun s7 o7 => ?_)
  have h7 : VI k s₀ 0 s7 := {
    toBase := b6.one o7 (by decide) (by decide)
    rdi := by rw [o7.val, g6, h5.rdi, Nat.mul_zero, add_ofNat_zero]; exact BitVec.add_sub_cancel ..
    done := fun _ h => absurd h (Nat.not_lt_zero _)
    rest := fun i' _ h => by rw [o7.mem]; exact d6 i' h }
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using []) (by omega_using [hk]) (VI k s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => inv_step hp hk hi h) h7) fun s8 h8 => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => h8.keep.gpr ?_, ?_⟩, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine h8.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [rU hp, rC hp]
  · refine ⟨by rw [List.length_append, mmtv_length]; rfl, fun i hi => ?_⟩
    have := h8.done i hi
    rw [rowS, dotP_full (rowL_length ..) (yv16_length ..), rowL] at this
    by_cases h : i < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [mmtv_length]; exact h), ← List.getD_eq_getElem?_getD, mmtv_getD _ _ h]
      rw [ite_eq_left h] at this
      exact this
    · obtain rfl : i = k := by omega_using [hi, h]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [mmtv_length]), mmtv_length, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
      rw [ite_eq_right h] at this
      exact this

end
end

end VG.Proof.MlKem.X86_64.Z
