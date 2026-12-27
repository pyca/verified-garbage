module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.From
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YDot
public import VerifiedGarbage.Proof.Framework.X86_64.ZLaneSse
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
public import VerifiedGarbage.Proof.Framework.X86_64.HighRegs
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mxcsr
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.NttInv
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YDot
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-DSA on x86-64: the NTT and its inverse with AVX-512

The code is proven by running it on terms. A term (`E`) says what a doubleword
is: coefficient `i` after `st` layers, what a layer multiplies by its zeta, a
constant of the table. The machine (`St`, `M`, `P.run`) runs the code of a
transform on a polynomial of terms, with rules (`Rules`) for what a sum, a
difference and a product of terms are; a permutation, a load and a store only
move them. The kernel runs both transforms (`fwd_run`, `inv_run`), which checks
at once the order the coefficients are kept in, the zeta of every butterfly
and that each is read and written where it should be.

* **The machine is right** (`prog_ok`): if the rules hold of the values `ev`
  of the terms (`Rules.Ok`), then every doubleword of the code's state is the
  value of the machine's (`Rel`).
* **The rules are right** (`fwd_ok`, `inv_ok`) of the layers on signed
  coefficients (`layerF`, `layerI`), whose ranges and residues follow from
  those of a product by a constant (`shoup_toInt`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.Avx512

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith VG.Impl.MlDsa.X86_64.Arith.Avx512
open VG.Proof.MlDsa.Arith VG.Proof.MlDsa.Arith.Lazy
open VG.Impl.MlKem.X86_64 (rcxLoop)
open VG.Proof.MlKem.X86_64 (Keep WP.keep gprPreserved_of ifp ifn add_ofNat_zero sx_ofNat wp_countdown writesIn writesOnly_of)
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlDsa.Arith.Representation (Form hat sum inverse transformContract)
open VG.Proof.MlDsa.X86_64.Arith.Lazy (dword_pminud qword_pmuldq raw raw_bv raw_signed raw_canonical signed_of_rel)
open VG.Spec.MlDsa (zetas)

/-! ## Doublewords -/

/-- What a doubleword is. -/
inductive E
  /-- Coefficient `i` after `st` layers. -/
  | v (st i : Nat)
  /-- What layer `st` multiplies by its zeta, or its product, of the pair whose second coefficient is `i`. -/
  | p (st i : Nat)
  /-- Coefficient `i` of the result. -/
  | o (i : Nat)
  /-- A constant of the table. -/
  | c (x : Cst)
  /-- A doubleword not followed. -/
  | junk
  deriving DecidableEq, Inhabited

/-- What the operations on doublewords give. -/
structure Rules where
  add : E → E → E
  sub : E → E → E
  /-- The product by the zeta `k`. -/
  pr : E → Nat → E
  cadd : E → E

/-- Coefficients `i` and `j` are a butterfly's of the layer with `len`. -/
def pair (len i j : Nat) : Bool := Nat.beq j (i + len) && Nat.blt (i % (2 * len)) len && Nat.blt j 256

/-- Coefficient `i` after layer `st` of `NTT`: the result's after the last. -/
def next (st i : Nat) : E := bif Nat.beq st 7 then .o i else .v (st + 1) i

def fwdR : Rules where
  add := fun | .v st i, .p st' j => bif Nat.beq st' st && pair (128 >>> st) i j then next st i else .junk | _, _ => .junk
  sub := fun | .v st i, .p st' j => bif Nat.beq st' st && pair (128 >>> st) i j then next st j else .junk | _, _ => .junk
  pr := fun | .v st j, k => bif Nat.beq k (2 ^ st + j >>> (8 - st)) then .p st j else .junk | _, _ => .junk
  cadd := fun _ => .junk

def invR : Rules where
  add := fun
    | .v st i, .v st' j => bif Nat.beq st' st then (bif pair (2 ^ st) i j then .v (st + 1) i else
        bif pair (2 ^ st) j i then .v (st + 1) j else .junk) else .junk
    | _, _ => .junk
  sub := fun | .v st j, .v st' i => bif Nat.beq st' st && pair (2 ^ st) i j then .p st j else .junk | _, _ => .junk
  pr := fun
    | .p st j, k => bif Nat.beq st 7 then (bif Nat.beq k 256 && Nat.ble 128 j then .v 9 j else .junk) else
      bif Nat.beq k (256 >>> st - 1 - j >>> (st + 1)) && pair (2 ^ st) (j - 2 ^ st) j then .v (st + 1) j else .junk
    | .v st j, k => bif Nat.beq st 8 && Nat.beq k 257 && Nat.blt j 128 then .v 9 j else .junk
    | _, _ => .junk
  cadd := fun | .v 9 i => .o i | _ => .junk

abbrev Y := List E

def Y.get (a : Y) (e : Nat) : E := a.getD e .junk

/-! ## Steps -/

/-- One or more instructions. -/
inductive M
  | ld (d : XReg) (k : Nat) | st (k : Nat) (r : XReg)
  | row (d : XReg) (k : Nat) | row8 (d : XReg) (k : Nat)
  | mov (d a : XReg) | perm (d i b : XReg)
  | mul (x z n0 n1 : XReg)
  | add (d a b : XReg) | sub (d a b : XReg)
  | cadd (x : XReg)
  | first | at_ (k : Nat) | dx (k : Nat) | r8 (k : Nat) | r8s (k : Nat)
  | hld (d : HReg) (k : Nat) | hst (k : Nat) (r : HReg)
  | hmov (d : XReg) (a : HReg) | hperm (d : HReg) (i : XReg) (b : HReg) | lperm (d i : XReg) (b : HReg)
  | hadd (d a : HReg) (b : XReg) | hsub (d a : HReg) (b : XReg)
  | vadd (d a b : VReg) | vsub (d a b : VReg) | vmov (d a : VReg) | mulh (o : HReg) (x z n0 n1 : XReg)

def M.code : M → List Instr
  | .ld d k => [zload d k]
  | .st k r => [zstore k r]
  | .row d k => [zrow d k]
  | .row8 d k => [zrow8 d k]
  | .mov d a => [zmov d a]
  | .perm d i b => [.zop (.vpermt2d d i b)]
  | .mul x z n0 n1 => zmul x z n0 n1
  | .add d a b => [zb .vpaddd d a b]
  | .sub d a b => [zb .vpsubd d a b]
  | .cadd x => zcadd x
  | .first => [zfirst]
  | .at_ k => [zat k]
  | .dx k => [zadd .rdx k]
  | .r8 k => [zadd .r8 k]
  | .r8s k => [zsub k]
  | .hld d k => [zhload d k]
  | .hst k r => [zhstore k r]
  | .hmov d a => [zhmov d a]
  | .hperm d i b => [zhperm (.hi d) i b]
  | .lperm d i b => [zhperm (.lo d) i b]
  | .hadd d a b => [zhadd d a b]
  | .hsub d a b => [zhsub d a b]
  | .vadd d a b => [zvadd d a b]
  | .vsub d a b => [zvsub d a b]
  | .vmov d a => [zvmov d a]
  | .mulh o x z n0 n1 => zmulh o x z n0 n1

/-- The registers `zmm0`–`zmm15` and `zmm16`–`zmm31`, the polynomial, and what `rdx` and `r8` point to
(`r8` to nothing known if `pz` is not below `2²⁵`). -/
structure St where
  regs : List Y
  hregs : List Y
  mem : List Y
  px : Nat
  pz : Nat

def xi : XReg → Nat
  | .xmm0 => 0 | .xmm1 => 1 | .xmm2 => 2 | .xmm3 => 3
  | .xmm4 => 4 | .xmm5 => 5 | .xmm6 => 6 | .xmm7 => 7
  | .xmm8 => 8 | .xmm9 => 9 | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

def St.reg (σ : St) (r : XReg) : Y := σ.regs.getD (xi r) []

def St.set (σ : St) (d : XReg) (v : Y) : St := { σ with regs := σ.regs.set (xi d) v }

def xh : HReg → Nat
  | .xmm16 => 0 | .xmm17 => 1 | .xmm18 => 2 | .xmm19 => 3 | .xmm20 => 4 | .xmm21 => 5 | .xmm22 => 6 | .xmm23 => 7
  | .xmm24 => 8 | .xmm25 => 9 | .xmm26 => 10 | .xmm27 => 11 | .xmm28 => 12 | .xmm29 => 13 | .xmm30 => 14 | .xmm31 => 15

def St.hreg (σ : St) (r : HReg) : Y := σ.hregs.getD (xh r) []

def St.hset (σ : St) (d : HReg) (v : Y) : St := { σ with hregs := σ.hregs.set (xh d) v }

/-- Any of the thirty-two registers. -/
def St.vreg (σ : St) : VReg → Y
  | .lo r => σ.reg r
  | .hi r => σ.hreg r

def St.vset (σ : St) : VReg → Y → St
  | .lo r, v => σ.set r v
  | .hi r, v => σ.hset r v

/-- The doubleword that an index chooses of `a` and `b`. -/
def permE (a b : Y) : E → E
  | .c (.ix i) => bif Nat.blt i 16 then a.get i else bif Nat.blt i 32 then b.get (i - 16) else .junk
  | _ => .junk

/-- The product with the zeta whose constants are `z` and `zn`. -/
def prE (R : Rules) (a : E) : E → E → E
  | .c (.z k), .c (.zn k') => bif Nat.beq k' k then R.pr a k else .junk
  | _, _ => .junk

/-- The products of the doublewords of the first list. -/
def mulL (R : Rules) : Y → Y → Y → Y → Y
  | a :: b :: l, z :: z' :: zs, n :: _ :: ns, m :: _ :: ms => prE R a z n :: prE R b z' m :: mulL R l zs ns ms
  | _, _, _, _ => []

/-- `a` starts with the indices of `zmul` from place `i`. -/
def isMrg : Nat → Nat → Y → Bool
  | 0, _, _ => true
  | n + 1, i, .c (.ix j) :: l => Nat.beq j (i / 2 * 2 + 1 + 16 * (i % 2)) && isMrg n (i + 1) l
  | _, _, _ => false

/-- `a` starts with coefficients `i`, …, `i + n - 1` of the result. -/
def isOut : Nat → Nat → Y → Bool
  | 0, _, _ => true
  | n + 1, i, .o j :: l => Nat.beq j i && isOut n (i + 1) l
  | _, _, _ => false

def St.step (R : Rules) (σ : St) : M → Option St
  | .ld d k => bif Nat.blt (σ.px + k) 16 then some (σ.set d (σ.mem.getD (σ.px + k) [])) else none
  | .st k r => bif Nat.blt (σ.px + k) 16 then some { σ with mem := σ.mem.set (σ.px + k) (σ.reg r) } else none
  | .row d k => bif Nat.blt k 122 then some (σ.set d ((rows.getD k []).map .c)) else none
  | .row8 d k => bif Nat.blt (σ.pz + k) 122 then some (σ.set d ((rows.getD (σ.pz + k) []).map .c)) else none
  | .mov d a => some (σ.set d (σ.reg a))
  | .perm d i b => some (σ.set d ((σ.reg i).map (permE (σ.reg d) (σ.reg b))))
  | .mul x z n0 n1 => bif isMrg 16 0 (σ.reg .xmm9) then
      some (((σ.set .xmm2 []).set .xmm4 []).set x (mulL R (σ.reg x) (σ.reg z) (σ.reg n0) (σ.reg n1))) else none
  | .add d a b => some (σ.set d ((σ.reg a).zipWith R.add (σ.reg b)))
  | .sub d a b => some (σ.set d ((σ.reg a).zipWith R.sub (σ.reg b)))
  | .cadd x => some ((σ.set .xmm2 []).set x ((σ.reg x).map R.cadd))
  | .first => some { σ with px := 0 }
  | .at_ k => some { σ with pz := k }
  | .dx k => some { σ with px := σ.px + k }
  | .r8 k => some { σ with pz := σ.pz + k }
  | .r8s k => bif Nat.ble k σ.pz && Nat.blt σ.pz 33554432 then some { σ with pz := σ.pz - k } else none
  | .hld d k => bif Nat.blt (σ.px + k) 16 then some (σ.hset d (σ.mem.getD (σ.px + k) [])) else none
  | .hst k r => bif Nat.blt (σ.px + k) 16 then some { σ with mem := σ.mem.set (σ.px + k) (σ.hreg r) } else none
  | .hmov d a => some (σ.set d (σ.hreg a))
  | .hperm d i b => some (σ.hset d ((σ.reg i).map (permE (σ.hreg d) (σ.hreg b))))
  | .lperm d i b => some (σ.set d ((σ.reg i).map (permE (σ.reg d) (σ.hreg b))))
  | .hadd d a b => some (σ.hset d ((σ.hreg a).zipWith R.add (σ.reg b)))
  | .hsub d a b => some (σ.hset d ((σ.hreg a).zipWith R.sub (σ.reg b)))
  | .vadd d a b => some (σ.vset d ((σ.vreg a).zipWith R.add (σ.vreg b)))
  | .vsub d a b => some (σ.vset d ((σ.vreg a).zipWith R.sub (σ.vreg b)))
  | .vmov d a => some (σ.vset d (σ.vreg a))
  | .mulh o x z n0 n1 => bif isMrg 16 0 (σ.reg .xmm9) then
      some ((((σ.set .xmm2 []).set .xmm4 []).set x []).hset o (mulL R (σ.reg x) (σ.reg z) (σ.reg n0) (σ.reg n1))) else none

/-- The registers and immediates of a step are ones the machine follows. -/
def M.ok : M → Bool
  | .ld d _ | .row d _ | .row8 d _ | .mov d _ | .perm d _ _ | .add d _ _ | .sub d _ _ | .hmov d _ | .lperm d _ _
  | .vadd (.lo d) _ _ | .vsub (.lo d) _ _ | .vmov (.lo d) _ => d != .xmm15
  | .mul x z n0 n1 | .mulh _ x z n0 n1 => !([XReg.xmm2, .xmm4, .xmm9, .xmm15].contains x) && !([XReg.xmm2, .xmm4].contains z) && n0 != .xmm4 &&
      !([XReg.xmm2, .xmm4].contains n1)
  | .cadd x => x != .xmm2 && x != .xmm15
  | .at_ k | .dx k | .r8 k | .r8s k => Nat.blt k 33554432
  | _ => true

def St.run (R : Rules) (σ : St) : List M → Option St
  | [] => some σ
  | i :: is => (σ.step R i).bind fun σ' => σ'.run R is

def iter {α : Type} (f : α → Option α) : Nat → α → Option α
  | 0, a => some a
  | n + 1, a => (f a).bind (iter f n)

inductive P
  | blk (l : List M) | seq (c d : P) | rcx (n : Nat) (l : List M) | rax (c : P)

def P.code : P → Prog isa
  | .blk l => .block (l.flatMap M.code)
  | .seq c d => .seq c.code d.code
  | .rcx n l => rcxLoop n (l.flatMap M.code)
  | .rax c => rax3 c.code

/-- `c`'s code, then the function's last instructions. -/
def P.fin : P → Prog isa
  | .seq c d => .seq c.code d.fin
  | c => .seq c.code (.block yepi)

/-- The function whose code between its prologue and its epilogue is `c`'s, after the loads `ls`. -/
def P.fnL (ls : List Instr) : P → Prog isa
  | .seq (.blk l) d => .seq (.block (ls ++ zpro ++ l.flatMap M.code)) d.fin
  | _ => .block []

/-- The loads of the sixteen registers, from `rdx`. -/
def loads (n : Nat) : List Instr := (List.range n).map fun k => zhload (zh k) k

/-- No step but in the loops of `rax3` writes `rax`. -/
def P.noRax : P → Bool
  | .blk _ | .rcx _ _ => true
  | .seq c d => c.noRax && d.noRax
  | .rax _ => false

def P.ok : P → Bool
  | .blk l => l.all M.ok
  | .seq c d => c.ok && d.ok
  | .rcx n l => Nat.ble 1 n && Nat.blt n 256 && l.all M.ok
  | .rax c => c.ok && c.noRax

def P.run (R : Rules) : P → St → Option St
  | .blk l, σ => σ.run R l
  | .seq c d, σ => (c.run R σ).bind (d.run R)
  | .rcx n l, σ => iter (·.run R l) n σ
  | .rax c, σ => iter (c.run R) 3 σ

/-! ## The transforms -/


def mhbf (a : HReg) (b : XReg) (o : HReg) (n1 : XReg) : List M := [.mul b .xmm13 .xmm12 n1] ++ [.hsub o a b, .hadd a a b]
def mlayer (d g : Nat) (row : Nat → Nat) : List M :=
  (List.range g).flatMap fun k => [.row .xmm13 (row k), .row .xmm12 (row k + 1)] ++
    (List.range d).flatMap fun j => .hmov .xmm3 (zh (2 * d * k + j + d)) :: mhbf (zh (2 * d * k + j)) .xmm3 (zh (2 * d * k + j + d)) .xmm12
def mhpair (k : Nat) (i j : XReg) : List M :=
  [.hmov .xmm0 (zh (2 * k)), .lperm .xmm0 j (zh (2 * k + 1)), .hperm (zh (2 * k)) i (zh (2 * k + 1))]
def mfwd (r : Nat) : List M :=
  (List.range 8).flatMap fun k => mhpair k .xmm5 .xmm6 ++ [.row .xmm13 (r + 2 * k), .row .xmm12 (r + 2 * k + 1)] ++
    mhbf (zh (2 * k)) .xmm0 (zh (2 * k + 1)) .xmm12
def mfwd1 : List M :=
  (List.range 8).flatMap fun k => mhpair k .xmm5 .xmm6 ++
    [.row .xmm13 (98 + 3 * k), .row .xmm12 (99 + 3 * k), .row .xmm14 (100 + 3 * k)] ++
    mhbf (zh (2 * k)) .xmm0 (zh (2 * k + 1)) .xmm14 ++ mhpair k .xmm7 .xmm8 ++
    [.hst (2 * k) (zh (2 * k)), .st (2 * k + 1) .xmm0]

/-- `nttFrom`, between its prologue and its epilogue. -/
def fwd : P :=
  .seq (.blk []) <|
  .seq (.blk (mlayer 8 1 (fun _ => 10) ++ mlayer 4 2 (fun k => 12 + 2 * k) ++ mlayer 2 4 (fun k => 16 + 6 * k) ++
    mlayer 1 8 (fun k => 18 + 6 * (k / 2) + 2 * (k % 2)))) <|
  .seq (.blk ([.row .xmm5 2, .row .xmm6 3] ++ mfwd 44 ++ mfwd 62 ++ mfwd 80)) <|
  .blk ([.row .xmm5 4, .row .xmm6 5, .row .xmm7 6, .row .xmm8 7] ++ mfwd1)

def minv1 (k : Nat) : List M :=
  [.hmov .xmm1 (zh (2 * k)), .lperm .xmm1 .xmm6 (zh (2 * k + 1)), .hperm (zh (2 * k)) .xmm5 (zh (2 * k + 1)),
    .vsub (.lo .xmm0) (.hi (zh (2 * k))) (.lo .xmm1), .vadd (.hi (zh (2 * k))) (.hi (zh (2 * k))) (.lo .xmm1),
    .row .xmm13 (119 - 3 * k), .row .xmm12 (120 - 3 * k), .row .xmm14 (121 - 3 * k),
    .mulh (zh (2 * k + 1)) .xmm0 .xmm13 .xmm12 .xmm14,
    .hmov .xmm1 (zh (2 * k + 1)), .lperm .xmm1 .xmm7 (zh (2 * k)), .hperm (zh (2 * k + 1)) .xmm8 (zh (2 * k)),
    .vmov (.hi (zh (2 * k))) (.lo .xmm1)]
def minv (k : Nat) : List M :=
  [.row8 .xmm13 (16 - 2 * k), .row8 .xmm12 (17 - 2 * k),
    .vsub (.lo .xmm0) (.hi (zh (2 * k))) (.hi (zh (2 * k + 1))), .vadd (.hi (zh (2 * k))) (.hi (zh (2 * k))) (.hi (zh (2 * k + 1))),
    .mulh (zh (2 * k + 1)) .xmm0 .xmm13 .xmm12 .xmm12,
    .hmov .xmm1 (zh (2 * k + 1)), .lperm .xmm1 .xmm5 (zh (2 * k)), .hperm (zh (2 * k + 1)) .xmm6 (zh (2 * k)),
    .vmov (.hi (zh (2 * k))) (.lo .xmm1)]
def mibf (a b : Nat) (z zn : XReg) : List M :=
  [.vsub (.lo .xmm0) (.hi (zh b)) (.hi (zh a)), .vadd (.hi (zh a)) (.hi (zh a)) (.hi (zh b)), .mulh (zh b) .xmm0 z zn zn]
def minv16 (t : Nat) : List M :=
  [.row .xmm7 (34 - 6 * t), .row .xmm8 (35 - 6 * t), .row .xmm10 (36 - 6 * t), .row .xmm11 (37 - 6 * t),
    .row .xmm12 (38 - 6 * t), .row .xmm13 (39 - 6 * t)] ++
  mibf (4 * t) (4 * t + 1) .xmm12 .xmm13 ++ mibf (4 * t + 2) (4 * t + 3) .xmm10 .xmm11 ++
  mibf (4 * t) (4 * t + 2) .xmm7 .xmm8 ++ mibf (4 * t + 1) (4 * t + 3) .xmm7 .xmm8
def minvLast (a b : Nat) (s d : XReg) : List M :=
  [.vsub (.lo d) (.hi (zh b)) (.hi (zh a)), .vadd (.lo s) (.hi (zh a)) (.hi (zh b)), .mul d .xmm7 .xmm8 .xmm8,
    .mul s .xmm14 .xmm1 .xmm1, .cadd s, .cadd d, .st a s, .st b d]
def minv64 (t : Nat) : List M :=
  mibf t (t + 4) .xmm12 .xmm13 ++ mibf (t + 8) (t + 12) .xmm10 .xmm11 ++
    minvLast t (t + 8) .xmm0 .xmm3 ++ minvLast (t + 4) (t + 12) .xmm5 .xmm6

/-- `nttInv`, between its prologue and its epilogue. -/
def inv : P :=
  .seq (.blk ([.row .xmm5 8, .row .xmm6 9, .row .xmm7 4, .row .xmm8 5] ++ (List.range 8).flatMap minv1 ++ [.at_ 96])) <|
  .seq (.rax (.blk ([.r8s 18, .row8 .xmm5 18, .row8 .xmm6 19] ++ (List.range 8).flatMap minv))) <|
  .seq (.blk ((List.range 4).flatMap minv16)) <|
  .blk ([.row .xmm10 12, .row .xmm11 13, .row .xmm12 14, .row .xmm13 15, .row .xmm7 40,
    .row .xmm8 41, .row .xmm14 42, .row .xmm1 43] ++ (List.range 4).flatMap minv64)

/-- The coefficients of the polynomial, sixteen in each. -/
def coeffs : List Y := (List.range 16).map fun j => (List.range 16).map fun e => .v 0 (16 * j + e)

/-- The indices of `zmul` in `xmm9`, and `hr` in `zmm16`–`zmm31` and `m` in memory. -/
def start (hr m : List Y) : St := ⟨(List.replicate 16 []).set 9 ((rows.getD 1 []).map .c), hr, m, 0, 33554432⟩

/-- The polynomial in `zmm16`–`zmm31`. -/
def initH : St := start coeffs (List.replicate 16 [])

def outOk : Option St → Bool
  | some σ => (List.range 16).all fun j => isOut 16 (16 * j) (σ.mem.getD j [])
  | none => false

/-! ## The instructions, doubleword by doubleword -/

/-- `s'` is `s` with the doublewords of `d` set to `v 0` to `v 15`. -/
structure DUpd (s s' : State) (d : XReg) (v : Nat → BitVec 32) : Prop where
  val : ∀ e < 16, s'.zdword d e = v e
  other : ∀ r, r ≠ d → ∀ e < 16, s'.zdword r e = s.zdword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  hi : HKeep s s'

theorem DUpd.setZ (s : State) (d : XReg) (f : Nat → BitVec 128) :
    DUpd s (s.setZ d (f 0) (f 1) (f 2) (f 3)) d (fun e => dword (f (e / 4)) (e % 4)) :=
  ⟨fun e he => by rw [State.zdword, State.zlane_setZ _ _ _ _ _ _ _ (by omega_using [he]), ifp rfl,
      pick4_lanes f (by omega_using [he])],
    fun r hr e he => by rw [State.zdword, State.zlane_setZ _ _ _ _ _ _ _ (by omega_using [he]), ifn hr]; rfl,
    State.setZ_gpr .., State.setZ_mem .., State.setZ_rd .., State.setZ_wr .., rfl, ⟨rfl, rfl⟩⟩

theorem DUpd.congr {s s' : State} {d : XReg} {v w : Nat → BitVec 32} (h : DUpd s s' d v) (hv : ∀ e < 16, v e = w e) :
    DUpd s s' d w := { h with val := fun e he => (h.val e he).trans (hv e he) }

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_zop {o : ZOp} {d : XReg} {v : Nat → BitVec 32} (h : DUpd s (o.exec s) d v)
    (k : ∀ s', DUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.zop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

end

theorem upd_bin (op : ZBinOp) (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin op d a b).exec s) d fun e => dword (op.sse.eval (s.zlane a (e / 4)) (s.zlane b (e / 4))) (e % 4) :=
  DUpd.setZ s d fun l => op.sse.eval (s.zlane a l) (s.zlane b l)

theorem mod4_lt (e : Nat) : e % 4 < 4 := Nat.mod_lt _ (by decide)

theorem upd_addd (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin .vpaddd d a b).exec s) d fun e => s.zdword a e + s.zdword b e :=
  (upd_bin ..).congr fun e _ => dword_paddd _ _ (mod4_lt e)

theorem upd_subd (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin .vpsubd d a b).exec s) d fun e => s.zdword a e - s.zdword b e :=
  (upd_bin ..).congr fun e _ => dword_psubd _ _ (mod4_lt e)

theorem dword_pmulld (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .pmulld a b) i = dword a i * dword b i := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp [XBinOp.eval]

theorem upd_mulld (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin .vpmulld d a b).exec s) d fun e => s.zdword a e * s.zdword b e :=
  (upd_bin ..).congr fun e _ => dword_pmulld _ _ (mod4_lt e)

theorem upd_minud (s : State) (d a b : XReg) : DUpd s ((ZOp.zbin .vpminud d a b).exec s) d fun e =>
      if (s.zdword a e).ult (s.zdword b e) then s.zdword a e else s.zdword b e :=
  (upd_bin ..).congr fun e _ => dword_pminud _ _ (mod4_lt e)

theorem upd_mov (s : State) (d a : XReg) : DUpd s ((ZOp.vmovdqa64 d a).exec s) d fun e => s.zdword a e :=
  DUpd.setZ s d fun l => s.zlane a l

theorem perm_get {s : State} {d a b : XReg} {j k : Nat} (h : (s.zdword a j).toNat % 32 = k) :
    s.perm2Dword d a b j = if k < 16 then s.zdword d k else s.zdword b (k - 16) := by subst h; rfl

theorem upd_perm (s : State) (d a b : XReg) :
    DUpd s ((ZOp.vpermt2d d a b).exec s) d (s.perm2Dword d a b) :=
  (DUpd.setZ s d fun i => ofDwords (s.perm2Dword d a b (4 * i)) (s.perm2Dword d a b (4 * i + 1))
      (s.perm2Dword d a b (4 * i + 2)) (s.perm2Dword d a b (4 * i + 3))).congr fun e _ => by
    rcases (by omega_using [] : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;>
      rw [h] <;> simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3] <;>
      exact congrArg _ (by omega_using [h])

/-- Quadword `j` of a register. -/
def zq (s : State) (r : XReg) (j : Nat) : BitVec 64 := qword (s.zlane r (j / 2)) (j % 2)

theorem zdword_zq (s : State) (r : XReg) (e : Nat) : s.zdword r e = (zq s r (e / 2)).extractLsb' (32 * (e % 2)) 32 := by
  rw [State.zdword, zq, show e / 2 / 2 = e / 4 by omega_using []]
  rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h <;> rw [h]
  · rw [show e % 4 = 2 * (e / 2 % 2) by omega_using [h], dword_lo]
  · rw [show e % 4 = 2 * (e / 2 % 2) + 1 by omega_using [h], dword_hi]

theorem mod2_lt (e : Nat) : e % 2 < 2 := Nat.mod_lt _ (by decide)

theorem upd_binq {f : BitVec 128 → BitVec 128 → Nat → BitVec 64} (op : ZBinOp)
    (hf : ∀ x y, ∀ i < 2, qword (op.sse.eval x y) i = f x y i) (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin op d a b).exec s) d fun e =>
      (f (s.zlane a (e / 2 / 2)) (s.zlane b (e / 2 / 2)) (e / 2 % 2)).extractLsb' (32 * (e % 2)) 32 :=
  (upd_bin ..).congr fun e _ => by
    rw [← hf _ _ _ (mod2_lt _), show e / 2 / 2 = e / 4 by omega_using []]
    rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h <;> rw [h]
    · rw [show e % 4 = 2 * (e / 2 % 2) by omega_using [h], dword_lo]
    · rw [show e % 4 = 2 * (e / 2 % 2) + 1 by omega_using [h], dword_hi]

theorem upd_muldq (s : State) (d a b : XReg) : DUpd s ((ZOp.zbin .vpmuldq d a b).exec s) d fun e =>
      (mulS (s.zdword a (2 * (e / 2))) (s.zdword b (2 * (e / 2)))).extractLsb' (32 * (e % 2)) 32 :=
  (upd_binq .vpmuldq (fun _ _ _ hi => qword_pmuldq _ _ hi) s d a b).congr fun e _ => by
    simp only [State.zdword, show 2 * (e / 2) / 4 = e / 2 / 2 by omega_using [], show 2 * (e / 2) % 4 = 2 * (e / 2 % 2) by omega_using []]

/-- What a block leaves of the state: the doublewords of registers other than `ds`, and all but the registers. -/
structure Same (ds : List XReg) (s s' : State) : Prop where
  other : ∀ r, r ∉ ds → ∀ e < 16, s'.zdword r e = s.zdword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  hi : HKeep s s'

theorem DUpd.same {s s' : State} {d : XReg} {v : Nat → BitVec 32} (h : DUpd s s' d v) : Same [d] s s' :=
  ⟨fun r hr => h.other r (by simpa using hr), h.gpr, h.mem, h.rd, h.wr, h.syms, h.hi⟩

theorem Same.trans {ds ds' : List XReg} {s s' s'' : State} (h : Same ds s s') (h' : Same ds' s' s'') : Same (ds ++ ds') s s'' :=
  ⟨fun r hr e he => by
      rw [List.mem_append, not_or] at hr; rw [h'.other r hr.2 e he, h.other r hr.1 e he],
    h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms, h.hi.trans h'.hi⟩

theorem Same.mono {ds ds' : List XReg} {s s' : State} (h : Same ds s s') (hs : ∀ r ∈ ds, r ∈ ds') : Same ds' s s' :=
  { h with other := fun r hr => h.other r fun h => hr (hs r h) }

theorem qword_psrlq (x : BitVec 128) {n : BitVec 8} (hn : n.toNat < 64) {i : Nat} (hi : i < 2) :
    qword (XShiftOp.eval .psrlq x n) i = qword x i >>> n.toNat := by
  simp only [XShiftOp.eval, show ¬ 63 < n.toNat by omega_using [hn], ite_false]
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _

theorem upd_srlq (s : State) (d a : XReg) {n : BitVec 8} (hn : n.toNat < 64) :
    DUpd s ((ZOp.vshift .vpsrlq d a n).exec s) d fun e => (zq s a (e / 2) >>> n.toNat).extractLsb' (32 * (e % 2)) 32 :=
  (DUpd.setZ s d fun l => XShiftOp.eval .psrlq (s.zlane a l) n).congr fun e _ => by
    rw [zq, ← qword_psrlq _ hn (mod2_lt _), show e / 2 / 2 = e / 4 by omega_using []]
    rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h <;> rw [h]
    · rw [show e % 4 = 2 * (e / 2 % 2) by omega_using [h], dword_lo]
    · rw [show e % 4 = 2 * (e / 2 % 2) + 1 by omega_using [h], dword_hi]

/-! ## Those on `zmm16`–`zmm31` -/

/-- `DUpd` of one of `zmm16`–`zmm31`. -/
structure HUpd (s s' : State) (d : HReg) (v : Nat → BitVec 32) : Prop where
  val : ∀ e < 16, s'.vzdword (.hi d) e = v e
  other : ∀ r, r ≠ d → ∀ e < 16, s'.vzdword (.hi r) e = s.vzdword (.hi r) e
  lo : ∀ r e, s'.zdword r e = s.zdword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem HUpd.setZH (s : State) (d : HReg) (f : Nat → BitVec 128) :
    HUpd s (s.setZH d (f 0) (f 1) (f 2) (f 3)) d (fun e => dword (f (e / 4)) (e % 4)) :=
  ⟨fun e he => by
      rw [State.vzdword, State.vz, State.zlaneH_setZH _ _ _ _ _ _ _ (by omega_using [he]), ifp rfl, pick4_lanes f (by omega_using [he])],
    fun r hr e he => by rw [State.vzdword, State.vz, State.zlaneH_setZH _ _ _ _ _ _ _ (by omega_using [he]), ifn hr]; rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HUpd.congr {s s' : State} {d : HReg} {v w : Nat → BitVec 32} (h : HUpd s s' d v) (hv : ∀ e < 16, v e = w e) :
    HUpd s s' d w := { h with val := fun e he => (h.val e he).trans (hv e he) }

theorem hupd_add (s : State) (d a : HReg) (b : XReg) :
    HUpd s ((E5Op.dbin .vpaddd (.hi d) (.hi a) (.lo b)).exec s) d fun e => s.vzdword (.hi a) e + s.zdword b e :=
  (HUpd.setZH s d fun l => XBinOp.eval .paddd (s.zlaneH a l) (s.zlane b l)).congr fun e _ => dword_paddd _ _ (mod4_lt e)

theorem hupd_sub (s : State) (d a : HReg) (b : XReg) :
    HUpd s ((E5Op.dbin .vpsubd (.hi d) (.hi a) (.lo b)).exec s) d fun e => s.vzdword (.hi a) e - s.zdword b e :=
  (HUpd.setZH s d fun l => XBinOp.eval .psubd (s.zlaneH a l) (s.zlane b l)).congr fun e _ => dword_psubd _ _ (mod4_lt e)

theorem upd_hmov (s : State) (d : XReg) (a : HReg) :
    DUpd s ((E5Op.vmovdqa64 (.lo d) (.hi a)).exec s) d fun e => s.vzdword (.hi a) e :=
  DUpd.setZ s d fun l => s.zlaneH a l

/-- Four doublewords for each lane, one by one. -/
theorem dword_four (f : Nat → BitVec 32) (e : Nat) :
    dword (ofDwords (f (4 * (e / 4))) (f (4 * (e / 4) + 1)) (f (4 * (e / 4) + 2)) (f (4 * (e / 4) + 3))) (e % 4) = f e := by
  rcases (by omega_using [] : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;>
    rw [h] <;> simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3] <;>
    exact congrArg _ (by omega_using [h])

theorem upd_lperm (s : State) (d i : XReg) (b : HReg) :
    DUpd s ((E5Op.vpermt2d (.lo d) (.lo i) (.hi b)).exec s) d (s.vperm2Dword (.lo d) (.lo i) (.hi b)) :=
  (DUpd.setZ s d fun l => ofDwords (s.vperm2Dword (.lo d) (.lo i) (.hi b) (4 * l)) (s.vperm2Dword (.lo d) (.lo i) (.hi b) (4 * l + 1))
    (s.vperm2Dword (.lo d) (.lo i) (.hi b) (4 * l + 2)) (s.vperm2Dword (.lo d) (.lo i) (.hi b) (4 * l + 3))).congr fun e _ => dword_four _ e

theorem hupd_perm (s : State) (d : HReg) (i : XReg) (b : HReg) :
    HUpd s ((E5Op.vpermt2d (.hi d) (.lo i) (.hi b)).exec s) d (s.vperm2Dword (.hi d) (.lo i) (.hi b)) :=
  (HUpd.setZH s d fun l => ofDwords (s.vperm2Dword (.hi d) (.lo i) (.hi b) (4 * l)) (s.vperm2Dword (.hi d) (.lo i) (.hi b) (4 * l + 1))
    (s.vperm2Dword (.hi d) (.lo i) (.hi b) (4 * l + 2)) (s.vperm2Dword (.hi d) (.lo i) (.hi b) (4 * l + 3))).congr fun e _ => dword_four _ e

theorem vperm_get {s : State} {d a b : VReg} {j k : Nat} (h : (s.vzdword a j).toNat % 32 = k) :
    s.vperm2Dword d a b j = if k < 16 then s.vzdword d k else s.vzdword b (k - 16) := by subst h; rfl

/-! Of any of the thirty-two registers, into `zmm0`–`zmm15` (`vupd`) or `zmm16`–`zmm31` (`hvupd`). -/

theorem vupd_add (s : State) (d : XReg) (a b : VReg) :
    DUpd s ((E5Op.dbin .vpaddd (.lo d) a b).exec s) d fun e => s.vzdword a e + s.vzdword b e :=
  (DUpd.setZ s d fun l => XBinOp.eval .paddd (s.vz a l) (s.vz b l)).congr fun e _ => dword_paddd _ _ (mod4_lt e)

theorem vupd_sub (s : State) (d : XReg) (a b : VReg) :
    DUpd s ((E5Op.dbin .vpsubd (.lo d) a b).exec s) d fun e => s.vzdword a e - s.vzdword b e :=
  (DUpd.setZ s d fun l => XBinOp.eval .psubd (s.vz a l) (s.vz b l)).congr fun e _ => dword_psubd _ _ (mod4_lt e)

theorem vupd_mov (s : State) (d : XReg) (a : VReg) :
    DUpd s ((E5Op.vmovdqa64 (.lo d) a).exec s) d fun e => s.vzdword a e :=
  DUpd.setZ s d fun l => s.vz a l

theorem hvupd_add (s : State) (d : HReg) (a b : VReg) :
    HUpd s ((E5Op.dbin .vpaddd (.hi d) a b).exec s) d fun e => s.vzdword a e + s.vzdword b e :=
  (HUpd.setZH s d fun l => XBinOp.eval .paddd (s.vz a l) (s.vz b l)).congr fun e _ => dword_paddd _ _ (mod4_lt e)

theorem hvupd_sub (s : State) (d : HReg) (a b : VReg) :
    HUpd s ((E5Op.dbin .vpsubd (.hi d) a b).exec s) d fun e => s.vzdword a e - s.vzdword b e :=
  (HUpd.setZH s d fun l => XBinOp.eval .psubd (s.vz a l) (s.vz b l)).congr fun e _ => dword_psubd _ _ (mod4_lt e)

theorem hvupd_mov (s : State) (d : HReg) (a : VReg) :
    HUpd s ((E5Op.vmovdqa64 (.hi d) a).exec s) d fun e => s.vzdword a e :=
  HUpd.setZH s d fun l => s.vz a l

/-- `x` times a constant `z` whose quotient by `q` is `n`. -/
def shoupD (x z n : BitVec 32) : BitVec 32 := x * z - (mulS x n).extractLsb' 32 32 * 8380417#32

/-- `zmul` but its last instruction, which leaves the product as the difference of `x` and `xmm2`. -/
theorem zmul6_ok {x z n0 n1 : XReg} {s : State} (hx : x ∉ [XReg.xmm2, .xmm4, .xmm9, .xmm15]) (hz : z ∉ [XReg.xmm2, .xmm4])
    (h0 : n0 ≠ .xmm4) (h1 : n1 ∉ [XReg.xmm2, .xmm4]) (hq : ∀ e < 16, s.zdword .xmm15 e = 8380417#32)
    (h9 : ∀ e < 16, (s.zdword .xmm9 e).toNat = e / 2 * 2 + 1 + 16 * (e % 2)) :
    WP isa (.block ((zmul x z n0 n1).take 6)) s fun s' => Same [x, .xmm2, .xmm4] s s' ∧ ∀ e < 16, s'.zdword x e - s'.zdword .xmm2 e =
      shoupD (s.zdword x e) (s.zdword z e) (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hz h1
  obtain ⟨x2, x4, x9, x15⟩ := hx
  obtain ⟨z2, z4⟩ := hz
  obtain ⟨n2, n4⟩ := h1
  refine wp_zop (upd_srlq s .xmm4 x (n := 32) (by decide)) fun s1 u1 => wp_zop (upd_muldq s1 .xmm2 x n0) fun s2 u2 =>
    wp_zop (upd_muldq s2 .xmm4 .xmm4 n1) fun s3 u3 => wp_zop (upd_perm s3 .xmm2 .xmm9 .xmm4) fun s4 u4 =>
    wp_zop (upd_mulld s4 x x z) fun s5 u5 => wp_zop (upd_mulld s5 .xmm2 .xmm2 .xmm15) fun s6 u6 => WP.block_nil
      ⟨((u1.same.trans (u2.same.trans (u3.same.trans u4.same))).trans (u5.same.trans u6.same)).mono (by simp),
        fun e he => ?_⟩
  have h4 : s4.zdword .xmm2 e = (mulS (s.zdword x e) (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1))).extractLsb' 32 32 := by
    rw [u4.val e he, perm_get (k := e / 2 * 2 + 1 + 16 * (e % 2)) (by
      rw [u3.other _ (by decide) e he, u2.other _ (by decide) e he, u1.other _ (by decide) e he, h9 e he]; omega_using [he])]
    rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h
    · rw [ifp (by omega_using [he, h]), ifp h, u3.other _ (by decide) _ (by omega_using [he, h]), u2.val _ (by omega_using [he, h]),
        show 2 * ((e / 2 * 2 + 1 + 16 * (e % 2)) / 2) = e by omega_using [h], show (e / 2 * 2 + 1 + 16 * (e % 2)) % 2 = 1 by omega_using [h],
        u1.other x x4 e he, u1.other n0 h0 e he]
    · have h' : e % 2 ≠ 0 := by omega_using [h]
      rw [ifn (by omega_using [h]), ifn h', u3.val _ (by omega_using [he, h]),
        show 2 * ((e / 2 * 2 + 1 + 16 * (e % 2) - 16) / 2) = e - 1 by omega_using [h],
        show (e / 2 * 2 + 1 + 16 * (e % 2) - 16) % 2 = 1 by omega_using [h], u2.other _ (by decide) _ (by omega_using [he]),
        u2.other n1 n2 _ (by omega_using [he]), u1.other n1 n4 _ (by omega_using [he]), u1.val _ (by omega_using [he]), zdword_zq s x e,
        show (e - 1) / 2 = e / 2 by omega_using [h], show (e - 1) % 2 = 0 by omega_using [h], h]
      refine congrArg (fun y => (mulS y _).extractLsb' 32 32) (BitVec.eq_of_toNat_eq ?_)
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]; rfl
  rw [u6.other x x2 e he, u6.val e he, u5.val e he, u5.other _ (Ne.symm x2) e he, u5.other _ (Ne.symm x15) e he, h4,
    u4.other x x2 e he, u4.other z z2 e he, u4.other _ (by decide) e he, u3.other x x4 e he, u3.other z z4 e he, u3.other _ (by decide) e he,
    u2.other x x2 e he, u2.other z z2 e he, u2.other _ (by decide) e he, u1.other x x4 e he, u1.other z z4 e he, u1.other _ (by decide) e he,
    hq e he]
  rfl

theorem zmul_ok {x z n0 n1 : XReg} {s : State} (hx : x ∉ [XReg.xmm2, .xmm4, .xmm9, .xmm15]) (hz : z ∉ [XReg.xmm2, .xmm4])
    (h0 : n0 ≠ .xmm4) (h1 : n1 ∉ [XReg.xmm2, .xmm4]) (hq : ∀ e < 16, s.zdword .xmm15 e = 8380417#32)
    (h9 : ∀ e < 16, (s.zdword .xmm9 e).toNat = e / 2 * 2 + 1 + 16 * (e % 2)) :
    WP isa (.block (zmul x z n0 n1)) s fun s' => Same [x, .xmm2, .xmm4] s s' ∧ ∀ e < 16, s'.zdword x e =
      shoupD (s.zdword x e) (s.zdword z e) (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1)) := by
  rw [show zmul x z n0 n1 = (zmul x z n0 n1).take 6 ++ [zb .vpsubd x x .xmm2] from rfl, WP.block_append_iff]
  exact WP.mono (zmul6_ok hx hz h0 h1 hq h9) fun s6 ⟨hS, hv⟩ => wp_zop (upd_subd s6 x x .xmm2) fun s7 u7 =>
    WP.block_nil ⟨(hS.trans u7.same).mono (by simp), fun e he => by rw [u7.val e he]; exact hv e he⟩

/-- `zmul` into one of `zmm16`–`zmm31`, after which `x` and `xmm2`, `xmm4` hold nothing followed. -/
theorem zmulh_ok {o : HReg} {x z n0 n1 : XReg} {s : State} (hx : x ∉ [XReg.xmm2, .xmm4, .xmm9, .xmm15]) (hz : z ∉ [XReg.xmm2, .xmm4])
    (h0 : n0 ≠ .xmm4) (h1 : n1 ∉ [XReg.xmm2, .xmm4]) (hq : ∀ e < 16, s.zdword .xmm15 e = 8380417#32)
    (h9 : ∀ e < 16, (s.zdword .xmm9 e).toNat = e / 2 * 2 + 1 + 16 * (e % 2)) :
    WP isa (.block (zmulh o x z n0 n1)) s fun s' => ∃ s6, Same [x, .xmm2, .xmm4] s s6 ∧ HUpd s6 s' o fun e =>
      shoupD (s.zdword x e) (s.zdword z e) (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1)) := by
  rw [zmulh, WP.block_append_iff]
  exact WP.mono (zmul6_ok hx hz h0 h1 hq h9) fun s6 ⟨hS, hv⟩ =>
    WP.block_cons_iff.mpr ⟨_, by simp only [zvsub, exec], WP.block_nil ⟨s6, hS, (hvupd_sub s6 o (.lo x) (.lo .xmm2)).congr hv⟩⟩

/-! ## The reductions -/

theorem zcadd_ok {x : XReg} {s : State} (hx : x ≠ .xmm2) (hx15 : x ≠ .xmm15) (hq : ∀ e < 16, s.zdword .xmm15 e = 8380417#32) :
    WP isa (.block (zcadd x)) s fun s' => Same [x, .xmm2] s s' ∧ ∀ e < 16, s'.zdword x e = csubS (caddS (s.zdword x e)) := by
  refine wp_zop (upd_addd s .xmm2 x .xmm15) fun s1 u1 => wp_zop (upd_minud s1 x x .xmm2) fun s2 u2 =>
    wp_zop (upd_subd s2 .xmm2 x .xmm15) fun s3 u3 => wp_zop (upd_minud s3 x x .xmm2) fun s4 u4 => WP.block_nil
      ⟨((u1.same.trans u2.same).trans (u3.same.trans u4.same)).mono (by simp), fun e he => ?_⟩
  rw [u4.val e he, u3.other x hx e he, u3.val e he, u2.other _ (Ne.symm hx15) e he, u1.other _ (by decide) e he, hq e he, u2.val e he, u1.other _ hx e he, u1.val e he, hq e he]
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

/-- `c` is a doubleword. -/
def cstOk : Cst → Bool
  | .ix i => Nat.blt i 32
  | _ => true

theorem zc_lt (k : Nat) : zc k < 8380417 := by
  unfold zc; split <;> [decide; split] <;> [decide; exact Nat.mod_lt _ (by decide)]

theorem val_lt {c : Cst} (h : cstOk c = true) : c.val < 4294967296 := by
  cases c with
  | q => decide
  | ix i => exact Nat.lt_trans (Nat.ble_eq.mp h) (by decide)
  | z k =>
    simp only [Cst.val, centered, Nat.reducePow]
    have := zc_lt k
    split <;> omega
  | zn k => exact Nat.mod_lt _ (by decide)

theorem rows_length : rows.length = 122 := by decide +kernel

theorem rows_all : rows.all (·.all cstOk) = true := by decide +kernel

/-- The constants are doublewords. -/
theorem rows_ok (k e : Nat) : ((rows.getD k []).getD e .q).val < 4294967296 := by
  refine val_lt ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases h : rows[k]? with _ | r
  · rfl
  · rcases h' : r[e]? with _ | c
    · simp only [Option.getD_some, h']; rfl
    · simp only [Option.getD_some, h']
      exact List.all_eq_true.mp (List.all_eq_true.mp rows_all r (List.mem_of_getElem? h)) c (List.mem_of_getElem? h')

theorem zTab_length : zTab.length = 976 := by
  rw [zTab, length_flatMap (m := 8) fun _ => by simp, rows_length]

theorem zTab_get {k i : Nat} (hk : k < 122) (hi : i < 8) : zTab.getD (8 * k + i) 0 =
    BitVec.ofNat 64 (((rows.getD k []).getD (2 * i) .q).val + 2 ^ 32 * ((rows.getD k []).getD (2 * i + 1) .q).val) := by
  rw [zTab, getD_flatMap (m := 8) (fun _ => by simp) [] 0 rows k i (by rw [rows_length]; exact hk) hi]
  simp [List.getD_eq_getElem?_getD, hi]

theorem pair_lo {a b : Nat} : (BitVec.ofNat 64 (a + 2 ^ 32 * b)).extractLsb' 0 32 = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (a + 4294967296 * b) % 18446744073709551616 % 4294967296 = a % 4294967296
  omega_using []

theorem pair_hi {a b : Nat} (ha : a < 4294967296) :
    (BitVec.ofNat 64 (a + 2 ^ 32 * b)).extractLsb' 32 32 = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (a + 4294967296 * b) % 18446744073709551616 / 4294967296 % 4294967296 = b % 4294967296
  omega_using [ha]

theorem ztbl_ok {s : State} {d : XReg} {m : MemOp} {k : Nat} (hk : k < 122) (hb : s.gpr m.base = s.syms zTbl)
    (hm : s.ea m - s.gpr m.base = BitVec.ofNat 64 (64 * k)) :
    WP isa (.block [.vmovdqu32Tbl d m zTbl zTab]) s fun s' =>
      DUpd s s' d fun e => BitVec.ofNat 32 ((rows.getD k []).getD e .q).val := by
  have hn : (s.ea m - s.gpr m.base).toNat = 64 * k := by
    rw [hm, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hk])
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [zTab_length]; omega_using [hk]⟩], WP.block_nil ?_⟩
  refine (DUpd.setZ s d fun l => zTab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ zTab.getD (64 * k / 8 + 2 * l) 0).congr
    fun e he => ?_
  obtain ⟨l, i, b, hl, hi, hb', rfl⟩ : ∃ l i b, l < 4 ∧ i < 2 ∧ b < 2 ∧ e = 4 * l + 2 * i + b :=
    ⟨e / 4, e % 4 / 2, e % 2, by omega_using [he], by omega_using [], by omega_using [], by omega_using []⟩
  rw [show (4 * l + 2 * i + b) / 4 = l by omega_using [hi, hb'], show (4 * l + 2 * i + b) % 4 = 2 * i + b by omega_using [hi, hb'],
    show 64 * k / 8 = 8 * k by omega_using [], zTab_get hk (by omega_using [hl]), zTab_get hk (by omega_using [hl])]
  have h4 : 4 * l + 2 * i + b = 2 * (2 * l + i) + b := by omega_using []
  rw [h4]
  rcases (by omega_using [hb'] : b = 0 ∨ b = 1) with rfl | rfl
  · refine (dword_lo _ _).trans ?_
    rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
    · rw [qword_app0, pair_lo]; rfl
    · rw [qword_app1, pair_lo]; rfl
  · rw [dword_hi]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
    · rw [qword_app0, pair_hi (rows_ok _ _)]; rfl
    · rw [qword_app1, pair_hi (rows_ok _ _)]

/-! ## Memory -/

theorem coeffAt_write512 (m : Mem) (p : Addr) {j : Nat} (hj : j < 16) (x : BitVec 512) {i : Nat} (hi : i < 256) :
    coeffAt (m.writeW (coeffAddr p (16 * j)) x) p i =
      if i / 16 = j then x.extractLsb' (32 * (i % 16)) 32 else coeffAt m p i := by
  split
  · rename_i h
    rw [coeffAt_eq, show coeffAddr p i = coeffAddr p (16 * j) + BitVec.ofNat 64 (4 * (i % 16)) by
      rw [coeffAddr_add, show 16 * j + i % 16 = i by omega_using [h]]]
    rw [show 32 * (i % 16) = 8 * (4 * (i % 16)) by omega_using []]
    exact readW_writeW_inside (k := 4 * (i % 16)) (n := 4) _ _ _ (by omega_using []) (by decide)
  · exact Mem.readW_writeW_sep (Offset.sep p (by omega_arith) (by omega_using [hi]) (by omega_using [hj])) (by decide)

theorem pR_contains64 (p : Addr) {j : Nat} (hj : j < 16) : (pR p).Contains (coeffAddr p (16 * j)) 64 :=
  Offset.contains_base p (by omega_using [hj]) (by omega_using [hj])

/-- Doublewords of 64 bytes of the polynomial. -/
theorem dword_readW512 (m : Mem) (p : Addr) (j : Nat) {e : Nat} (he : e < 16) :
    dword ((m.readW (coeffAddr p (16 * j)) 512).extractLsb' (128 * (e / 4)) 128) (e % 4) = coeffAt m p (16 * j + e) := by
  have h : dword ((m.readW (coeffAddr p (16 * j)) 512).extractLsb' (128 * (e / 4)) 128) (e % 4) =
      (m.readW (coeffAddr p (16 * j)) 512).extractLsb' (8 * (4 * e)) (8 * 4) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      decide_eq_true (show 32 * (e % 4) + i < 128 by omega_using [hi])]
    exact congrArg _ (by omega_using [])
  rw [h, readW_extract _ _ (by omega_using [he]), coeffAddr_add]
  rfl

/-- A load of sixteen coefficients, from a region of any size. -/
theorem zloadR_ok {s : State} {p : Addr} {d : XReg} {m : MemOp} {j : Nat} (hm : s.ea m = coeffAddr p (16 * j))
    (hw : InRegions (s.rd ++ s.wr) (coeffAddr p (16 * j)) 64) :
    WP isa (.block [.vmovdqu32Load d m]) s fun s' => DUpd s s' d fun e => coeffAt s.mem p (16 * j + e) := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.load512, hm]
    rw [ifp hw]; rfl, WP.block_nil ?_⟩
  exact (DUpd.setZ s d fun l => (s.mem.readW (coeffAddr p (16 * j)) 512).extractLsb' (128 * l) 128).congr fun e he => dword_readW512 _ _ _ he

theorem zload_ok {s : State} {p : Addr} {d : XReg} {m : MemOp} {j : Nat} (hj : j < 16) (hm : s.ea m = coeffAddr p (16 * j))
    (hw : pR p ∈ s.rd ++ s.wr) : WP isa (.block [.vmovdqu32Load d m]) s fun s' => DUpd s s' d fun e => coeffAt s.mem p (16 * j + e) :=
  zloadR_ok hm ⟨_, hw, pR_contains64 p hj⟩

theorem zstore_ok {s : State} {p : Addr} {r : XReg} {m : MemOp} {j : Nat} (hj : j < 16) (hm : s.ea m = coeffAddr p (16 * j))
    (hw : pR p ∈ s.wr) : WP isa (.block [.vmovdqu32Store m r]) s fun s' => Keep [] s s' ∧ (s'.syms = s.syms ∧ HKeep s s') ∧
      (∀ r e, s'.zdword r e = s.zdword r e) ∧ Frame [pR p] s.mem s'.mem ∧
      ∀ i < 256, coeffAt s'.mem p i = if i / 16 = j then s.zdword r (i % 16) else coeffAt s.mem p i := by
  refine WP.block_cons_iff.mpr ⟨s.setMem (s.mem.writeW (coeffAddr p (16 * j)) (s.zmm r)), by
    simp only [exec, State.store512_eq, hm]
    rw [ifp ⟨_, hw, pR_contains64 p hj⟩], WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun r e => ?_, ?_, fun i hi => ?_⟩⟩
  · rw [State.zdword, State.setMem_zlane]; rfl
  · exact (Frame.refl [pR p] s.mem).writeW (w := 512) (List.mem_singleton_self _) (s.zmm r) (pR_contains64 p hj)
  · refine (coeffAt_write512 s.mem p hj _ hi).trans ?_
    rw [State.zdword, ← State.zmm_extract s r (by omega_using []) (by omega_using []),
      show 8 * (16 * (i % 16 / 4) + 4 * (i % 16 % 4)) = 32 * (i % 16) by omega_using []]

theorem zhload_ok {s : State} {p : Addr} {d : HReg} {m : MemOp} {j : Nat} (hj : j < 16) (hm : s.ea m = coeffAddr p (16 * j))
    (hw : pR p ∈ s.rd ++ s.wr) : WP isa (.block [.e5Load (.hi d) m]) s fun s' => HUpd s s' d fun e => coeffAt s.mem p (16 * j + e) := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.load512, hm]
    rw [ifp ⟨_, hw, pR_contains64 p hj⟩]; rfl, WP.block_nil ?_⟩
  exact (HUpd.setZH s d fun l => (s.mem.readW (coeffAddr p (16 * j)) 512).extractLsb' (128 * l) 128).congr fun e he => dword_readW512 _ _ _ he

/-- The doublewords of four lanes. -/
theorem lanes_extract (f : Nat → BitVec 128) {e : Nat} (he : e < 16) :
    (f 3 ++ f 2 ++ f 1 ++ f 0 : BitVec 512).extractLsb' (32 * e) 32 = dword (f (e / 4)) (e % 4) := by
  obtain ⟨l, i, hl, hi, rfl⟩ : ∃ l i, l < 4 ∧ i < 4 ∧ e = 4 * l + i := ⟨e / 4, e % 4, by omega_using [he], by omega_using [], by omega_using []⟩
  rw [show (4 * l + i) / 4 = l by omega_using [hi], show (4 * l + i) % 4 = i by omega_using [hi]]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
    simp only [dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  · rw [ifp (by omega_using [hi, hk])]; exact congrArg _ (by omega_using [])
  · rw [ifn (by omega_using [hi, hk]), ifp (by omega_using [hi, hk])]; exact congrArg _ (by omega_using [])
  · rw [ifn (by omega_using [hi, hk]), ifn (by omega_using [hi, hk]), ifp (by omega_using [hi, hk])]; exact congrArg _ (by omega_using [])
  · rw [ifn (by omega_using [hi, hk]), ifn (by omega_using [hi, hk]), ifn (by omega_using [hi, hk])]; exact congrArg _ (by omega_using [])

theorem zhstore_ok {s : State} {p : Addr} {r : HReg} {m : MemOp} {j : Nat} (hj : j < 16) (hm : s.ea m = coeffAddr p (16 * j))
    (hw : pR p ∈ s.wr) : WP isa (.block [.e5Store m (.hi r)]) s fun s' => Keep [] s s' ∧ (s'.syms = s.syms ∧ HKeep s s') ∧
      (∀ r e, s'.zdword r e = s.zdword r e) ∧ Frame [pR p] s.mem s'.mem ∧
      ∀ i < 256, coeffAt s'.mem p i = if i / 16 = j then s.vzdword (.hi r) (i % 16) else coeffAt s.mem p i := by
  refine WP.block_cons_iff.mpr ⟨s.setMem (s.mem.writeW (coeffAddr p (16 * j)) (s.vz (.hi r) 3 ++ s.vz (.hi r) 2 ++ s.vz (.hi r) 1 ++ s.vz (.hi r) 0)), by
    simp only [exec, State.store512_eq, hm]
    rw [ifp ⟨_, hw, pR_contains64 p hj⟩], WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun r e => ?_, ?_, fun i hi => ?_⟩⟩
  · rw [State.zdword, State.setMem_zlane]; rfl
  · exact (Frame.refl [pR p] s.mem).writeW (w := 512) (List.mem_singleton_self _) _ (pR_contains64 p hj)
  · refine (coeffAt_write512 s.mem p hj _ hi).trans ?_
    rw [lanes_extract (s.vz (.hi r)) (by omega_using [])]; rfl

/-! ## Products by constants -/

/-- `x` times the constant `c`, as `zmul` computes it with those of the table. -/
def shoup (x : BitVec 32) (c : Nat) : BitVec 32 := shoupD x (BitVec.ofNat 32 (centered c)) (BitVec.ofNat 32 (quot c))

theorem natCast_toInt {n : Nat} (h : n < 4294967296) :
    (BitVec.ofNat 32 n).toInt = if n < 2147483648 then (n : Int) else n - 4294967296 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  split <;> split <;> omega

/-- The product is `x c` but for a multiple of `q`, in `[-q/4, 5q/4)`. -/
theorem shoup_toInt (x : BitVec 32) {c : Nat} (hc : c < 8380417) : ∃ m : Int, (shoup x c).toInt = x.toInt * c + 8380417 * m ∧
    -8380417 ≤ 4 * (shoup x c).toInt ∧ 4 * (shoup x c).toInt < 5 * 8380417 := by
  obtain ⟨z, d, hz, hd⟩ : ∃ z d : Int, (BitVec.ofNat 32 (centered c)).toInt = z ∧ z = c - 8380417 * d := by
    refine ⟨_, if c ≤ 4190208 then 0 else 1, rfl, ?_⟩
    rw [natCast_toInt (by unfold centered; split <;> omega_using [hc])]
    unfold centered; split <;> split <;> omega
  have hQ : quot c < 4294967296 ∧ 16760834 * quot c ≤ 8589934592 * c + 8380417 ∧ 8589934592 * c + 8380417 < 16760834 * quot c + 16760834 := by
    simp only [quot, Nat.reducePow]
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega_using [hc]))]
    omega_using [hc]
  obtain ⟨n, e, hn, he, e1, e2⟩ : ∃ n e : Int, (BitVec.ofNat 32 (quot c)).toInt = n ∧ 8589934592 * z = 16760834 * n + e ∧
      -8380417 ≤ e ∧ e ≤ 8380417 := by
    refine ⟨_, 8589934592 * z - 16760834 * (BitVec.ofNat 32 (quot c)).toInt, rfl, by omega_using [], ?_, ?_⟩ <;>
    · rw [← hz, natCast_toInt hQ.1, natCast_toInt (by unfold centered; split <;> omega_using [hc])]
      generalize quot c = Q at hQ
      unfold centered; simp only [Nat.reducePow]
      split <;> split <;> split <;> omega
  have hx := BitVec.le_toInt x; have hx' := BitVec.toInt_lt (x := x)
  have hM := mulS_toInt x (BitVec.ofNat 32 (quot c))
  rw [hn] at hM
  have hh : ((mulS x (BitVec.ofNat 32 (quot c))).extractLsb' 32 32).toInt = x.toInt * n / 4294967296 := by
    rw [← hM]
    generalize mulS x _ = S
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := S.isLt
    simp only [Nat.reducePow] at this ⊢
    split <;> split <;> omega
  have hv : (shoup x c).toInt = (x.toInt * z - x.toInt * n / 4294967296 * 8380417).bmod 4294967296 := by
    rw [shoup, shoupD, BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_mul, hh, hz, show (8380417#32).toInt = 8380417 by decide]
    simp
  have hxe : 8589934592 * (x.toInt * z) = 16760834 * (x.toInt * n) + x.toInt * e := by
    rw [Int.mul_left_comm, he, Int.mul_add, Int.mul_left_comm]
  have b := Int.natAbs_mul x.toInt e
  have b' : x.toInt.natAbs * e.natAbs ≤ 2147483648 * 8380417 := Nat.mul_le_mul (by omega_using [hx, hx']) (by omega_using [e1, e2])
  have hxz : x.toInt * z = x.toInt * c - 8380417 * (x.toInt * d) := by rw [hd, Int.mul_sub, Int.mul_left_comm]
  generalize x.toInt * n = A at *
  generalize x.toInt * e = B at *
  generalize x.toInt * z = C at *
  rw [Int.bmod_eq_of_le (by omega_using [hxe, b, b']) (by omega_using [hxe, b, b'])] at hv
  exact ⟨-(x.toInt * d) - A / 4294967296, by omega_using [hv, hxz], by omega_using [hv, hxe, b, b'], by omega_using [hv, hxe, b, b']⟩

/-! ## The terms hold -/

/-- The value of a doubleword, given those of the coefficients. -/
abbrev Ev := E → BitVec 32

/-- `e` holds of `w`. -/
def Hd (ev : Ev) (e : E) (w : BitVec 32) : Prop := e ≠ .junk → w = ev e

theorem Hd.junk {ev : Ev} {w : BitVec 32} : Hd ev .junk w := fun h => absurd rfl h

/-- The rules are right for the values `ev`. -/
structure Rules.Ok (R : Rules) (ev : Ev) : Prop where
  c : ∀ x, ev (.c x) = BitVec.ofNat 32 x.val
  add : ∀ a b, R.add a b ≠ .junk → a ≠ .junk ∧ b ≠ .junk ∧ ev (R.add a b) = ev a + ev b
  sub : ∀ a b, R.sub a b ≠ .junk → a ≠ .junk ∧ b ≠ .junk ∧ ev (R.sub a b) = ev a - ev b
  pr : ∀ a k, R.pr a k ≠ .junk → a ≠ .junk ∧ ev (R.pr a k) = shoup (ev a) (zc k)
  cadd : ∀ a, R.cadd a ≠ .junk → a ≠ .junk ∧ ev (R.cadd a) = csubS (caddS (ev a))

/-! ## Registers of terms -/

theorem get_map (f : E → E) (a : Y) (e : Nat) : Y.get (a.map f) e = .junk ∨ Y.get (a.map f) e = f (a.get e) := by
  simp only [Y.get, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[e]? <;> simp

theorem get_zipWith (f : E → E → E) (a b : Y) (e : Nat) :
    Y.get (a.zipWith f b) e = .junk ∨ Y.get (a.zipWith f b) e = f (a.get e) (b.get e) := by
  simp only [Y.get, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  cases a[e]? <;> cases b[e]? <;> simp

theorem get_mulL (R : Rules) : ∀ (a z n m : Y) (e : Nat), (mulL R a z n m).get e = .junk ∨
    (mulL R a z n m).get e = prE R (a.get e) (z.get e) (if e % 2 = 0 then n.get e else m.get (e - 1))
  | a :: b :: l, z :: z' :: zs, n :: _ :: ns, m :: _ :: ms, 0 | a :: b :: l, z :: z' :: zs, n :: _ :: ns, m :: _ :: ms, 1 => .inr rfl
  | a :: b :: l, z :: z' :: zs, n :: _ :: ns, m :: _ :: ms, e + 2 => (get_mulL R l zs ns ms e).imp id fun h => by
    refine h.trans (congrArg (prE R (Y.get l e) (Y.get zs e)) ?_)
    show _ = if (e + 2) % 2 = 0 then Y.get ns e else Y.get (_ :: _ :: ms) (e + 2 - 1)
    rw [Nat.add_mod_right]
    split
    · rfl
    · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega_using [‹¬ e % 2 = 0›]⟩
      rfl
  | [], _, _, _, _ | [_], _, _, _, _ | _ :: _ :: _, [], _, _, _ | _ :: _ :: _, [_], _, _, _ | _ :: _ :: _, _ :: _ :: _, [], _, _
  | _ :: _ :: _, _ :: _ :: _, [_], _, _ | _ :: _ :: _, _ :: _ :: _, _ :: _ :: _, [], _
  | _ :: _ :: _, _ :: _ :: _, _ :: _ :: _, [_], _ => .inl rfl

theorem permE_ne {a b : Y} {x : E} (h : permE a b x ≠ .junk) :
    ∃ i, i < 32 ∧ x = .c (.ix i) ∧ permE a b x = if i < 16 then a.get i else b.get (i - 16) := by
  unfold permE at h ⊢
  split at h
  · rename_i i
    refine ⟨i, ?_, rfl, ?_⟩
    · by_cases h1 : i < 16
      · omega_using [h1]
      · by_cases h2 : i < 32
        · exact h2
        · simp [Nat.blt_eq, h1, h2] at h
    · by_cases h1 : i < 16
      · simp [h1]
      · by_cases h2 : i < 32
        · simp [h1, h2]
        · simp [h1, h2] at h
  · exact absurd rfl h

theorem xh_inj {r r' : HReg} : xh r = xh r' ↔ r = r' := by
  cases r <;> cases r' <;> decide

theorem xh_lt (r : HReg) : xh r < 16 := by cases r <;> decide

theorem hreg_set {σ : St} (h : σ.hregs.length = 16) (d r : HReg) (v : Y) : (σ.hset d v).hreg r = if r = d then v else σ.hreg r := by
  simp only [St.hreg, St.hset, List.getD_eq_getElem?_getD]
  by_cases hr : r = d
  · subst hr; rw [List.getElem?_set_self (by rw [h]; exact xh_lt r), ifp rfl]; rfl
  · rw [List.getElem?_set_ne fun e => hr (xh_inj.mp e).symm, ifn hr]

theorem xi_inj {r r' : XReg} : xi r = xi r' ↔ r = r' := by
  cases r <;> cases r' <;> decide

theorem xi_lt (r : XReg) : xi r < 16 := by cases r <;> decide

theorem reg_set {σ : St} (h : σ.regs.length = 16) (d r : XReg) (v : Y) : (σ.set d v).reg r = if r = d then v else σ.reg r := by
  simp only [St.reg, St.set, List.getD_eq_getElem?_getD]
  by_cases hr : r = d
  · subst hr; rw [List.getElem?_set_self (by rw [h]; exact xi_lt r), ifp rfl]; rfl
  · rw [List.getElem?_set_ne fun e => hr (xi_inj.mp e).symm, ifn hr]

/-! ## The relation -/

/-- The terms `σ` hold of `s`, from a state `s₀` with the polynomial at `p`. -/
structure Rel (ev : Ev) (p : Addr) (s₀ : State) (σ : St) (s : State) : Prop where
  reg : ∀ r, ∀ e < 16, Hd ev ((σ.reg r).get e) (s.zdword r e)
  hreg : ∀ r, ∀ e < 16, Hd ev ((σ.hreg r).get e) (s.vzdword (.hi r) e)
  mem : ∀ j < 16, ∀ e < 16, Hd ev (Y.get (σ.mem.getD j []) e) (coeffAt s.mem p (16 * j + e))
  q : ∀ e < 16, s.zdword .xmm15 e = 8380417#32
  len : σ.regs.length = 16
  lenh : σ.hregs.length = 16
  lenm : σ.mem.length = 16
  dx : s.gpr .rdx = coeffAddr p (16 * σ.px)
  r8 : σ.pz < 33554432 → s.gpr .r8 = BitVec.ofNat 64 (64 * σ.pz)
  keep : Keep [.rax, .rcx, .rdx, .r8] s₀ s
  syms : s.syms = s₀.syms
  frame : Frame [pR p] s₀.mem s.mem

theorem HKeep.vzdword {s s' : State} (h : HKeep s s') (r : HReg) (e : Nat) : s'.vzdword (.hi r) e = s.vzdword (.hi r) e :=
  congrArg (dword · _) (h.lane r _)

/-- What holds of `s₀`. -/
structure Ctx (p : Addr) (s₀ : State) : Prop where
  di : s₀.gpr .rdi = p
  r9 : s₀.gpr .r9 = s₀.syms zTbl
  wr : pR p ∈ s₀.wr

section
variable {ev : Ev} {p : Addr} {s₀ : State} {σ : St} {s s' : State}

/-- Registers `ds` that change. -/
theorem Rel.same (h : Rel ev p s₀ σ s) {ds : List XReg} {rg : List Y} (hs : Same ds s s') (hd : .xmm15 ∉ ds)
    (hl : rg.length = 16) (hv : ∀ r, ∀ e < 16, Hd ev ((St.reg { σ with regs := rg } r).get e) (s'.zdword r e)) :
    Rel ev p s₀ { σ with regs := rg } s' where
  reg := hv
  hreg r e he := by rw [HKeep.vzdword hs.hi]; exact h.hreg r e he
  mem j hj e he := by rw [hs.mem]; exact h.mem j hj e he
  q e he := by rw [hs.other _ hd e he]; exact h.q e he
  len := hl
  lenh := h.lenh
  lenm := h.lenm
  dx := by rw [hs.gpr]; exact h.dx
  r8 := by rw [hs.gpr]; exact h.r8
  keep := ⟨fun r hr => by rw [hs.gpr]; exact h.keep.1 r hr, hs.rd.trans h.keep.2.1, hs.wr.trans h.keep.2.2⟩
  syms := hs.syms.trans h.syms
  frame := by rw [hs.mem]; exact h.frame

/-- One of `zmm16`–`zmm31` that becomes `v`. -/
theorem Rel.hset (h : Rel ev p s₀ σ s) {d : HReg} {v : Y} {f : Nat → BitVec 32} (u : HUpd s s' d f)
    (hv : ∀ e < 16, Hd ev (v.get e) (f e)) : Rel ev p s₀ (σ.hset d v) s' where
  reg r e he := by rw [u.lo]; exact h.reg r e he
  hreg r e he := by
    rw [hreg_set h.lenh]
    split
    · rename_i hr; subst hr; rw [u.val e he]; exact hv e he
    · rename_i hr; rw [u.other r hr e he]; exact h.hreg r e he
  mem j hj e he := by rw [u.mem]; exact h.mem j hj e he
  q e he := by rw [u.lo]; exact h.q e he
  len := h.len
  lenh := by rw [St.hset, List.length_set]; exact h.lenh
  lenm := h.lenm
  dx := by rw [u.gpr]; exact h.dx
  r8 := by rw [u.gpr]; exact h.r8
  keep := ⟨fun r hr => by rw [u.gpr]; exact h.keep.1 r hr, u.rd.trans h.keep.2.1, u.wr.trans h.keep.2.2⟩
  syms := u.syms.trans h.syms
  frame := by rw [u.mem]; exact h.frame

/-- Register `k` of the polynomial's that a store makes `v`. -/
theorem Rel.store (hs : Rel ev p s₀ σ s) {k : Nat} (hk : k < 16) {v : Y} {f : Nat → BitVec 32} (hv : ∀ e < 16, Hd ev (v.get e) (f e))
    (h : Keep [] s s' ∧ (s'.syms = s.syms ∧ HKeep s s') ∧ (∀ r e, s'.zdword r e = s.zdword r e) ∧ Frame [pR p] s.mem s'.mem ∧
      ∀ i < 256, coeffAt s'.mem p i = if i / 16 = k then f (i % 16) else coeffAt s.mem p i) :
    Rel ev p s₀ { σ with mem := σ.mem.set k v } s' := by
  obtain ⟨ku, ⟨sy, hh⟩, hz, hf, hm⟩ := h
  exact {
    reg := fun r e he => by rw [hz]; exact hs.reg r e he
    hreg := fun r e he => by rw [HKeep.vzdword hh]; exact hs.hreg r e he
    mem := fun j hj e he => by
      rw [hm _ (by omega_using [hj, he]), show (16 * j + e) / 16 = j by omega_using [he], show (16 * j + e) % 16 = e by omega_using [he],
        List.getD_eq_getElem?_getD]
      split
      · rename_i h; subst h
        rw [List.getElem?_set_self (by rw [hs.lenm]; exact hj)]; exact hv e he
      · rename_i h
        rw [List.getElem?_set_ne (Ne.symm h), ← List.getD_eq_getElem?_getD]; exact hs.mem j hj e he
    q := fun e he => by rw [hz]; exact hs.q e he
    len := hs.len
    lenh := hs.lenh
    lenm := by simp only [List.length_set, hs.lenm]
    dx := by rw [ku.gpr (by simp)]; exact hs.dx
    r8 := by rw [ku.gpr (by simp)]; exact hs.r8
    keep := (hs.keep.trans ku).mono (by simp)
    syms := sy.trans hs.syms
    frame := hs.frame.trans hf }

/-- A register that becomes `v`. -/
theorem Rel.set1 (h : Rel ev p s₀ σ s) {d : XReg} {v : Y} (hs : Same [d] s s') (hd : d ≠ .xmm15)
    (hv : ∀ e < 16, Hd ev (v.get e) (s'.zdword d e)) : Rel ev p s₀ (σ.set d v) s' :=
  h.same hs (by simpa using hd.symm) (by rw [List.length_set]; exact h.len) fun r e he => by
    change Hd ev (((σ.set d v).reg r).get e) _
    rw [reg_set h.len]
    split
    · rename_i hr; subst hr; exact hv e he
    · rename_i hr; rw [hs.other r (by simpa using hr) e he]; exact h.reg r e he

/-- `set1`, and `xmm2` is forgotten. -/
theorem Rel.set2 (h : Rel ev p s₀ σ s) {d : XReg} {v : Y} (hs : Same [d, .xmm2] s s') (hd : d ≠ .xmm15)
    (hv : ∀ e < 16, Hd ev (v.get e) (s'.zdword d e)) : Rel ev p s₀ ((σ.set .xmm2 []).set d v) s' := by
  have hl : (σ.set .xmm2 []).regs.length = 16 := by rw [St.set, List.length_set]; exact h.len
  refine h.same hs (by simpa using hd.symm) (by rw [List.length_set]; exact hl) fun r e he => ?_
  change Hd ev ((((σ.set .xmm2 []).set d v).reg r).get e) _
  rw [reg_set hl, reg_set h.len]
  split
  · rename_i hr; subst hr; exact hv e he
  · split
    · exact Hd.junk
    · rename_i hr hr2; rw [hs.other r (by simp [hr, hr2]) e he]; exact h.reg r e he

/-- `set2`, and `xmm4` is forgotten. -/
theorem Rel.set3 (h : Rel ev p s₀ σ s) {d : XReg} {v : Y} (hs : Same [d, .xmm2, .xmm4] s s') (hd : d ≠ .xmm15)
    (hv : ∀ e < 16, Hd ev (v.get e) (s'.zdword d e)) : Rel ev p s₀ (((σ.set .xmm2 []).set .xmm4 []).set d v) s' := by
  have hl : (σ.set .xmm2 []).regs.length = 16 := by rw [St.set, List.length_set]; exact h.len
  have hl' : ((σ.set .xmm2 []).set .xmm4 []).regs.length = 16 := by rw [St.set, List.length_set]; exact hl
  refine h.same hs (by simpa using hd.symm) (by rw [List.length_set]; exact hl') fun r e he => ?_
  change Hd ev (((((σ.set .xmm2 []).set .xmm4 []).set d v).reg r).get e) _
  rw [reg_set hl', reg_set hl, reg_set h.len]
  split
  · rename_i hr; subst hr; exact hv e he
  · split
    · exact Hd.junk
    · split
      · exact Hd.junk
      · rename_i hr hr4 hr2; rw [hs.other r (by simp [hr, hr2, hr4]) e he]; exact h.reg r e he

/-- What any of the thirty-two registers holds. -/
theorem Rel.vreg (h : Rel ev p s₀ σ s) : ∀ (a : VReg), ∀ e < 16, Hd ev ((σ.vreg a).get e) (s.vzdword a e)
  | .lo r, e, he => h.reg r e he
  | .hi r, e, he => h.hreg r e he

/-- `s'` is `s` with `v` in `r`, and other flags. -/
structure One (r : Reg) (v : BitVec 64) (s s' : State) : Prop where
  val : s'.gpr r = v
  keep : Keep [r] s s'
  mem : s'.mem = s.mem
  zd : ∀ r e, s'.zdword r e = s.zdword r e
  syms : s'.syms = s.syms
  hi : HKeep s s'

/-- A general register but `rdx` and `r8`, or one of these. -/
theorem Rel.one (h : Rel ev p s₀ σ s) {r : Reg} {v : BitVec 64} (o : One r v s s') (hr : r ∈ [Reg.rax, .rcx, .rdx, .r8]) {px pz : Nat}
    (hdx : s'.gpr .rdx = coeffAddr p (16 * px)) (hr8 : pz < 33554432 → s'.gpr .r8 = BitVec.ofNat 64 (64 * pz)) :
    Rel ev p s₀ { σ with px := px, pz := pz } s' where
  reg r e he := by rw [o.zd]; exact h.reg r e he
  hreg r e he := by rw [HKeep.vzdword o.hi]; exact h.hreg r e he
  mem j hj e he := by rw [o.mem]; exact h.mem j hj e he
  q e he := by rw [o.zd]; exact h.q e he
  len := h.len
  lenh := h.lenh
  lenm := h.lenm
  dx := hdx
  r8 := hr8
  keep := (h.keep.trans o.keep).mono (by
    intro r' hr'; rcases List.mem_append.mp hr' with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hr)
  syms := o.syms.trans h.syms
  frame := by rw [o.mem]; exact h.frame

end

theorem one_of (s : State) (r : Reg) (v : BitVec 64) : One r v s (s.setReg r v) :=
  ⟨by rw [RegUpd.gpr_setReg, ifp rfl], ⟨fun r' hr => by rw [RegUpd.gpr_setReg, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl, ⟨rfl, rfl⟩⟩

theorem zadd_ok (s : State) (r : Reg) {k : Nat} (hk : k < 33554432) :
    WP isa (.block [zadd r k]) s (One r (s.gpr r + BitVec.ofNat 64 (64 * k)) s) := by
  rw [← sx_ofNat (n := 64 * k) (by omega_using [hk])]
  simp only [zadd]
  vrund
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl, ⟨rfl, rfl⟩⟩

theorem zsub_ok (s : State) {k : Nat} (hk : k < 33554432) :
    WP isa (.block [zsub k]) s (One .r8 (s.gpr .r8 - BitVec.ofNat 64 (64 * k)) s) := by
  rw [← sx_ofNat (n := 64 * k) (by omega_using [hk])]
  simp only [zsub]
  vrund
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl, ⟨rfl, rfl⟩⟩

theorem zat_ok (s : State) {k : Nat} (hk : k < 33554432) : WP isa (.block [zat k]) s (One .r8 (BitVec.ofNat 64 (64 * k)) s) := by
  have h : (BitVec.ofNat 32 (64 * k)).setWidth 64 = BitVec.ofNat 64 (64 * k) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hk]
  rw [← h]
  exact WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

theorem zfirst_ok (s : State) : WP isa (.block [zfirst]) s (One .rdx (s.gpr .rdi) s) :=
  WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

/-! ## Steps -/

theorem prE_ne {R : Rules} {a z n : E} (h : prE R a z n ≠ .junk) :
    ∃ k, z = .c (.z k) ∧ n = .c (.zn k) ∧ prE R a z n = R.pr a k := by
  unfold prE at h ⊢
  split at h
  · rename_i k k'
    by_cases hk : k' = k
    · subst hk; exact ⟨k', rfl, rfl, by simp⟩
    · simp [hk] at h
  · exact absurd rfl h

theorem isMrg_get : ∀ {n i : Nat} {a : Y}, isMrg n i a = true → ∀ e < n, a.get e = .c (.ix ((i + e) / 2 * 2 + 1 + 16 * ((i + e) % 2)))
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, .c (.ix j) :: l, h, e, he => by
    simp only [isMrg, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases e with
    | zero => rfl
    | succ e => exact (isMrg_get h e (Nat.lt_of_succ_lt_succ he)).trans (by rw [show i + (e + 1) = i + 1 + e by omega_using []])

theorem row_get {ev : Ev} (hR : ∀ x, ev (.c x) = BitVec.ofNat 32 x.val) (r : List Cst) (e : Nat) :
    Hd ev (Y.get (r.map .c) e) (BitVec.ofNat 32 (r.getD e .q).val) := by
  simp only [Y.get, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[e]? with
  | none => exact Hd.junk
  | some c => exact fun _ => (hR c).symm

/-- What a step leaves. -/
def Post (ev : Ev) (p : Addr) (s₀ : State) (σ : St) (s s' : State) : Prop :=
  Rel ev p s₀ σ s' ∧ s'.gpr .rcx = s.gpr .rcx ∧ s'.gpr .rax = s.gpr .rax

section
variable {R : Rules} {ev : Ev} (hR : R.Ok ev) {A B D I : Y} {a b d i : Nat → BitVec 32}
include hR

theorem add_hd (ha : ∀ e < 16, Hd ev (A.get e) (a e)) (hb : ∀ e < 16, Hd ev (B.get e) (b e)) {e : Nat} (he : e < 16) :
    Hd ev (Y.get (A.zipWith R.add B) e) (a e + b e) := by
  rcases get_zipWith R.add A B e with h | h <;> rw [h]
  · exact Hd.junk
  · intro hj
    obtain ⟨h1, h2, h3⟩ := hR.add _ _ hj
    rw [h3, ha e he h1, hb e he h2]

theorem sub_hd (ha : ∀ e < 16, Hd ev (A.get e) (a e)) (hb : ∀ e < 16, Hd ev (B.get e) (b e)) {e : Nat} (he : e < 16) :
    Hd ev (Y.get (A.zipWith R.sub B) e) (a e - b e) := by
  rcases get_zipWith R.sub A B e with h | h <;> rw [h]
  · exact Hd.junk
  · intro hj
    obtain ⟨h1, h2, h3⟩ := hR.sub _ _ hj
    rw [h3, ha e he h1, hb e he h2]

theorem perm_hd (hd : ∀ e < 16, Hd ev (D.get e) (d e)) (hi : ∀ e < 16, Hd ev (I.get e) (i e)) (hb : ∀ e < 16, Hd ev (B.get e) (b e))
    {e : Nat} (he : e < 16) {w : BitVec 32}
    (hw : ∀ k, (i e).toNat % 32 = k → w = if k < 16 then d k else b (k - 16)) : Hd ev (Y.get (I.map (permE D B)) e) w := by
  rcases get_map (permE D B) I e with h | h <;> rw [h]
  · exact Hd.junk
  · intro hj
    obtain ⟨k, hk, h1, h2⟩ := permE_ne hj
    have hx := hi e he (by rw [h1]; simp)
    rw [h1, hR.c] at hx
    rw [hw k (by rw [hx, Cst.val, BitVec.toNat_ofNat]; omega_using [hk])]
    rw [h2] at hj ⊢
    split
    · rename_i h'; rw [ifp h'] at hj; exact hd k h' hj
    · rename_i h'; rw [ifn h'] at hj; exact hb _ (by omega_using [hk]) hj

end

theorem wp_e5 {o : E5Op} {s : State} {Q : State → Prop} (h : Q (o.exec s)) : WP isa (.block [.e5op o]) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], WP.block_nil h⟩

theorem step_ok {R : Rules} {ev : Ev} (hR : R.Ok ev) {p : Addr} {s₀ : State} (hc : Ctx p s₀) {σ σ' : St} {s : State} {i : M}
    (hi : i.ok = true) (h : σ.step R i = some σ') (hs : Rel ev p s₀ σ s) :
    WP isa (.block i.code) s (Post ev p s₀ σ' s) := by
  cases i with
  | ld d k =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (zload_ok (p := p) hk (by rw [ea_atD, hs.dx, show 64 * k = 4 * (16 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add])
      (List.mem_append_right _ (by rw [hs.keep.2.2]; exact hc.wr))) fun s' u => ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_, by rw [u.gpr], by rw [u.gpr]⟩
    rw [u.val e he]; exact hs.mem _ hk e he
  | st k r =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    exact WP.mono (zstore_ok (p := p) hk (by rw [ea_atD, hs.dx, show 64 * k = 4 * (16 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add])
      (by rw [hs.keep.2.2]; exact hc.wr)) fun s' h => ⟨hs.store hk (hs.reg r) h, h.1.gpr (by simp), h.1.gpr (by simp)⟩
  | mov d a =>
    obtain rfl := Option.some.inj h
    exact wp_zop (upd_mov s d a) fun s' u => WP.block_nil ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact hs.reg a e he, by rw [u.gpr], by rw [u.gpr]⟩
  | add d a b =>
    obtain rfl := Option.some.inj h
    exact wp_zop (upd_addd s d a b) fun s' u => WP.block_nil ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact add_hd hR (hs.reg a) (hs.reg b) he, by rw [u.gpr], by rw [u.gpr]⟩
  | sub d a b =>
    obtain rfl := Option.some.inj h
    exact wp_zop (upd_subd s d a b) fun s' u => WP.block_nil ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact sub_hd hR (hs.reg a) (hs.reg b) he, by rw [u.gpr], by rw [u.gpr]⟩
  | perm d i b =>
    obtain rfl := Option.some.inj h
    exact wp_zop (upd_perm s d i b) fun s' u => WP.block_nil ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact perm_hd hR (hs.reg d) (hs.reg i) (hs.reg b) he fun k hk => perm_get hk, by rw [u.gpr], by rw [u.gpr]⟩
  | hld d k =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    exact WP.mono (zhload_ok (p := p) hk (by rw [ea_atD, hs.dx, show 64 * k = 4 * (16 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add])
      (List.mem_append_right _ (by rw [hs.keep.2.2]; exact hc.wr))) fun s' u => ⟨hs.hset u (hs.mem _ hk), by rw [u.gpr], by rw [u.gpr]⟩
  | hst k r =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    exact WP.mono (zhstore_ok (p := p) hk (by rw [ea_atD, hs.dx, show 64 * k = 4 * (16 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add])
      (by rw [hs.keep.2.2]; exact hc.wr)) fun s' h => ⟨hs.store hk (hs.hreg r) h, h.1.gpr (by simp), h.1.gpr (by simp)⟩
  | hmov d a =>
    obtain rfl := Option.some.inj h
    have u := upd_hmov s d a
    exact wp_e5 ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by rw [u.val e he]; exact hs.hreg a e he, by rw [u.gpr], by rw [u.gpr]⟩
  | hperm d i b =>
    obtain rfl := Option.some.inj h
    have u := hupd_perm s d i b
    exact wp_e5 ⟨hs.hset u fun e he => perm_hd hR (hs.hreg d) (hs.reg i) (hs.hreg b) he fun k hk => vperm_get hk, by rw [u.gpr], by rw [u.gpr]⟩
  | lperm d i b =>
    obtain rfl := Option.some.inj h
    have u := upd_lperm s d i b
    exact wp_e5 ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact perm_hd hR (hs.reg d) (hs.reg i) (hs.hreg b) he fun k hk => vperm_get hk, by rw [u.gpr], by rw [u.gpr]⟩
  | hadd d a b =>
    obtain rfl := Option.some.inj h
    have u := hupd_add s d a b
    exact wp_e5 ⟨hs.hset u fun e he => add_hd hR (hs.hreg a) (hs.reg b) he, by rw [u.gpr], by rw [u.gpr]⟩
  | hsub d a b =>
    obtain rfl := Option.some.inj h
    have u := hupd_sub s d a b
    exact wp_e5 ⟨hs.hset u fun e he => sub_hd hR (hs.hreg a) (hs.reg b) he, by rw [u.gpr], by rw [u.gpr]⟩
  | vadd d a b =>
    obtain rfl := Option.some.inj h
    cases d with
    | lo d =>
      have u := vupd_add s d a b
      exact wp_e5 ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
        rw [u.val e he]; exact add_hd hR (hs.vreg a) (hs.vreg b) he, by rw [u.gpr], by rw [u.gpr]⟩
    | hi d =>
      have u := hvupd_add s d a b
      exact wp_e5 ⟨hs.hset u fun e he => add_hd hR (hs.vreg a) (hs.vreg b) he, by rw [u.gpr], by rw [u.gpr]⟩
  | vsub d a b =>
    obtain rfl := Option.some.inj h
    cases d with
    | lo d =>
      have u := vupd_sub s d a b
      exact wp_e5 ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
        rw [u.val e he]; exact sub_hd hR (hs.vreg a) (hs.vreg b) he, by rw [u.gpr], by rw [u.gpr]⟩
    | hi d =>
      have u := hvupd_sub s d a b
      exact wp_e5 ⟨hs.hset u fun e he => sub_hd hR (hs.vreg a) (hs.vreg b) he, by rw [u.gpr], by rw [u.gpr]⟩
  | vmov d a =>
    obtain rfl := Option.some.inj h
    cases d with
    | lo d =>
      have u := vupd_mov s d a
      exact wp_e5 ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by rw [u.val e he]; exact hs.vreg a e he,
        by rw [u.gpr], by rw [u.gpr]⟩
    | hi d =>
      have u := hvupd_mov s d a
      exact wp_e5 ⟨hs.hset u fun e he => hs.vreg a e he, by rw [u.gpr], by rw [u.gpr]⟩
  | mulh o x z n0 n1 =>
    simp only [St.step, cond_eq_ite] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne] at hi
    obtain ⟨⟨⟨ix, iz⟩, i0⟩, i1⟩ := hi
    refine WP.mono (zmulh_ok (o := o) ix iz i0 i1 hs.q fun e he => ?_) fun s' ⟨s6, hS, u⟩ => ?_
    · have h := isMrg_get hk e he
      rw [Nat.zero_add] at h
      rw [hs.reg _ e he (by rw [h]; simp), h, hR.c, Cst.val, BitVec.toNat_ofNat]
      omega_using [he]
    · have h6 := hs.set3 (v := []) hS (fun h => ix (by rw [h]; simp)) fun e _ => Hd.junk
      refine ⟨h6.hset u fun e he => ?_, by rw [u.gpr, hS.gpr], by rw [u.gpr, hS.gpr]⟩
      rcases get_mulL R (σ.reg x) (σ.reg z) (σ.reg n0) (σ.reg n1) e with h | h <;> rw [h]
      · exact Hd.junk
      · intro hj
        obtain ⟨k, hz, hn, h3⟩ := prE_ne hj
        have ez := hs.reg z e he (by rw [hz]; simp)
        have en : (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1)) = BitVec.ofNat 32 (Cst.zn k).val := by
          split at hn
          · rename_i h; rw [ifp h, hs.reg n0 e he (by rw [hn]; simp), hn, hR.c]
          · rename_i h; rw [ifn h, hs.reg n1 _ (by omega_using [he]) (by rw [hn]; simp), hn, hR.c]
        rw [h3] at hj ⊢
        obtain ⟨h1, h2⟩ := hR.pr _ _ hj
        rw [en, ez, hz, hR.c, h2, hs.reg x e he h1]
        rfl
  | mul x z n0 n1 =>
    simp only [St.step, cond_eq_ite] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne] at hi
    obtain ⟨⟨⟨ix, iz⟩, i0⟩, i1⟩ := hi
    refine WP.mono (zmul_ok ix iz i0 i1 hs.q fun e he => ?_) fun s' ⟨u, hv⟩ => ⟨hs.set3 u (fun h => ix (by rw [h]; simp)) fun e he => ?_,
      by rw [u.gpr], by rw [u.gpr]⟩
    · have h := isMrg_get hk e he
      rw [Nat.zero_add] at h
      rw [hs.reg _ e he (by rw [h]; simp), h, hR.c, Cst.val, BitVec.toNat_ofNat]
      omega_using [he]
    · rcases get_mulL R (σ.reg x) (σ.reg z) (σ.reg n0) (σ.reg n1) e with h | h <;> rw [h]
      · exact Hd.junk
      · intro hj
        obtain ⟨k, hz, hn, h3⟩ := prE_ne hj
        have ez := hs.reg z e he (by rw [hz]; simp)
        have en : (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1)) = BitVec.ofNat 32 (Cst.zn k).val := by
          split at hn
          · rename_i h; rw [ifp h, hs.reg n0 e he (by rw [hn]; simp), hn, hR.c]
          · rename_i h; rw [ifn h, hs.reg n1 _ (by omega_using [he]) (by rw [hn]; simp), hn, hR.c]
        rw [h3] at hj ⊢
        obtain ⟨h1, h2⟩ := hR.pr _ _ hj
        rw [hv e he, en, ez, hz, hR.c, h2, hs.reg x e he h1]
        rfl
  | cadd x =>
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.and_eq_true, bne_iff_ne] at hi
    refine WP.mono (zcadd_ok hi.1 hi.2 hs.q) fun s' ⟨u, hv⟩ => ⟨hs.set2 u hi.2 fun e he => ?_, by rw [u.gpr], by rw [u.gpr]⟩
    rw [hv e he]
    rcases get_map R.cadd (σ.reg x) e with h | h <;> rw [h]
    · exact Hd.junk
    · intro hj
      obtain ⟨h1, h2⟩ := hR.cadd _ hj
      rw [h2, hs.reg x e he h1]
  | row d k =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (ztbl_ok hk (by rw [hs.keep.gpr (by simp), hc.r9, hs.syms]) (Offset.add_sub_cancel_left _ _))
      fun s' u => ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by rw [u.val e he]; exact row_get hR.c _ _,
        by rw [u.gpr], by rw [u.gpr]⟩
  | row8 d k =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (ztbl_ok hk (by rw [hs.keep.gpr (by simp), hc.r9, hs.syms]) (by
        simp only [State.ea, hs.r8 (by omega_using [hk])]
        rw [BitVec.add_assoc, Offset.add_sub_cancel_left, BitVec.mul_one, Nat.mul_add, BitVec.ofNat_add]
        rfl))
      fun s' u => ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by rw [u.val e he]; exact row_get hR.c _ _,
        by rw [u.gpr], by rw [u.gpr]⟩
  | first =>
    obtain rfl := Option.some.inj h
    refine WP.mono (zfirst_ok s) fun s' o => ⟨hs.one o (by simp) (pz := σ.pz) ?_ (by rw [o.keep.gpr (by simp)]; exact hs.r8),
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    rw [o.val, hs.keep.gpr (by simp), hc.di, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero]
  | at_ k =>
    obtain rfl := Option.some.inj h
    exact WP.mono (zat_ok s (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (px := σ.px) (by rw [o.keep.gpr (by simp)]; exact hs.dx) fun _ => o.val,
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
  | dx k =>
    obtain rfl := Option.some.inj h
    refine WP.mono (zadd_ok s .rdx (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (pz := σ.pz) ?_ (by rw [o.keep.gpr (by simp)]; exact hs.r8),
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    rw [o.val, hs.dx, show 64 * k = 4 * (16 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add]
  | r8 k =>
    obtain rfl := Option.some.inj h
    refine WP.mono (zadd_ok s .r8 (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (px := σ.px) (by rw [o.keep.gpr (by simp)]; exact hs.dx) ?_,
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    intro hp
    rw [o.val, hs.r8 (by omega_using [hp]), ← BitVec.ofNat_add, ← Nat.mul_add]
  | r8s k =>
    simp only [St.step, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (zsub_ok s (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (px := σ.px) (by rw [o.keep.gpr (by simp)]; exact hs.dx) ?_,
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    intro _
    rw [o.val, hs.r8 hk.2]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk.1
    rw [hj, Nat.add_sub_cancel_left, Nat.mul_add, BitVec.ofNat_add, Offset.add_sub_cancel_left]

/-! ## Programs -/

section
variable {R : Rules} {ev : Ev} (hR : R.Ok ev) {p : Addr} {s₀ : State} (hc : Ctx p s₀)
include hR hc

theorem run_ok : ∀ {l : List M} {σ σ' : St} {s : State}, l.all M.ok = true → σ.run R l = some σ' → Rel ev p s₀ σ s →
    WP isa (.block (l.flatMap M.code)) s (Post ev p s₀ σ' s)
  | [], _, _, _, _, h, hs => by cases h; exact WP.block_nil ⟨hs, rfl, rfl⟩
  | i :: l, σ, σ', s, ho, h, hs => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [List.flatMap_cons, WP.block_append_iff]
    exact WP.mono (step_ok hR hc ho.1 h1 hs) fun s1 ⟨hs1, c1, a1⟩ => WP.mono (run_ok ho.2 h2 hs1) fun s2 ⟨hs2, c2, a2⟩ =>
      ⟨hs2, c2.trans c1, a2.trans a1⟩

omit hR hc in
/-- The end of a loop's body. -/
theorem zdec_ok (s : State) (r : Reg) : WP isa (.block [.alu .sub r (.imm 1)]) s fun s' =>
    One r (s.gpr r - 1) s s' ∧ s'.zf = some (s.gpr r - 1 == 0) := by
  vrund
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl, ⟨rfl, rfl⟩⟩

omit hR hc in
theorem zcnt_ok (s : State) (r : Reg) {n : Nat} (hn : n < 256) :
    WP isa (.block [.mov32 r (.imm (BitVec.ofNat 32 n))]) s (One r (BitVec.ofNat 64 n) s) := by
  have h : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hn]
  rw [← h]
  exact WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

omit hR hc in
/-- A register that only counts. -/
theorem Rel.cnt {σ : St} {s s' : State} (h : Rel ev p s₀ σ s) {r : Reg} {v : BitVec 64} (hr : r ∈ [Reg.rax, .rcx]) (o : One r v s s') :
    Rel ev p s₀ σ s' := by
  obtain ⟨h1, h2, h3⟩ : r ∈ [Reg.rax, .rcx, .rdx, .r8] ∧ Reg.rdx ∉ [r] ∧ Reg.r8 ∉ [r] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide
  exact h.one o h1 (px := σ.px) (pz := σ.pz) (by rw [o.keep.gpr h2]; exact h.dx) (by rw [o.keep.gpr h3]; exact h.r8)

omit hR hc in
/-- A counted loop, whose body is `f` and keeps `G`. -/
theorem loop_ok {f : St → Option St} {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) {cnt : Reg} (hr : cnt ∈ [Reg.rax, .rcx])
    {c : Prog isa} {G : State → Prop}
    (hb : ∀ σ σ' s, f σ = some σ' → Rel ev p s₀ σ s → G s → WP isa c s fun s' => (Rel ev p s₀ σ' s' ∧ G s') ∧
      s'.gpr cnt = s.gpr cnt - 1 ∧ s'.zf = some (s.gpr cnt - 1 == 0))
    {σ σ' : St} {s : State} (h : iter f n σ = some σ') (hs : Rel ev p s₀ σ s) (hG : ∀ s', One cnt (BitVec.ofNat 64 n) s s' → G s') :
    WP isa (.seq (.block [.mov32 cnt (.imm (BitVec.ofNat 32 n))]) (.loop c .ne)) s fun s' => Rel ev p s₀ σ' s' ∧ G s' := by
  refine WP.seq (WP.mono (zcnt_ok s cnt hn') fun s1 o => ?_)
  refine wp_countdown (N := n) (by omega_using [hn']) hn (fun i s => ∃ σ1, iter f (n - i) σ1 = some σ' ∧ Rel ev p s₀ σ1 s ∧ G s)
    (fun i hi s ⟨σ1, h1, hs1, g1⟩ _ => ?_) (fun s ⟨σ1, h1, hs1, g1⟩ => ?_) ⟨σ, h, hs.cnt hr o, hG s1 o⟩ o.val
  · obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega_using [hi]⟩
    rw [hj] at h1
    obtain ⟨σ2, h2, h3⟩ := Option.bind_eq_some_iff.mp h1
    exact WP.mono (hb σ1 σ2 s h2 hs1 g1) fun s' ⟨⟨a, b⟩, d⟩ => ⟨⟨σ2, by rw [show n - (i + 1) = j by omega_using [hj]]; exact h3, a, b⟩, d⟩
  · rw [Nat.sub_self] at h1; cases h1; exact ⟨hs1, g1⟩

theorem prog_ok : ∀ {c : P} {σ σ' : St} {s : State}, c.ok = true → c.run R σ = some σ' → Rel ev p s₀ σ s →
    WP isa c.code s fun s' => Rel ev p s₀ σ' s' ∧ (c.noRax = true → s'.gpr .rax = s.gpr .rax)
  | .blk l, _, _, _, ho, h, hs => WP.mono (run_ok hR hc ho h hs) fun _ ⟨a, _, b⟩ => ⟨a, fun _ => b⟩
  | .seq c d, σ, σ', s, ho, h, hs => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.mp ho
    exact WP.seq (WP.mono (prog_ok o1 h1 hs) fun s1 ⟨hs1, a1⟩ => WP.mono (prog_ok o2 h2 hs1) fun s2 ⟨hs2, a2⟩ =>
      ⟨hs2, fun hn => (a2 (Bool.and_eq_true_iff.mp hn).2).trans (a1 (Bool.and_eq_true_iff.mp hn).1)⟩)
  | .rcx n l, σ, σ', s, ho, h, hs => by
    simp only [P.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ho
    refine WP.mono (loop_ok (cnt := .rcx) (G := fun s' => s'.gpr .rax = s.gpr .rax) ho.1.1 ho.1.2 (by simp)
      (fun σ1 σ2 s1 h1 hs1 g1 => ?_) h hs fun s' o => o.keep.gpr (by simp)) fun s' ⟨a, b⟩ => ⟨a, fun _ => b⟩
    rw [WP.block_append_iff]
    exact WP.mono (run_ok hR hc ho.2 h1 hs1) fun s2 ⟨hs2, c2, a2⟩ => WP.mono (zdec_ok s2 .rcx) fun s3 ⟨o, z⟩ =>
      ⟨⟨hs2.cnt (by simp) o, by rw [o.keep.gpr (by simp), a2, g1]⟩, by rw [o.val, c2], by rw [z, c2]⟩
  | .rax c, σ, σ', s, ho, h, hs => by
    obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.mp ho
    refine WP.mono (loop_ok (cnt := .rax) (n := 3) (G := fun _ => True) (by decide) (by decide) (by simp)
      (fun σ1 σ2 s1 h1 hs1 _ => ?_) h hs fun s' o => trivial) fun s' ⟨a, _⟩ => ⟨a, fun h => absurd h (by simp [P.noRax])⟩
    exact WP.seq (WP.mono (prog_ok o1 h1 hs1) fun s2 ⟨hs2, a2⟩ => WP.mono (zdec_ok s2 .rax) fun s3 ⟨o, z⟩ =>
      ⟨⟨hs2.cnt (by simp) o, trivial⟩, by rw [o.val, a2 o2], by rw [z, a2 o2]⟩)

end

/-! ## Values of the terms -/

theorem bv_add (x y : Word) : bv (x + y) = bv x + bv y := by
  apply BitVec.eq_of_toNat_eq; rw [bv_toNat, Fin.val_add, BitVec.toNat_add, bv_toNat, bv_toNat]

theorem bv_sub (x y : Word) : bv (x - y) = bv x - bv y := by
  apply BitVec.eq_of_toNat_eq; rw [bv_toNat, Fin.val_sub, BitVec.toNat_sub, bv_toNat, bv_toNat]

theorem zc_eq {k : Nat} (hk : k < 256) : zc k = (zetas k).val := by
  rw [zc, ifn (by omega_using [hk]), ifn (by omega_using [hk]), ← zetaNat_eq, zetaNat]

/-- The product of a coefficient by a zeta. -/
def sprod (y : Word) (z : Spec.MlDsa.Zq) : Word := ofBv (shoup (bv y) z.val)

theorem sprod_ok (y : Word) (z : Spec.MlDsa.Zq) : -8380417 ≤ 4 * sval (sprod y z) ∧ 4 * sval (sprod y z) < 5 * 8380417 ∧
    toZq (sval (sprod y z)) = z * residue y := by
  obtain ⟨m, h1, h2, h3⟩ := shoup_toInt (bv y) (show z.val < 8380417 from z.isLt)
  have e : sval (sprod y z) = (shoup (bv y) z.val).toInt := by rw [sval, sprod, bv_ofBv]
  refine ⟨by rw [e]; exact h2, by rw [e]; exact h3, ?_⟩
  rw [e, h1, residue, ← toZq_mul]
  apply Fin.ext
  exact congrArg Int.toNat (Int.add_mul_emod_self_left ..)

theorem bv_sprod {y : Word} {k : Nat} (hk : k < 256) : bv (sprod y (zetas k)) = shoup (bv y) (zc k) := by
  rw [sprod, bv_ofBv, zc_eq hk]

/-- The butterflies of the two transforms. -/
def opF (x y : Word) (z : Spec.MlDsa.Zq) : Word × Word := (x + sprod y z, x - sprod y z)
def opI (x y : Word) (z : Spec.MlDsa.Zq) : Word × Word := (x + y, sprod (y - x) z)

/-- A layer of `NTT`, and of `NTT⁻¹`, with these. -/
def layerF (F : Poly) (len : Nat) : Poly :=
  layF (fun f len k st t => blockN (bfly opF) f len (zetas k) st t) F len (fun c => 128 / len + c) (128 / len)
def layerI (F : Poly) (len : Nat) : Poly :=
  layF (fun f len k st t => blockN (bfly opI) f len (zetas k) st t) F len (fun c => 256 / len - 1 - c) (128 / len)

theorem len_ok {len : Nat} (hlen : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) : 0 < len ∧ 2 * len * (128 / len) = 256 ∧
    ∀ i < 256, (i % (2 * len) < len → i + len < 256) ∧ (¬ i % (2 * len) < len → len ≤ i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
  rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩
  all_goals intro i hi; omega_using [hi]

theorem layerI_get (F : Poly) {len : Nat} (hlen : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) {i : Nat} (hi : i < 256) :
    (layerI F len)[i]! = if i % (2 * len) < len then (opI F[i]! F[i + len]! (zetas (256 / len - 1 - i / (2 * len)))).1
      else (opI F[i - len]! F[i]! (zetas (256 / len - 1 - i / (2 * len)))).2 := by
  obtain ⟨h1, h2, -⟩ := len_ok hlen
  rw [layerI, Arith.Lazy.layF_get (block_ok opI) F h1 _ (by omega_using [h2]) hi, ifp (by omega_using [hi, h2])]

/-- `F`'s coefficients are in `(-b q/4, b q/4)`, and congruent to `f`'s. -/
def Rel4 (b : Nat) (F : Poly) (f : Spec.MlDsa.Poly) : Prop :=
  ∀ i < 256, (-(b * 8380417 : Int) < 4 * sval F[i]! ∧ 4 * sval F[i]! < b * 8380417) ∧ residue F[i]! = f[i]!

theorem len_mem {st : Nat} (h : st < 8) : 128 >>> st ∈ [1, 2, 4, 8, 16, 32, 64, 128] ∧ 2 ^ st ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by
  revert st; decide

theorem pair_iff {len i j : Nat} : pair len i j = true ↔ j = i + len ∧ i % (2 * len) < len ∧ j < 256 := by
  simp only [pair, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc]

/-! ## `NTT` -/

/-- `F` after `st` layers. -/
def fl (F : Poly) : Nat → Poly
  | 0 => F
  | st + 1 => layerF (fl F st) (128 >>> st)

def fwdE (F : Poly) : Ev
  | .v st i => bv (fl F st)[i]!
  | .p st j => shoup (bv (fl F st)[j]!) (zc (2 ^ st + j >>> (8 - st)))
  | .o i => bv (fl F 8)[i]!
  | .c x => BitVec.ofNat 32 x.val
  | .junk => 0

theorem fwdE_next (F : Poly) (st i : Nat) : fwdE F (next st i) = fwdE F (.v (st + 1) i) := by
  rw [next, Bool.cond_eq_ite]
  split
  · rename_i h; cases Nat.eq_of_beq_eq_true h; rfl
  · rfl

theorem layerF_get (F : Poly) {len : Nat} (hlen : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) {i : Nat} (hi : i < 256) :
    (layerF F len)[i]! = if i % (2 * len) < len then (opF F[i]! F[i + len]! (zetas (128 / len + i / (2 * len)))).1
      else (opF F[i - len]! F[i]! (zetas (128 / len + i / (2 * len)))).2 := by
  obtain ⟨h1, h2, -⟩ := len_ok hlen
  rw [layerF, Arith.Lazy.layF_get (block_ok opF) F h1 _ (by omega_using [h2]) hi, ifp (by omega_using [hi, h2])]

theorem layerF_rel {b : Nat} (hb : b ≤ 1000) {F : Poly} {f : Spec.MlDsa.Poly} (hF : Rel4 b F f)
    {len : Nat} (hlen : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) : Rel4 (b + 5) (layerF F len) (Proof.MlDsa.Arith.nttLayer f len) := by
  have hl := len_ok hlen
  intro i hi
  rw [layerF_get F hlen hi, nttLayer_eq, Arith.layF_get nttBlk_ok f hl.1 _ (by omega_using [hl.2.1]) hi,
    ifp (show i < 2 * len * (128 / len) by omega_using [hi, hl.2.1])]
  split
  · rename_i h
    obtain ⟨⟨a1, a2⟩, a3⟩ := hF i hi
    obtain ⟨-, r2⟩ := hF (i + len) ((hl.2.2 i hi).1 h)
    obtain ⟨t1, t2, t3⟩ := sprod_ok F[i + len]! (zetas (128 / len + i / (2 * len)))
    have e := sval_add (x := F[i]!) (y := sprod F[i + len]! (zetas (128 / len + i / (2 * len)))) (by omega_using [hb, a1, t1]) (by omega_using [hb, a2, t2])
    simp only [opF]
    refine ⟨⟨by rw [e]; omega_using [a1, t1], by rw [e]; omega_using [a2, t2]⟩, ?_⟩
    rw [residue, e, toZq_add, t3, ← a3, ← r2]; rfl
  · rename_i h
    have hj := (hl.2.2 i hi).2 h
    obtain ⟨⟨a1, a2⟩, a3⟩ := hF (i - len) (by omega_using [hi])
    obtain ⟨-, r2⟩ := hF i hi
    obtain ⟨t1, t2, t3⟩ := sprod_ok F[i]! (zetas (128 / len + i / (2 * len)))
    have e := sval_sub (x := F[i - len]!) (y := sprod F[i]! (zetas (128 / len + i / (2 * len)))) (by omega_using [hb, a1, t2]) (by omega_using [hb, a2, t1])
    simp only [opF]
    refine ⟨⟨by rw [e]; omega_using [a1, t2], by rw [e]; omega_using [a2, t1]⟩, ?_⟩
    rw [residue, e, toZq_sub, t3, ← a3, ← r2]; rfl

theorem fwd_k {st : Nat} (h : st < 8) : 128 / (128 >>> st) = 2 ^ st ∧ 2 * (128 >>> st) = 2 ^ (8 - st) ∧ 0 < 128 >>> st := by
  revert st; decide

theorem fwd_lt {st j : Nat} (h : st < 8) (hj : j < 256) : 2 ^ st + j >>> (8 - st) < 256 := by
  have h1 : 2 ^ st ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega_using [h] : st ≤ 7)
  have h2 : j >>> (8 - st) ≤ j / 2 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_left (c := 2) (Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega_using [h])) Nat.two_pos
  omega_using [h1, h2, hj]

theorem fwd_bf {F : Poly} {st i j : Nat} (h : pair (128 >>> st) i j = true) :
    fwdE F (.v (st + 1) i) = fwdE F (.v st i) + fwdE F (.p st j) ∧ fwdE F (.v (st + 1) j) = fwdE F (.v st i) - fwdE F (.p st j) := by
  obtain ⟨rfl, h1, h2⟩ := pair_iff.mp h
  have hst : st < 8 := by
    by_contra hc
    have : 128 >>> st = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega_using [hc] : 8 ≤ st)))
    omega_using [this, h1]
  obtain ⟨k1, k2, k3⟩ := fwd_k hst
  have hm : (i + 128 >>> st) / (2 * (128 >>> st)) = i / (2 * (128 >>> st)) ∧ (i + 128 >>> st) % (2 * (128 >>> st)) = i % (2 * (128 >>> st)) + 128 >>> st := by
    generalize 128 >>> st = l at h1 k3
    have e : i + l = i % (2 * l) + l + 2 * l * (i / (2 * l)) := by rw [Nat.add_right_comm, Nat.mod_add_div]
    have hlt : i % (2 * l) + l < 2 * l := by omega_using [h1]
    exact ⟨by conv => lhs; rw [e, Nat.add_mul_div_left _ _ (by omega_using [k3]), Nat.div_eq_of_lt hlt, Nat.zero_add],
      by conv => lhs; rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]⟩
  have hz : fwdE F (.p st (i + 128 >>> st)) = bv (sprod (fl F st)[i + 128 >>> st]! (zetas (128 / (128 >>> st) + i / (2 * (128 >>> st))))) := by
    have e : 2 ^ st + (i + 128 >>> st) >>> (8 - st) = 128 / (128 >>> st) + i / (2 * (128 >>> st)) := by
      rw [k1, Nat.shiftRight_eq_div_pow, ← k2, hm.1]
    rw [bv_sprod (by rw [← e]; exact fwd_lt hst h2), ← e]; rfl
  rw [hz]
  refine ⟨?_, ?_⟩
  · rw [← show bv (fl F st)[i]! = fwdE F (.v st i) from rfl, ← bv_add]
    change bv (layerF (fl F st) (128 >>> st))[i]! = _
    rw [layerF_get _ (len_mem hst).1 (by omega_using [h2]), ifp h1]; rfl
  · rw [← show bv (fl F st)[i]! = fwdE F (.v st i) from rfl, ← bv_sub]
    change bv (layerF (fl F st) (128 >>> st))[i + 128 >>> st]! = _
    rw [layerF_get _ (len_mem hst).1 h2, ifn (by rw [hm.2]; omega_using []), hm.1, Nat.add_sub_cancel]; rfl

theorem fwd_ok (F : Poly) : fwdR.Ok (fwdE F) where
  c _ := rfl
  add a b h := by
    simp only [fwdR] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rw [Bool.cond_eq_ite] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rename_i hc
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    cases Nat.eq_of_beq_eq_true h1
    rw [ifp hc]
    exact ⟨nofun, nofun, (fwdE_next F _ _).trans (fwd_bf h2).1⟩
  sub a b h := by
    simp only [fwdR] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rw [Bool.cond_eq_ite] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rename_i hc
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    cases Nat.eq_of_beq_eq_true h1
    rw [ifp hc]
    exact ⟨nofun, nofun, (fwdE_next F _ _).trans (fwd_bf h2).2⟩
  pr a k h := by
    simp only [fwdR] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rw [Bool.cond_eq_ite] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rename_i hc
    cases Nat.eq_of_beq_eq_true hc
    rw [ifp hc]
    exact ⟨nofun, rfl⟩
  cadd _ h := absurd rfl h

/-! ## `NTT⁻¹` -/

/-- `F` after `st` layers. -/
def il (F : Poly) : Nat → Poly
  | 0 => F
  | st + 1 => layerI (il F st) (2 ^ st)

/-- Coefficient `i` of the result, before `zcadd`. -/
def lastW (F : Poly) (i : Nat) : BitVec 32 :=
  if i < 128 then shoup (bv (il F 8)[i]!) (zc 257)
  else shoup (bv (il F 7)[i]! - bv (il F 7)[i - 2 ^ 7]!) (zc 256)

def invE (F : Poly) : Ev
  | .v st i => if st = 9 then lastW F i else bv (il F st)[i]!
  | .p st j => bv (il F st)[j]! - bv (il F st)[j - 2 ^ st]!
  | .o i => csubS (caddS (lastW F i))
  | .c x => BitVec.ofNat 32 x.val
  | .junk => 0

theorem pair_lt {st i j : Nat} (h : pair (2 ^ st) i j = true) : st < 8 := by
  obtain ⟨h1, -, h2⟩ := pair_iff.mp h
  by_contra hc
  have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega_using [hc] : 8 ≤ st)
  omega_using [h1, h2, this]

theorem inv_k {st : Nat} (h : st < 8) : 256 / 2 ^ st = 256 >>> st ∧ 0 < 2 ^ st := by revert st; decide

theorem layerI_rel {b : Nat} (hb1 : 1 ≤ b) (hb : b ≤ 128) {F : Poly} {f : Spec.MlDsa.Poly} (hF : Lazy.Rel b F f)
    {len : Nat} (hlen : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) : Lazy.Rel (2 * b) (layerI F len) (Proof.MlDsa.Arith.nttInvLayer f len) := by
  have hl := len_ok hlen
  intro i hi
  rw [layerI_get F hlen hi, X86_64.Arith.nttInvLayer_eq, Arith.layF_get nttInvBlk_ok f hl.1 _ (by omega_using [hl.2.1]) hi,
    ifp (show i < 2 * len * (128 / len) by omega_using [hi, hl.2.1])]
  split
  · rename_i h
    obtain ⟨⟨a1, a2⟩, a3⟩ := hF i hi
    obtain ⟨⟨b1, b2⟩, b3⟩ := hF (i + len) ((hl.2.2 i hi).1 h)
    have e := sval_add (x := F[i]!) (y := F[i + len]!) (by omega_using [hb, a1, b1]) (by omega_using [hb, a2, b2])
    simp only [opI]
    refine ⟨⟨by rw [e]; omega_using [a1, b1], by rw [e]; omega_using [a2, b2]⟩, ?_⟩
    rw [residue, e, toZq_add, ← a3, ← b3]; rfl
  · rename_i h
    obtain ⟨⟨a1, a2⟩, a3⟩ := hF (i - len) (by omega_using [hi])
    obtain ⟨⟨b1, b2⟩, b3⟩ := hF i hi
    have e := sval_sub (x := F[i]!) (y := F[i - len]!) (by omega_using [hb, a2, b1]) (by omega_using [hb, a1, b2])
    obtain ⟨t1, t2, t3⟩ := sprod_ok (F[i]! - F[i - len]!) (zetas (256 / len - 1 - i / (2 * len)))
    simp only [opI]
    refine ⟨⟨by omega_using [t1, hb1], by omega_using [t2, hb1]⟩, ?_⟩
    rw [residue, t3, residue, e, toZq_sub, ← a3, ← b3]; rfl

theorem inv_bf {F : Poly} {st i j : Nat} (h : pair (2 ^ st) i j = true) :
    bv (il F (st + 1))[i]! = bv (il F st)[i]! + bv (il F st)[j]! ∧
    bv (il F (st + 1))[j]! = shoup (bv (il F st)[j]! - bv (il F st)[i]!) (zc (256 >>> st - 1 - j >>> (st + 1))) := by
  have hst := pair_lt h
  obtain ⟨rfl, h1, h2⟩ := pair_iff.mp h
  obtain ⟨k1, k3⟩ := inv_k hst
  have hl := (len_mem hst).2
  have hm : (i + 2 ^ st) / (2 * 2 ^ st) = i / (2 * 2 ^ st) ∧ (i + 2 ^ st) % (2 * 2 ^ st) = i % (2 * 2 ^ st) + 2 ^ st := by
    generalize 2 ^ st = l at h1 k3
    have e : i + l = i % (2 * l) + l + 2 * l * (i / (2 * l)) := by rw [Nat.add_right_comm, Nat.mod_add_div]
    have hlt : i % (2 * l) + l < 2 * l := by omega_using [h1]
    exact ⟨by conv => lhs; rw [e, Nat.add_mul_div_left _ _ (by omega_using [k3]), Nat.div_eq_of_lt hlt, Nat.zero_add],
      by conv => lhs; rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]⟩
  refine ⟨?_, ?_⟩
  · rw [← bv_add, il, layerI_get _ hl (by omega_using [h2]), ifp h1]; rfl
  · have e : 256 >>> st - 1 - (i + 2 ^ st) >>> (st + 1) = 256 / 2 ^ st - 1 - (i + 2 ^ st) / (2 * 2 ^ st) := by
      rw [k1, Nat.shiftRight_eq_div_pow _ (st + 1), Nat.pow_succ']
    have hk : 256 >>> st - 1 - (i + 2 ^ st) >>> (st + 1) < 256 := by
      have : 256 >>> st ≤ 256 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..
      omega_using [this]
    rw [← bv_sub, ← bv_sprod hk, il, layerI_get _ hl h2, ifn (by rw [hm.2]; omega_using []), Nat.add_sub_cancel, e]; rfl

theorem invE_v {F : Poly} {st i : Nat} (h : st ≠ 9) : invE F (.v st i) = bv (il F st)[i]! := ifn h _ _
theorem invE_v9 {F : Poly} {i : Nat} : invE F (.v 9 i) = lastW F i := ifp rfl _ _
theorem invE_p {F : Poly} {st j : Nat} : invE F (.p st j) = bv (il F st)[j]! - bv (il F st)[j - 2 ^ st]! := rfl

theorem inv_ok (F : Poly) : invR.Ok (invE F) where
  c _ := rfl
  add a b h := by
    simp only [invR] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    simp only [Bool.cond_eq_ite] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rename_i st i st' j hc
    cases Nat.eq_of_beq_eq_true hc
    rw [ifp hc]
    split at h
    · rename_i hp
      have := pair_lt hp
      rw [ifp hp]
      refine ⟨nofun, nofun, ?_⟩
      rw [invE_v (by omega_using [this]), invE_v (by omega_using [this]), invE_v (by omega_using [this])]
      exact (inv_bf hp).1
    · split at h <;> [skip; exact absurd rfl h]
      rename_i hn hp
      have := pair_lt hp
      rw [ifn hn, ifp hp]
      refine ⟨nofun, nofun, ?_⟩
      rw [invE_v (by omega_using [this]), invE_v (by omega_using [this]), invE_v (by omega_using [this]), (inv_bf hp).1, BitVec.add_comm]
  sub a b h := by
    simp only [invR] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rw [Bool.cond_eq_ite] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    rename_i st j st' i hc
    obtain ⟨h1, hp⟩ := Bool.and_eq_true_iff.mp hc
    cases Nat.eq_of_beq_eq_true h1
    have := pair_lt hp
    rw [ifp hc]
    refine ⟨nofun, nofun, ?_⟩
    rw [invE_p, invE_v (by omega_using [this]), invE_v (by omega_using [this]), (pair_iff.mp hp).1, Nat.add_sub_cancel]
  pr a k h := by
    simp only [invR] at h ⊢
    split at h
    · rename_i st j
      simp only [Bool.cond_eq_ite] at h ⊢
      split at h
      · rename_i h7
        cases Nat.eq_of_beq_eq_true h7
        split at h <;> [skip; exact absurd rfl h]
        rename_i hc
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
        cases Nat.eq_of_beq_eq_true h1
        rw [ifp h7, ifp hc]
        refine ⟨nofun, ?_⟩
        have := Nat.le_of_ble_eq_true h2
        rw [invE_v9, invE_p, lastW, ifn (show ¬ j < 128 by omega_using [this])]
      · split at h <;> [skip; exact absurd rfl h]
        rename_i h7 hc
        obtain ⟨h1, hp⟩ := Bool.and_eq_true_iff.mp hc
        cases Nat.eq_of_beq_eq_true h1
        have h8 := pair_lt hp
        rw [ifn h7, ifp hc]
        refine ⟨nofun, ?_⟩
        rw [invE_v (by omega_using [h8]), invE_p]
        exact (inv_bf hp).2
    · rename_i st j
      rw [Bool.cond_eq_ite] at h ⊢
      split at h <;> [skip; exact absurd rfl h]
      rename_i hc
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hj⟩ := hc
      rw [ifp (by simpa using hj)]
      refine ⟨nofun, ?_⟩
      rw [invE_v9, invE_v (by decide), lastW, ifp hj]
    · exact absurd rfl h
  cadd a h := by
    simp only [invR] at h ⊢
    split at h <;> [skip; exact absurd rfl h]
    exact ⟨nofun, congrArg (fun x => csubS (caddS x)) invE_v9.symm⟩

/-! ## The functions -/

kernel_fn P.run fwdR, P.run invR

theorem fwd_run : outOk (fwd.run fwdR initH) = true := by lit_decide
theorem inv_run : outOk (inv.run invR initH) = true := by lit_decide

theorem fwd_fn : fwd.fnL (loads 16) = Avx512.nttFrom := by kernel_rfl
theorem inv_fn : inv.fnL ([zfirst] ++ loads 16) = Avx512.nttInv := by kernel_rfl

theorem isOut_get : ∀ {n i : Nat} {a : Y}, isOut n i a = true → ∀ e < n, a.get e = .o (i + e)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, .o j :: l, h, e, he => by
    simp only [isOut, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases e with
    | zero => rfl
    | succ e => exact (isOut_get h e (Nat.lt_of_succ_lt_succ he)).trans (by rw [Nat.add_assoc, Nat.add_comm 1])

theorem fin_ok {Q R : State → Prop} (h : ∀ s, Q s → WP isa (.block yepi) s R) :
    ∀ {c : P} {s : State}, WP isa c.code s Q → WP isa c.fin s R
  | .blk _, _, hc | .rcx _ _, _, hc | .rax _, _, hc => WP.seq (WP.mono hc h)
  | .seq _ _, _, hc => WP.seq (WP.mono (WP.seq_iff.mp hc) fun _ hd => fin_ok h hd)

theorem coeffs_get {j e : Nat} (hj : j < 16) (he : e < 16) : Y.get (coeffs.getD j []) e = .v 0 (16 * j + e) := by
  simp [coeffs, Y.get, hj, he]

theorem none_get {j e : Nat} : Y.get ((List.replicate 16 ([] : Y)).getD j []) e = .junk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The prologue, from `s`, whose registers and memory hold `hr` and `m`. -/
theorem pro_ok {R : Rules} {ev : Ev} (hR : R.Ok ev) {s : State} {p : Addr} {hr m : List Y} (hdi : s.gpr .rdi = p) (hw : pR p ∈ s.wr)
    (lr : hr.length = 16) (lm : m.length = 16) (hH : ∀ r, ∀ e < 16, Hd ev (Y.get (hr.getD (xh r) []) e) (s.vzdword (.hi r) e))
    (hF : ∀ j < 16, ∀ e < 16, Hd ev (Y.get (m.getD j []) e) (coeffAt s.mem p (16 * j + e))) :
    WP isa (.block zpro) s fun s' => Ctx p s' ∧ Rel ev p s' (start hr m) s' ∧ s'.mem = s.mem := by
  refine WP.block_cons_iff.mpr ⟨s.setReg .r9 (s.syms zTbl), by simp only [exec], ?_⟩
  have h9 : (s.setReg .r9 (s.syms zTbl)).gpr .r9 = (s.setReg .r9 (s.syms zTbl)).syms zTbl := by rw [RegUpd.gpr_setReg, ifp rfl]; rfl
  have k1 : Keep [.r9] s (s.setReg .r9 (s.syms zTbl)) :=
    ⟨fun r hr => by simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl⟩
  have m1 : (s.setReg .r9 (s.syms zTbl)).mem = s.mem := rfl
  have v1 : HKeep s (s.setReg .r9 (s.syms zTbl)) := ⟨rfl, rfl⟩
  generalize s.setReg .r9 (s.syms zTbl) = s1 at h9 k1 m1 v1 ⊢
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow .xmm15 0] : List Instr)) (l₂ := ([zrow .xmm9 1, zfirst] : List Instr))).mpr ?_
  refine WP.mono (ztbl_ok (k := 0) (by decide) h9 (Offset.add_sub_cancel_left _ _)) fun s2 u2 => ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow .xmm9 1] : List Instr)) (l₂ := ([zfirst] : List Instr))).mpr ?_
  refine WP.mono (ztbl_ok (k := 1) (by decide) (by rw [u2.gpr, u2.syms]; exact h9) (Offset.add_sub_cancel_left _ _)) fun s3 u3 => ?_
  refine WP.mono (zfirst_ok s3) fun s4 o4 => ?_
  have g3 : ∀ r, r ≠ .r9 → s3.gpr r = s.gpr r := fun r hr => by rw [u3.gpr, u2.gpr, k1.gpr (by simpa using hr)]
  have hm : s4.mem = s.mem := by rw [o4.mem, u3.mem, u2.mem, m1]
  refine ⟨⟨by rw [o4.keep.gpr (by decide), g3 _ (by decide), hdi],
    by rw [o4.keep.gpr (by decide), u3.gpr, u2.gpr, o4.syms, u3.syms, u2.syms, h9],
    by rw [o4.keep.2.2, u3.wr, u2.wr, k1.2.2]; exact hw⟩, ?_, hm⟩
  refine ⟨fun r e he => ?_, fun r e he => ?_, fun j hj e he => ?_, fun e he => ?_, rfl, lr, lm, ?_, fun h => absurd h (Nat.lt_irrefl 33554432), Keep.refl _ _, rfl, Frame.refl _ _⟩
  · rw [o4.zd]
    by_cases hr' : r = .xmm9
    · subst hr'; rw [u3.val e he]; exact row_get hR.c _ _
    · rw [show Y.get (St.reg (start hr m) r) e = .junk by cases r <;> first | exact absurd rfl hr' | rfl]; exact Hd.junk
  · rw [HKeep.vzdword o4.hi, HKeep.vzdword u3.hi, HKeep.vzdword u2.hi, HKeep.vzdword v1]; exact hH r e he
  · rw [hm]; exact hF j hj e he
  · rw [o4.zd, u3.other _ (by decide) e he, u2.val e he]
    revert e; decide
  · rw [o4.val, g3 _ (by decide), hdi, start, coeffAddr, Nat.mul_zero, Nat.mul_zero, BitVec.add_zero]

/-- A transform's code, on the coefficients `ev (.v 0 i)`, from registers and memory that hold `hr` and `m` after the loads `ls`. -/
theorem body_ok {R : Rules} {ev : Ev} (hR : R.Ok ev) {ls : List Instr} {l : List M} {d : P} {hr' m : List Y} (ho : (P.seq (.blk l) d).ok = true)
    (hr : outOk ((P.seq (.blk l) d).run R (start hr' m)) = true) {p : Addr} {s : State} (lr : hr'.length = 16) (lm : m.length = 16)
    (hl : WP isa (.block ls) s fun s1 => (s1.gpr .rdi = p ∧ pR p ∈ s1.wr ∧ s1.mem = s.mem) ∧
      (∀ r, ∀ e < 16, Hd ev (Y.get (hr'.getD (xh r) []) e) (s1.vzdword (.hi r) e)) ∧
      ∀ j < 16, ∀ e < 16, Hd ev (Y.get (m.getD j []) e) (coeffAt s1.mem p (16 * j + e))) :
    WP isa ((P.seq (.blk l) d).fnL ls) s fun s' => (∀ i < 256, coeffAt s'.mem p i = ev (.o i)) ∧ Frame [pR p] s.mem s'.mem := by
  obtain ⟨σ, hσ, hr⟩ : ∃ σ, (P.seq (.blk l) d).run R (start hr' m) = some σ ∧ outOk (some σ) = true := by
    cases h : (P.seq (.blk l) d).run R (start hr' m) with
    | none => rw [h] at hr; exact absurd hr (by decide)
    | some σ => exact ⟨σ, rfl, by rw [← h]; exact hr⟩
  refine WP.seq (WP.block_append_iff.mpr (WP.block_append_iff.mpr (WP.mono hl fun s0 ⟨⟨hdi, hw, m0⟩, hH, hF⟩ =>
    WP.mono (pro_ok hR hdi hw lr lm hH hF) fun s1 ⟨hc, h1, m1⟩ => ?_)))
  refine WP.mono (WP.seq_iff.mp (prog_ok hR hc ho hσ h1)) fun s2 h2 => fin_ok (fun s3 ⟨h3, _⟩ => ?_) h2
  refine WP.mono (Q := fun (u' : State) => u'.mem = s3.mem) (by simp only [yepi]; vrund; rfl) fun u' hm => ?_
  rw [hm]
  refine ⟨fun i hi => ?_, by rw [← m0, ← m1]; exact h3.frame⟩
  have h := isOut_get (List.all_eq_true.mp hr (i / 16) (by rw [List.mem_range]; omega_using [hi])) (i % 16) (by omega_using [])
  have h' := h3.mem (i / 16) (by omega_using [hi]) (i % 16) (by omega_using []) (by rw [h]; simp)
  rw [h, Nat.div_add_mod] at h'
  exact h'

/-- The first `n` loads, of the polynomial at `q`. -/
theorem loadsN_ok {q : Addr} {s : State} (hq : s.gpr .rdx = q) (hr : pR q ∈ s.rd ++ s.wr) : ∀ n ≤ 16,
    WP isa (.block (loads n)) s fun s1 => (s1.gpr = s.gpr ∧ s1.mem = s.mem ∧ s1.rd = s.rd ∧ s1.wr = s.wr) ∧
      ∀ r, xh r < n → ∀ e < 16, s1.vzdword (.hi r) e = coeffAt s.mem q (16 * xh r + e)
  | 0, _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [loads, List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (loadsN_ok hq hr n (Nat.le_of_succ_le hn)) fun s1 ⟨⟨g1, m1, r1, w1⟩, h1⟩ => ?_
    refine WP.mono (zhload_ok (p := q) (j := n) hn (by
      rw [ea_atD, g1, hq, coeffAddr, ← Nat.mul_assoc]) (by rw [r1, w1]; exact hr)) fun s2 u => ?_
    refine ⟨⟨u.gpr.trans g1, u.mem.trans m1, u.rd.trans r1, u.wr.trans w1⟩, fun r hx e he => ?_⟩
    have hz : xh (zh n) = n := by
      have : ∀ n < 16, xh (zh n) = n := by decide
      exact this n hn
    by_cases h : r = zh n
    · subst h; rw [u.val e he, m1, hz]
    · rw [u.other r h e he]
      exact h1 r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) fun h' => h (xh_inj.mp (h'.trans hz.symm))) e he

/-- The loads. -/
theorem loads_ok {ev : Ev} {p q : Addr} {s : State} (hdi : s.gpr .rdi = p) (hw : pR p ∈ s.wr) (hq : s.gpr .rdx = q) (hr : pR q ∈ s.rd ++ s.wr)
    (hF : ∀ i < 256, coeffAt s.mem q i = ev (.v 0 i)) :
    WP isa (.block (loads 16)) s fun s1 => (s1.gpr .rdi = p ∧ pR p ∈ s1.wr ∧ s1.mem = s.mem) ∧
      (∀ r, ∀ e < 16, Hd ev (Y.get (coeffs.getD (xh r) []) e) (s1.vzdword (.hi r) e)) ∧
      ∀ j < 16, ∀ e < 16, Hd ev (Y.get ((List.replicate 16 []).getD j []) e) (coeffAt s1.mem p (16 * j + e)) :=
  WP.mono (loadsN_ok hq hr 16 (Nat.le_refl _)) fun s1 ⟨⟨g, m, _, w⟩, h⟩ =>
    ⟨⟨by rw [g]; exact hdi, by rw [w]; exact hw, m⟩,
      fun r e he => by
        rw [coeffs_get (xh_lt r) he, h r (xh_lt r) e he]
        exact fun _ => hF _ (by have := xh_lt r; omega_using [this, he]),
      fun j _ e _ => by rw [none_get]; exact Hd.junk⟩

/-- The loads of a polynomial in place. -/
theorem loadsDi_ok {ev : Ev} {p : Addr} {s : State} (hdi : s.gpr .rdi = p) (hw : pR p ∈ s.wr)
    (hF : ∀ i < 256, coeffAt s.mem p i = ev (.v 0 i)) :
    WP isa (.block ([zfirst] ++ loads 16)) s fun s1 => (s1.gpr .rdi = p ∧ pR p ∈ s1.wr ∧ s1.mem = s.mem) ∧
      (∀ r, ∀ e < 16, Hd ev (Y.get (coeffs.getD (xh r) []) e) (s1.vzdword (.hi r) e)) ∧
      ∀ j < 16, ∀ e < 16, Hd ev (Y.get ((List.replicate 16 []).getD j []) e) (coeffAt s1.mem p (16 * j + e)) := by
  rw [WP.block_append_iff]
  refine WP.mono (zfirst_ok s) fun s1 o => ?_
  have hm : s1.mem = s.mem := o.mem
  refine WP.mono (loads_ok (p := p) (q := p) (by rw [o.keep.gpr (by decide), hdi]) (by rw [o.keep.2.2]; exact hw)
    (by rw [o.val, hdi]) (List.mem_append_right _ (by rw [o.keep.2.2]; exact hw)) (by rw [hm]; exact hF))
    fun s2 ⟨⟨a, b, c⟩, d, e⟩ => ⟨⟨a, b, c.trans hm⟩, d, e⟩

theorem fl_rel {F : Poly} {f : Spec.MlDsa.Poly} (h : Lazy.Rel 1 F f) : Rel4 44 (fl F 8) (Spec.MlDsa.ntt f) := by
  have h0 : Rel4 4 F f := fun i hi => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
    exact ⟨⟨by omega_using [h1], by omega_using [h2]⟩, h3⟩
  have h1 := layerF_rel (by decide) h0 (by decide : 128 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h2 := layerF_rel (by decide) h1 (by decide : 64 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h3 := layerF_rel (by decide) h2 (by decide : 32 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h4 := layerF_rel (by decide) h3 (by decide : 16 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h5 := layerF_rel (by decide) h4 (by decide : 8 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h6 := layerF_rel (by decide) h5 (by decide : 4 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h7 := layerF_rel (by decide) h6 (by decide : 2 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h8 := layerF_rel (by decide) h7 (by decide : 1 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  simpa only [ntt_eq_layers, nttLens, List.foldl_cons, List.foldl_nil, fl, Nat.reduceShiftRight, Nat.reduceAdd] using h8

theorem fl_rel11 {F : Poly} {f : Spec.MlDsa.Poly} (h : Lazy.Rel 1 F f) : Lazy.Rel 11 (fl F 8) (Spec.MlDsa.ntt f) := fun i hi => by
  obtain ⟨⟨h1, h2⟩, h3⟩ := fl_rel h i hi
  exact ⟨⟨by omega_using [h1], by omega_using [h2]⟩, h3⟩

theorem il_rel {F : Poly} {f : Spec.MlDsa.Poly} (h : Lazy.Rel 1 F f) : Lazy.Rel 256 (il F 8) (nttInvLens.foldl Proof.MlDsa.Arith.nttInvLayer f) := by
  have h1 := layerI_rel (by decide) (by decide) h (by decide : 1 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h2 := layerI_rel (by decide) (by decide) h1 (by decide : 2 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h3 := layerI_rel (by decide) (by decide) h2 (by decide : 4 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h4 := layerI_rel (by decide) (by decide) h3 (by decide : 8 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h5 := layerI_rel (by decide) (by decide) h4 (by decide : 16 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h6 := layerI_rel (by decide) (by decide) h5 (by decide : 32 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h7 := layerI_rel (by decide) (by decide) h6 (by decide : 64 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  have h8 := layerI_rel (by decide) (by decide) h7 (by decide : 128 ∈ [1, 2, 4, 8, 16, 32, 64, 128])
  simpa only [nttInvLens, List.foldl_cons, List.foldl_nil, il, Nat.reducePow, Nat.reduceMul] using h8

theorem zc_257 : zc 257 = (16382 : Spec.MlDsa.Zq).val := by decide
theorem zc_256 : zc 256 = (zetas 1 * 16382).val := by decide +kernel

/-- `zcadd` reduces a product. -/
theorem csubS_caddS {y : Word} (h1 : -8380417 ≤ 4 * sval y) (h2 : 4 * sval y < 5 * 8380417) :
    (csubS (caddS (bv y))).toNat = (residue y).val := by
  have hs : (bv y + 8380417#32).toNat = (y.val + 8380417) % 4294967296 := by rw [BitVec.toNat_add, bv_toNat, BitVec.toNat_ofNat]
  have e := sval_eq y
  have hl := y.isLt
  have hc : ((caddS (bv y)).toNat : Int) = if 0 ≤ sval y then sval y else sval y + 8380417 := by
    unfold caddS
    split <;> rename_i hc <;> rw [BitVec.ult, decide_eq_true_eq, hs, bv_toNat] at hc <;> split <;> [rw [bv_toNat]; rw [bv_toNat]; rw [hs]; rw [hs]] <;> omega
  rw [residue_val, csubS_toNat (by split at hc <;> omega)]
  split at hc <;> omega

/-- The scale of `NTT⁻¹` for sums of products by `2⁻³²`. -/
theorem inv_eq (f : Spec.MlDsa.Poly) : Proof.MlDsa.montgomeryNttInv f =
    (nttInvLens.foldl Proof.MlDsa.Arith.nttInvLayer f).map (· * 16382) := by
  rw [Proof.MlDsa.montgomeryNttInv, nttInv_eq_layers, Vector.map_map]
  apply congrArg (fun g : Spec.MlDsa.Zq → Spec.MlDsa.Zq => (nttInvLens.foldl Proof.MlDsa.Arith.nttInvLayer f).map g)
  funext x
  change (x * 8347681) * Proof.MlDsa.montgomeryR = x * 16382
  rw [Fin.mul_assoc]
  obtain hc : (8347681 : Spec.MlDsa.Zq) * Proof.MlDsa.montgomeryR = 16382 := by decide +kernel
  rw [hc]

/-- `NTT⁻¹` on coefficients `F` leaves the residues of `16382` times the eight layers' output. -/
theorem lastW_ok {F : Poly} {f : Spec.MlDsa.Poly} (h : Lazy.Rel 1 F f) {i : Nat} (hi : i < 256) :
    (csubS (caddS (lastW F i))).toNat = (Proof.MlDsa.montgomeryNttInv f)[i]!.val := by
  have h8 : residue (il F 8)[i]! * 16382 = (Proof.MlDsa.montgomeryNttInv f)[i]! := by
    rw [inv_eq, getElem!_pos (Vector.map _ _) i hi, Vector.getElem_map, ← getElem!_pos (List.foldl _ _ _) i hi, ← (il_rel h i hi).2]
  obtain ⟨y, z, hy, hz⟩ : ∃ y z, lastW F i = bv (sprod y z) ∧ z * residue y = residue (il F 8)[i]! * 16382 := by
    rw [lastW]
    by_cases h1 : i < 128
    · exact ⟨(il F 8)[i]!, 16382, by rw [ifp h1, sprod, bv_ofBv, zc_257], Fin.mul_comm ..⟩
    · refine ⟨(il F 7)[i]! - (il F 7)[i - 2 ^ 7]!, zetas 1 * 16382, by rw [ifn h1, ← bv_sub, sprod, bv_ofBv, zc_256], ?_⟩
      have e : il F 8 = layerI (il F 7) (2 ^ 7) := rfl
      rw [e, layerI_get _ (by decide) hi, ifn (by omega_using [hi, h1]), opI, show 256 / 2 ^ 7 - 1 - i / (2 * 2 ^ 7) = 1 by omega_using [hi]]
      rw [residue, residue, (sprod_ok _ _).2.2, Fin.mul_assoc, Fin.mul_assoc, Fin.mul_comm 16382]; rfl
  obtain ⟨b1, b2, b3⟩ := sprod_ok y z
  rw [hy, csubS_caddS b1 b2, ← h8, ← hz, ← b3]; rfl

/-- A transform, from `body_ok`'s for it. -/
theorem correct_of {F G : Form} {t : Spec.MlDsa.Poly → Spec.MlDsa.Poly} {c : Prog isa} (s : State) (hs : (transK F G t).pre s)
    (hctl : ctlOk c = true) (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r9, .r11]) c = true)
    (h : ∀ (p : Addr) (s : State), s.gpr .rdi = p → pR p ∈ s.wr → F.Ok s.mem p →
      WP isa c s fun s' => G.Is s'.mem p (t (F.val s.mem p)) ∧ Frame [pR p] s.mem s'.mem) :
    ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧ (transK F G t).post s s' := by
  obtain hwf : pR (s.gpr .rdi) ∈ s.wr := by rw [hs.2.1]; simp
  have hd : (pR (s.gpr .rdi)).Disjoint (pR (s.gpr .rsi)) := hs.2.2.1
  refine ymx_correct s hs hctl hk fun s1 k1 f1 => ?_
  obtain hF1 : F.Is s1.mem (s.gpr .rdi) (F.val s.mem (s.gpr .rdi)) :=
    Form.Is.frame f1 (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.sub_right (mx_sub' _))
      ⟨hs.2.2.2.2.2, rfl⟩
  refine WP.mono (h _ s1 (k1.gpr (by decide)) (by rw [k1.2.2]; exact hwf) hF1.1) fun s' ⟨hP, hf⟩ => ⟨by rw [← hF1.2]; exact hP, ?_⟩
  refine (frame_fs f1 ?_).trans (frame_fs hf ?_) <;>
    intro r hr <;> simp only [List.mem_singleton] at hr <;> subst hr
  exacts [.inr (mx_sub' _), .inl fun _ h => h]

/-- The scaled `NTT⁻¹` of a sum of products. -/
abbrev invK : Contract isa := transK (sum true) .canonical (inverse true)

/-- `NTT` of the polynomial at `rdx`, which may be the one it writes. -/
theorem from_correct (s : State) (hs : (fromW .canonical (hat true) Spec.MlDsa.ntt).pre s) :
    ∃ t s', Exec isa Avx512.nttFrom s t s' ∧ abiPreserved s s' ∧ (fromW .canonical (hat true) Spec.MlDsa.ntt).post s s' := by
  obtain ⟨hw, hr, hd, hF⟩ := hs
  have hW : WP isa Avx512.nttFrom s fun s' => (hat true).Is s'.mem (s.gpr .rdi) (Spec.MlDsa.ntt (Form.canonical.val s.mem (s.gpr .rdx))) ∧
      Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    rw [← fwd_fn]
    refine WP.mono (body_ok (fwd_ok (raw s.mem (s.gpr .rdx))) (by decide +kernel) fwd_run rfl rfl (loads_ok rfl hw rfl hr fun i hi => raw_bv _ _ hi))
      fun s' ⟨h, hf⟩ => ⟨signed_of_rel (b := 11) (fl_rel11 (raw_canonical hF)) h, hf⟩
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r9, .r11] hW (writesOnly_of (by decide +kernel))
  exact ⟨tr, s', he, abiPreserved_of_ctl (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simpa using hd)), hP⟩

theorem ntt_correct (s : State) (hs : (transK8 .canonical (hat true) Spec.MlDsa.ntt).pre s) :
    ∃ t s', Exec isa Avx512.ntt s t s' ∧ abiPreserved s s' ∧ (transK8 .canonical (hat true) Spec.MlDsa.ntt).post s s' :=
  inPlace_correct from_correct (by lit_decide) (by lit_decide) (by decide +kernel) (by decide +kernel) s hs

theorem inv_correct (s : State) (hs : invK.pre s) :
    ∃ t s', Exec isa Avx512.nttInv s t s' ∧ abiPreserved s s' ∧ invK.post s s' :=
  correct_of s hs (by decide +kernel) (by decide +kernel) fun p s hdi hw hF => by
    rw [← inv_fn]
    refine WP.mono (body_ok (inv_ok (raw s.mem p)) (by decide +kernel) inv_run rfl rfl (loadsDi_ok hdi hw fun i hi => raw_bv _ _ hi))
      fun s' ⟨h, hf⟩ => ⟨VG.Proof.MlDsa.Arith.polyIs_of_toNat fun i hi => ?_, hf⟩
    rw [h i hi, invE, lastW_ok (raw_signed (b := 1) hF) hi]; rfl

theorem ntt_ct : ConstantTime isa (transK8 .canonical (hat true) Spec.MlDsa.ntt).pre (transK8 .canonical (hat true) Spec.MlDsa.ntt).pub Avx512.ntt :=
  VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]) trans8_agree (by taint_decide)

theorem from_ct : ConstantTime isa (fromK .canonical (hat true) Spec.MlDsa.ntt).pre (fromK .canonical (hat true) Spec.MlDsa.ntt).pub Avx512.nttFrom :=
  VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) from_agree (by taint_decide)

theorem inv_ct : ConstantTime isa invK.pre invK.pub Avx512.nttInv :=
  VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]) trans_agree (by taint_decide)

theorem ntt_verified : Verified X86_64.target Avx512.ntt (Representation.nttContract true X86_64.abi 8) :=
  Verified.of_correct ntt_correct ntt_ct ntt8_implies

theorem from_verified : Verified X86_64.target Avx512.nttFrom (Representation.nttFromContract true X86_64.abi 8) :=
  Verified.of_correct (k := fromK .canonical (hat true) Spec.MlDsa.ntt) (fun s hs => from_correct s (fromW_of hs)) from_ct from_implies

theorem inv_verified : Verified X86_64.target Avx512.nttInv (Representation.inverseContract true X86_64.abi) :=
  Verified.of_correct inv_correct inv_ct (by
    mldsa_implies [Representation.inverseContract, transformContract, Proof.MlDsa.inPlaceSig, invK, transK,
      X86_64.abi, X86_64.argRegs] [inPlaceSat] using inPlaceSat)

end VG.Proof.MlDsa.X86_64.Arith.Avx512

/-!
## A row's sum of products, sixteen coefficients at a time

Each 128-bit lane of the registers holds what a register of the SSE2 code does
(`zlanes`), so `dot_laneS` gives the doublewords of each of the four lanes, as
in the AVX2 code (`YDot`).
-/

namespace VG.Proof.MlDsa.X86_64.Arith.ZDot

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep XOnly GOnly WP.keep gprPreserved_of ifp ifn add_ofNat_zero
  wp_countdown)
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop)
open VG.Spec.MlDsa (q n)
open VG.Proof.MlDsa (coeffAt polyAt PolyIs)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (coeffAt_write512 pR_contains64)

/-- Only the vector registers `rs` changed, in any lane. -/
structure ZOnly (rs : List XReg) (s s' : State) : Prop extends VKeep s s' where
  lane : ∀ r ∉ rs, ∀ l < 4, s'.zlane r l = s.zlane r l

theorem ZOnly.trans {rs rs' : List XReg} {s₁ s₂ s₃ : State} (h₁ : ZOnly rs s₁ s₂) (h₂ : ZOnly rs' s₂ s₃) :
    ZOnly (rs ++ rs') s₁ s₃ :=
  { toVKeep := h₁.toVKeep.trans h₂.toVKeep
    lane := fun r hr l hl => by
      rw [List.mem_append, not_or] at hr
      rw [h₂.lane r hr.2 l hl, h₁.lane r hr.1 l hl] }

theorem ZOnly.mono {rs rs' : List XReg} {s s' : State} (h : ZOnly rs s s') (hs : ∀ r ∈ rs, r ∈ rs') :
    ZOnly rs' s s' := { toVKeep := h.toVKeep, lane := fun r hr => h.lane r fun h' => hr (hs r h') }

theorem ZOnly.refl (rs : List XReg) (s : State) : ZOnly rs s s :=
  { toVKeep := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lane := fun _ _ _ _ => rfl }

/-- A block of AVX-512 code that does to each lane what an SSE2 block does. -/
theorem zlanes {vs ss : List Instr} (h : zlaneSseBlock vs = some ss) {rs : List XReg} {s : State}
    {P : Nat → State → Prop} (hq : ∀ l < 4, WP isa (.block ss) (s.zproj l) fun t => P l t ∧ XOnly rs (s.zproj l) t) :
    WP isa (.block vs) s fun s' => (∀ l < 4, P l (s'.zproj l)) ∧ ZOnly rs s s' :=
  WP.mono (WP.zlanes h hq) fun _ ⟨k, q⟩ =>
    ⟨fun l hl => (q l hl).1, { toVKeep := k, lane := fun r hr l hl => (q l hl).2.xmm r hr }⟩

theorem setZ_ok (s : State) (d : XReg) (f : Nat → BitVec 128) :
    (∀ l < 4, (s.setZ d (f 0) (f 1) (f 2) (f 3)).zlane d l = f l) ∧ ZOnly [d] s (s.setZ d (f 0) (f 1) (f 2) (f 3)) :=
  ⟨fun l hl => by rw [State.zlane_setZ _ _ _ _ _ _ _ hl, ifp rfl, pick4_lanes f hl],
    { toVKeep := VKeep.setZ .., lane := fun r hr l hl => by
        rw [State.zlane_setZ _ _ _ _ _ _ _ hl, ifn (by simpa using hr)] }⟩

theorem lane_readW512 (m : VG.Mem) (a : Addr) {l : Nat} (hl : l < 4) :
    (m.readW a 512).extractLsb' (128 * l) 128 = m.readW (a + BitVec.ofNat 64 (16 * l)) 128 := by
  rw [show 128 * l = 8 * (16 * l) by omega_using []]
  exact readW_extract m a (k := 16 * l) (n := 16) (by omega_using [hl])

/-- The loads of a product, whose operands' lane `l` is in `A l` and `B l`. -/
theorem loads_ok {s : State} {j : Nat} {A B : Nat → BitVec 128}
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 64)
    (hr' : InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 64)
    (hA : ∀ l < 4, s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (16 * l)) 128 = A l)
    (hB : ∀ l < 4, s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (16 * l)) 128 = B l) :
    WP isa (.block (Avx512.dotLoads j)) s fun s' =>
      (∀ l < 4, s'.zlane .xmm0 l = A l ∧ s'.zlane .xmm1 l = B l ∧ s'.zlane .xmm2 l = shufDwords (A l) 0xF5 ∧
        s'.zlane .xmm3 l = shufDwords (B l) 0xF5) ∧ ZOnly [.xmm0, .xmm1, .xmm2, .xmm3] s s' := by
  obtain ld : ∀ {t : State} {d : XReg} {r : Reg} {is : List Instr} {Q : State → Prop}, t.mem = s.mem → t.gpr = s.gpr →
      t.rd = s.rd → t.wr = s.wr → InRegions (s.rd ++ s.wr) (s.gpr r + BitVec.ofNat 64 (1024 * j)) 64 →
      (∀ t', (∀ l < 4, t'.zlane d l = s.mem.readW (s.gpr r + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (16 * l)) 128) ∧
        ZOnly [d] t t' → WP isa (.block is) t' Q) → WP isa (.block (.vmovdqu32Load d (at_ r (1024 * j)) :: is)) t Q := by
    intro t d r is Q hm hg h1 h2 hin k
    refine WP.block_cons_iff.mpr ⟨_, by
      simp only [exec, State.load512, ea_atD, hm, hg, h1, h2, hin, ite_true, Option.map_some]; rfl, k _ ?_⟩
    obtain ⟨a, b⟩ := setZ_ok t d fun l => (s.mem.readW (s.gpr r + BitVec.ofNat 64 (1024 * j)) 512).extractLsb' (128 * l) 128
    exact ⟨fun l hl => by rw [a l hl, lane_readW512 _ _ hl], b⟩
  obtain sh : ∀ {t : State} {d : XReg} {r : Reg} {is : List Instr} {Q : State → Prop}, t.mem = s.mem → t.gpr = s.gpr →
      t.rd = s.rd → t.wr = s.wr → InRegions (s.rd ++ s.wr) (s.gpr r + BitVec.ofNat 64 (1024 * j)) 64 →
      (∀ t', (∀ l < 4, t'.zlane d l = shufDwords (s.mem.readW (s.gpr r + BitVec.ofNat 64 (1024 * j) +
        BitVec.ofNat 64 (16 * l)) 128) 0xF5) ∧
        ZOnly [d] t t' → WP isa (.block is) t' Q) → WP isa (.block (.vmovshdupLoad d (at_ r (1024 * j)) :: is)) t Q := by
    intro t d r is Q hm hg h1 h2 hin k
    refine WP.block_cons_iff.mpr ⟨_, by
      simp only [exec, State.load512, ea_atD, hm, hg, h1, h2, hin, ite_true, Option.map_some]; rfl, k _ ?_⟩
    obtain ⟨a, b⟩ := setZ_ok t d fun l =>
      shufDwords ((s.mem.readW (s.gpr r + BitVec.ofNat 64 (1024 * j)) 512).extractLsb' (128 * l) 128) 0xF5
    exact ⟨fun l hl => by rw [a l hl, lane_readW512 _ _ hl], b⟩
  refine ld rfl rfl rfl rfl hr fun s1 ⟨v1, o1⟩ => ld o1.mem o1.gpr o1.rd o1.wr hr' fun s2 ⟨v2, o2⟩ => ?_
  obtain o12 := o1.trans o2
  refine sh o12.mem o12.gpr o12.rd o12.wr hr fun s3 ⟨v3, o3⟩ => ?_
  obtain o13 := o12.trans o3
  refine sh o13.mem o13.gpr o13.rd o13.wr hr' fun s4 ⟨v4, o4⟩ => WP.block_nil ⟨fun l hl => ⟨?_, ?_, ?_, ?_⟩, o13.trans o4⟩
  · rw [o4.lane _ (by decide) l hl, o3.lane _ (by decide) l hl, o2.lane _ (by decide) l hl, v1 l hl, hA l hl]
  · rw [o4.lane _ (by decide) l hl, o3.lane _ (by decide) l hl, v2 l hl, hB l hl]
  · rw [o4.lane _ (by decide) l hl, v3 l hl, hA l hl]
  · rw [v4 l hl, hB l hl]

/-- What `dotOp` does to each lane. -/
def opS : Nat → List Instr
  | 0 => [xmov .xmm5 .xmm0, xb .pmuldq .xmm5 .xmm1, xmov .xmm6 .xmm2, xb .pmuldq .xmm6 .xmm3]
  | _ + 1 => [xb .pmuldq .xmm0 .xmm1, xb .pmuldq .xmm2 .xmm3, xb .paddq .xmm5 .xmm0, xb .paddq .xmm6 .xmm2]

theorem lane_op : ∀ j, zlaneSseBlock (Avx512.dotOp j) = some (opS j)
  | 0 => by decide +kernel
  | _ + 1 => (by decide +kernel : zlaneSseBlock (Avx512.dotOp 1) = some (opS 1))

theorem lane_red : zlaneSseBlock Avx512.dotRed = some dotRedS := by decide +kernel

theorem opS_ok (s : State) (h2 : s.xmm .xmm2 = shufDwords (s.xmm .xmm0) 0xF5)
    (h3 : s.xmm .xmm3 = shufDwords (s.xmm .xmm1) 0xF5) : ∀ j,
    WP isa (.block (opS j)) s fun s' => (s'.xmm .xmm5 = macES (acc j (s.xmm .xmm5)) (s.xmm .xmm0) (s.xmm .xmm1) ∧
      s'.xmm .xmm6 = macOS (acc j (s.xmm .xmm6)) (s.xmm .xmm0) (s.xmm .xmm1)) ∧
      XOnly [.xmm0, .xmm2, .xmm5, .xmm6] s s'
  | 0 => by
    simp only [opS, xmov, xb, acc, macES, macOS, zero_paddq]
    vrun [eval_movdqa]
    rw [h2, h3]
    exact ⟨⟨trivial, rfl⟩, by xonly⟩
  | _ + 1 => by
    simp only [opS, xb, acc, macES, macOS]
    vrun
    rw [h2, h3]
    exact ⟨⟨trivial, rfl⟩, by xonly⟩

/-- `VConsts` in every lane. -/
def ZConsts (s : State) : Prop := ∀ l < 4, VConsts (s.zproj l)

theorem ZOnly.consts {rs : List XReg} {s s' : State} (h : ZOnly rs s s') (hc : ZConsts s)
    (h14 : XReg.xmm14 ∉ rs) (h15 : XReg.xmm15 ∉ rs) : ZConsts s' := fun l hl =>
  ⟨by rw [State.zproj_xmm, h.lane _ h15 l hl]; exact (hc l hl).q,
    by rw [State.zproj_xmm, h.lane _ h14 l hl]; exact (hc l hl).qinv⟩

/-- The sums of the first `n` products of the sixteen coefficients `Av j t`,
`Bv j t` (`t < 16`) in the quadwords of the lanes of `zmm5` (even `t`) and
`zmm6` (odd), or for `n = 0` anything. -/
def AccOk (s : State) (Av Bv : Nat → Nat → Int) (n : Nat) : Prop :=
  ∀ l < 4, ∀ k < 2,
    qword (acc n (s.zlane .xmm5 l)) k = BitVec.ofInt 64 (dsumS (fun j => Av j (4 * l + 2 * k)) (fun j => Bv j (4 * l + 2 * k)) n) ∧
    qword (acc n (s.zlane .xmm6 l)) k = BitVec.ofInt 64 (dsumS (fun j => Av j (4 * l + 2 * k + 1)) (fun j => Bv j (4 * l + 2 * k + 1)) n)

/-- The first `n` products. -/
theorem macs_ok {c : Nat} {Av Bv : Nat → Nat → Int} {s : State}
    (hr : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 64)
    (hr' : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 64)
    (ha : ∀ j < c, ∀ l < 4, ∀ e < 4, (dword (s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * j) +
      BitVec.ofNat 64 (16 * l)) 128) e).toInt = Av j (4 * l + e))
    (hb : ∀ j < c, ∀ l < 4, ∀ e < 4, (dword (s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * j) +
      BitVec.ofNat 64 (16 * l)) 128) e).toInt = Bv j (4 * l + e)) :
    ∀ n ≤ c, WP isa (.block ((List.range n).flatMap fun j => Avx512.dotLoads j ++ Avx512.dotOp j)) s fun s' =>
      AccOk s' Av Bv n ∧ ZOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm5, .xmm6] s s'
  | 0, _ => WP.block_nil
    ⟨fun _ _ _ _ => ⟨by simp [acc, qword, dsumS], by simp [acc, qword, dsumS]⟩, ZOnly.refl _ s⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WP.block_append_iff]
    refine WP.mono (macs_ok hr hr' ha hb n (by omega_using [hn])) fun s1 ⟨A1, o1⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (loads_ok (s := s1) (j := n)
      (A := fun l => s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (16 * l)) 128)
      (B := fun l => s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (16 * l)) 128)
      (by rw [o1.rd, o1.wr, o1.gpr]; exact hr n (by omega_using [hn]))
      (by rw [o1.rd, o1.wr, o1.gpr]; exact hr' n (by omega_using [hn]))
      (fun l _ => by rw [o1.mem, o1.gpr]) (fun l _ => by rw [o1.mem, o1.gpr])) fun s2 ⟨L2, o2⟩ => ?_
    refine WP.mono (zlanes (lane_op n) (P := fun l t =>
        t.xmm .xmm5 = macES (acc n ((s2.zproj l).xmm .xmm5)) ((s2.zproj l).xmm .xmm0) ((s2.zproj l).xmm .xmm1) ∧
        t.xmm .xmm6 = macOS (acc n ((s2.zproj l).xmm .xmm6)) ((s2.zproj l).xmm .xmm0) ((s2.zproj l).xmm .xmm1))
      fun l hl => opS_ok _ (by rw [State.zproj_xmm, State.zproj_xmm, (L2 l hl).2.2.1, (L2 l hl).1])
        (by rw [State.zproj_xmm, State.zproj_xmm, (L2 l hl).2.2.2, (L2 l hl).2.1]) n) fun s3 ⟨M3, o3⟩ => ⟨?_, ?_⟩
    · intro l hl k hk
      obtain x5 : (s2.zproj l).xmm .xmm5 = s1.zlane .xmm5 l := by rw [State.zproj_xmm, o2.lane _ (by decide) l hl]
      obtain x6 : (s2.zproj l).xmm .xmm6 = s1.zlane .xmm6 l := by rw [State.zproj_xmm, o2.lane _ (by decide) l hl]
      obtain e5 : s3.zlane .xmm5 l = _ := (M3 l hl).1
      obtain e6 : s3.zlane .xmm6 l = _ := (M3 l hl).2
      obtain a0 := ha n (by omega_using [hn]) l hl (2 * k) (by omega_using [hk])
      obtain a1 := ha n (by omega_using [hn]) l hl (2 * k + 1) (by omega_using [hk])
      obtain b0 := hb n (by omega_using [hn]) l hl (2 * k) (by omega_using [hk])
      obtain b1 := hb n (by omega_using [hn]) l hl (2 * k + 1) (by omega_using [hk])
      rw [← (L2 l hl).1, ← State.zproj_xmm] at a0 a1
      rw [← (L2 l hl).2.1, ← State.zproj_xmm] at b0 b1
      rw [show 4 * l + (2 * k + 1) = 4 * l + 2 * k + 1 by omega_using []] at a1 b1
      refine ⟨?_, ?_⟩
      · rw [e5, acc_succ, qword_macES hk (by rw [x5]; exact (A1 l hl k hk).1), a0, b0]
        rfl
      · rw [e6, acc_succ, qword_macOS hk (by rw [x6]; exact (A1 l hl k hk).2), a1, b1]
        rfl
    · exact ((o1.trans o2).trans o3).mono (by simp)

theorem ZConsts.gpr {s s' : State} (hc : ZConsts s) (h : ∀ r l, s'.zlane r l = s.zlane r l) : ZConsts s' := fun l hl =>
  ⟨by rw [State.zproj_xmm, h]; exact (hc l hl).q, by rw [State.zproj_xmm, h]; exact (hc l hl).qinv⟩

/-- The constants, broadcast from those of the low lane. -/
theorem zconsts_ok (s : State) : WP isa (.block Avx512.zconsts) s fun s' => ZConsts s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem := by
  rw [Avx512.zconsts, WP.block_append_iff]
  refine WP.mono (yconsts_ok s) fun s1 ⟨c1, k1, m1, _, _⟩ => ?_
  obtain h15 : s1.xmm .xmm15 = qV := (c1 0 (by decide)).q
  obtain h14 : s1.xmm .xmm14 = qinvV := (c1 0 (by decide)).qinv
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨fun l hl => ⟨?_, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [State.zproj_xmm, zlane_vpbroadcastq _ _ _ _ hl, ifn (by decide), zlane_vpbroadcastq _ _ _ _ hl, ifp rfl, h15]; decide
  · rw [State.zproj_xmm, zlane_vpbroadcastq _ _ _ _ hl, ifp rfl]
    rw [show ((ZOp.vpbroadcastq .xmm15 .xmm15).exec s1).xmm .xmm14 = s1.xmm .xmm14 from rfl, h14]; decide
  · exact ⟨fun r hr => by rw [ZOp.exec_gpr, ZOp.exec_gpr]; exact k1.1 r hr, by rw [ZOp.exec_rd, ZOp.exec_rd]; exact k1.2.1,
      by rw [ZOp.exec_wr, ZOp.exec_wr]; exact k1.2.2⟩
  · rw [ZOp.exec_mem, ZOp.exec_mem, m1]

/-- After `i` iterations of the loop, from `s₀`. -/
structure DI (o a b : Addr) (c : Nat) (s₀ : State) (i : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = coeffAddr o (16 * i)
  r10 : s.gpr .r10 = coeffAddr a (16 * i)
  rdx : s.gpr .rdx = coeffAddr b (16 * i)
  keep : Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s
  zc : ZConsts s
  frame : Frame [pR o] s₀.mem s.mem
  done : ∀ k < 16 * i, IsOut (coeffAt s.mem o k) (dotOut s₀.mem a b c k)

section
variable {o a b : Addr} {c : Nat} {s₀ : State} (hc0 : 0 < c) (hc8 : c ≤ 8) (hwo : pR o ∈ s₀.wr)
  (hra : ∀ j < c, ∀ k, k + 16 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (a + BitVec.ofNat 64 (1024 * j)) k) 64)
  (hrb : ∀ j < c, ∀ k, k + 16 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (b + BitVec.ofNat 64 (1024 * j)) k) 64)
  (hda : ∀ j < c, (pR (a + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hdb : ∀ j < c, (pR (b + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hA : ∀ j < c, ∀ k < 256, (famS s₀.mem a j k).natAbs < rowB j) (hB : ∀ j < c, ∀ k < 256, (famS s₀.mem b j k).natAbs < 92184587)
include hc0 hc8 hwo hra hrb hda hdb hA hB

theorem step {i : Nat} (hi : i < 16) {s : State} (hI : DI o a b c s₀ i s) :
    WP isa (.block (Avx512.dotBody c ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      DI o a b c s₀ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain j0 : 16 * i + 16 ≤ 256 := by omega_using [hi]
  -- the values of the coefficients loaded
  obtain hv : ∀ (p : Addr), (∀ j < c, (pR (p + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o)) → ∀ j < c, ∀ l < 4,
      ∀ e < 4, (dword (s.mem.readW (coeffAddr p (16 * i) + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (16 * l)) 128)
        e).toInt = famS s₀.mem p j (16 * i + (4 * l + e)) := fun p hd j hj l hl e he => by
    rw [addr_fam, dword_readW _ _ he, lane_load, coeffAddr_add, ← coeffAt_eq, famS, ← Nat.add_assoc,
      coeffAt_frame hI.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd j hj) (by rw [n_eq]; omega_using [hi, hl, he])]
  simp only [Avx512.dotBody, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (macs_ok (Av := fun j t => famS s₀.mem a j (16 * i + t)) (Bv := fun j t => famS s₀.mem b j (16 * i + t))
    (fun j hj => by
      rw [hI.r10, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hra j hj _ j0)
    (fun j hj => by
      rw [hI.rdx, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hrb j hj _ j0)
    (fun j hj l hl e he => by rw [hI.r10]; exact hv a hda j hj l hl e he)
    (fun j hj l hl e he => by rw [hI.rdx]; exact hv b hdb j hj l hl e he)
    c (Nat.le_refl _)) fun s2 ⟨A2, o12⟩ => ?_
  simp only [AccOk, acc_pos hc0] at A2
  rw [WP.block_append_iff]
  refine WP.mono (zlanes lane_red (P := fun l t => t.xmm .xmm5 = redVS ((s2.zproj l).xmm .xmm5) ((s2.zproj l).xmm .xmm6))
    fun l hl => WP.mono (dotRedS_ok (o12.consts hI.zc (by decide) (by decide) l hl)) fun t ⟨h5, ht⟩ => ⟨h5, ht⟩)
    fun s3 ⟨R3, o3⟩ => ?_
  obtain o13 := o12.trans o3
  -- the eight results
  obtain hres : ∀ l < 4, ∀ e < 4, IsOut (dword (s3.zlane .xmm5 l) e) (dotOut s₀.mem a b c (16 * i + 4 * l + e)) := by
    intro l hl e he
    obtain e3 : s3.zlane .xmm5 l = _ := R3 l hl
    obtain ⟨d1, d2⟩ := dot_laneS (e := (s2.zproj l).xmm .xmm5) (o := (s2.zproj l).xmm .xmm6)
      (A := fun j t => famS s₀.mem a j (16 * i + (4 * l + t)))
      (B := fun j t => famS s₀.mem b j (16 * i + (4 * l + t))) hc8
      (fun j hj t ht => hA j hj _ (by omega_using [hi, hl, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, hl, ht]))
      (fun k hk => by rw [State.zproj_xmm]; exact (A2 l hl k hk).1)
      (fun k hk => by rw [State.zproj_xmm, (A2 l hl k hk).2]; simp only [Nat.add_assoc]) he
    rw [e3]
    refine ⟨d1, d2.trans ?_⟩
    simp only [dotOut, Nat.add_assoc]
  obtain g3 : s3.gpr .r8 = coeffAddr o (16 * i) := by rw [o13.gpr, hI.r8]
  obtain w0 : InRegions s3.wr (s3.gpr .r8) 64 := by
    rw [o13.wr, g3, hI.keep.2.2]; exact ⟨_, hwo, pR_contains64 o hi⟩
  simp only [Avx512.zadd]
  vrund [State.store512_eq, State.setMem_gpr, State.setMem_wr, State.setMem_mem, State.setMem_rd, w0]
  rw [g3, o13.mem]
  obtain pa : ∀ p : Addr, coeffAddr p (16 * i) + 64 = coeffAddr p (16 * (i + 1)) := fun p => by
    rw [show (64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) from rfl, coeffAddr_add, show 16 * i + 16 = 16 * (i + 1) by omega_using []]
  refine ⟨⟨?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, ?_, fun k hk => ?_⟩, by rw [o13.gpr], by rw [o13.gpr]⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    exact pa o
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.r10]; exact pa a
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rdx]; exact pa b
  · have hr0 := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ite_false,
      State.setMem_gpr]
    rw [o13.gpr, hI.keep.1 r hr0]
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, State.setMem_rd]; rw [o13.rd, hI.keep.2.1]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, State.setMem_wr]; rw [o13.wr, hI.keep.2.2]
  · exact ZConsts.gpr (o13.consts hI.zc (by decide) (by decide)) fun _ _ => rfl
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains64 _ hi)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    rw [coeffAt_write512 _ _ hi _ (by omega_using [hi, hk])]
    split
    · rename_i hk'
      obtain h := hres (k % 16 / 4) (by omega_using []) (k % 16 % 4) (by omega_using [])
      rw [show 16 * i + 4 * (k % 16 / 4) + k % 16 % 4 = k by omega_using [hk'],
        ← State.zmm_extract s3 _ (by omega_using []) (by omega_using [])] at h
      rw [show 32 * (k % 16) = 8 * (16 * (k % 16 / 4) + 4 * (k % 16 % 4)) by omega_using []]
      exact h
    · exact hI.done k (by omega_arith)

/-- The loop, from the constants and the pointers, in `s₀`. -/
theorem pass_ok (h8 : s₀.gpr .r8 = o) (h10 : s₀.gpr .r10 = a) (hdx : s₀.gpr .rdx = b) (hc : ZConsts s₀) :
    WP isa (rcxLoop 16 (Avx512.dotBody c)) s₀ fun s' => (∀ k < 256, IsOut (coeffAt s'.mem o k) (dotOut s₀.mem a b c k)) ∧
      Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s' ∧ Frame [pR o] s₀.mem s'.mem := by
  refine WP.seq (WP.mono (Q := fun (s1 : State) => GOnly [.rcx] s₀ s1 ∧ (∀ r l, s1.zlane r l = s₀.zlane r l) ∧
    s1.gpr .rcx = BitVec.ofNat 64 16) (by vrund; exact ⟨by gonlyd, fun _ _ => rfl⟩) fun s1 ⟨o1, z1, hcx⟩ => ?_)
  refine wp_countdown (N := 16) (by decide) (by decide) (DI o a b c s₀)
    (fun i hi u hI _ => step hc0 hc8 hwo hra hrb hda hdb hA hB hi hI) (fun u hI => ⟨fun k hk => hI.done k (by omega_using [hk]), hI.keep, hI.frame⟩)
    ⟨by rw [o1.keep.gpr (by decide), h8, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [o1.keep.gpr (by decide), h10, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [o1.keep.gpr (by decide), hdx, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      o1.keep.mono (by simp), hc.gpr z1, by rw [o1.mem]; exact Frame.refl _ _, fun k hk => absurd hk (by omega_using [])⟩ hcx

end

/-! ## The function -/

theorem sum_correct {c : Nat} (hc0 : 0 < c) (hc8 : c ≤ 8)
    (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r10]) (Avx512.dot c) = true)
    (hctl : ctlOk (Avx512.dot c) = true) (s : State) (hs : (sumK true c).pre s) :
    ∃ t s', Exec isa (Avx512.dot c) s t s' ∧ abiPreserved s s' ∧ (sumK true c).post s s' := by
  obtain ⟨hrd, hwr, d1, d2, r1, pa, pb⟩ := hs
  have hW : WP isa (Avx512.dot c) s fun s' => (Representation.sum true).Is s'.mem (s.gpr .rdi) (Representation.encode true (Proof.MlDsa.dotNTT
      (fun j => (Representation.row true j).val s.mem (s.gpr .rsi + BitVec.ofNat 64 (1024 * j)))
      (fun j => (Representation.hat true).val s.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j))) c)) ∧
      Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (zconsts_ok s) fun s2 ⟨c2, k2, m2⟩ => ?_
    refine WP.mono (Q := fun (s3 : State) => s3.gpr .r8 = s.gpr .rdi ∧ s3.gpr .r10 = s.gpr .rsi ∧
        GOnly [.r8, .r10] s2 s3 ∧ ∀ r l, s3.zlane r l = s2.zlane r l)
      (by vrund [k2.gpr (r := .rdi) (by decide), k2.gpr (r := .rsi) (by decide)]; exact ⟨by gonlyd, fun _ _ => rfl⟩)
      fun s3 ⟨h8, h10, og, hy⟩ => ?_
    have c3 : ZConsts s3 := c2.gpr hy
    have k3 : Keep [.rax, .r8, .r10] s s3 := (k2.trans og.keep).mono (by simp)
    have m3 : s3.mem = s.mem := by rw [og.mem, m2]
    have hr : ∀ p : Addr, famR p c ∈ s.rd → ∀ j < c, ∀ k, k + 16 ≤ 256 →
        InRegions (s3.rd ++ s3.wr) (coeffAddr (p + BitVec.ofNat 64 (1024 * j)) k) 64 := fun p hp j hj k hk =>
      ⟨famR p c, by rw [k3.2.1]; exact List.mem_append_left _ hp, by
        rw [coeffAddr, VG.Offset.add_add]; exact VG.Offset.contains_base _ (by omega_using [hj, hk]) (by omega_using [hc8, hj, hk])⟩
    refine WP.seq (WP.mono (pass_ok (s₀ := s3) hc0 hc8 (by rw [k3.2.2, hwr]; exact List.mem_singleton_self _)
      (hr _ (by rw [hrd]; simp)) (hr _ (by rw [hrd]; simp))
      (fun j hj => (d1.sub_right (fam_sub _ hj)).symm) (fun j hj => (d2.sub_right (fam_sub _ hj)).symm)
      (fun j hj k hk => by rw [m3]; exact rowB_of (pa j hj) hk)
      (fun j hj k hk => by rw [m3]; exact hatB_of (pb j hj) hk)
      h8 h10 (k3.gpr (by decide)) c3) fun u ⟨hP, _, fu⟩ => ?_)
    refine WP.mono (Q := fun (v : State) => v.mem = u.mem) (by simp only [yepi]; vrund; rfl) fun v hv => ?_
    rw [hv]
    exact ⟨dotOut_is m3 hP, by rw [← m3]; exact fu⟩
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r10] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using r1)), hP⟩

theorem sum_verified4 : Verified X86_64.target (Avx512.dot 4) (Representation.dotContract 4 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 4) (by taint_decide)) (by sum_implies 4)

theorem sum_verified5 : Verified X86_64.target (Avx512.dot 5) (Representation.dotContract 5 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 5) (by taint_decide)) (by sum_implies 5)

theorem sum_verified6 : Verified X86_64.target (Avx512.dot 6) (Representation.dotContract 6 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 6) (by taint_decide)) (by sum_implies 6)

theorem sum_verified7 : Verified X86_64.target (Avx512.dot 7) (Representation.dotContract 7 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 7) (by taint_decide)) (by sum_implies 7)

theorem sum_verified8 : Verified X86_64.target (Avx512.dot 8) (Representation.dotContract 8 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 8) (by taint_decide)) (by sum_implies 8)

end VG.Proof.MlDsa.X86_64.Arith.ZDot
