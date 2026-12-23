module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-DSA on x86-64: the NTT and its inverse with AVX2

Proven as with AVX-512 (`Avx512.lean`), by running the code on terms, with the
same terms, rules and layers. The machine is another, of registers of eight
doublewords and this code's steps.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.Shoup

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith VG.Impl.MlDsa.X86_64.Arith.Shoup
open VG.Proof.MlDsa.Arith VG.Proof.MlDsa.Arith.Lazy
open VG.Impl.MlKem.X86_64 (rcxLoop)
open VG.Proof.MlKem.X86_64 (Keep ifp ifn add_ofNat_zero sx_ofNat wp_countdown writesIn)
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlDsa.X86_64.Arith.Lazy (dword_pminud dword_pmaddwd_q qword_pmuldq lift)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (E Rules Y Y.get xi prE mulL isOut fwdR invR Ev Hd shoupD redZ redZ_ok fwdE invE fwd_ok inv_ok
  fl fl_rel lastW_ok correct_of prE_ne get_map get_zipWith get_mulL xi_inj xi_lt isOut_get iter One one_of row_get dword_pmulld mod4_lt mod2_lt
  getD_flatMap length_flatMap val_lt cstOk pair_lo pair_hi zdec_ok zcnt_ok)

/-! ## Steps -/

/-- An instruction that moves doublewords. -/
inductive Mv
  | odd | swap | lanes0 | lanes1 | blend | lqdq | hqdq | ldq | hdq | sl4 | sr4

/-- Which of the doublewords of the two sources, `0` to `7` and `8` to `15`, or none, `16`, become the result's. -/
def Mv.idx : Mv → List Nat
  | .odd => [1, 1, 3, 3, 5, 5, 7, 7]
  | .swap => [2, 0, 3, 1, 6, 4, 7, 5]
  | .lanes0 => [0, 1, 2, 3, 8, 9, 10, 11]
  | .lanes1 => [4, 5, 6, 7, 12, 13, 14, 15]
  | .blend => [0, 9, 2, 11, 4, 13, 6, 15]
  | .lqdq => [0, 1, 8, 9, 4, 5, 12, 13]
  | .hqdq => [2, 3, 10, 11, 6, 7, 14, 15]
  | .ldq => [0, 8, 1, 9, 4, 12, 5, 13]
  | .hdq => [2, 10, 3, 11, 6, 14, 7, 15]
  | .sl4 => [16, 0, 1, 2, 16, 4, 5, 6]
  | .sr4 => [1, 2, 3, 16, 5, 6, 7, 16]

def Mv.op (d a b : XReg) : Mv → VOp
  | .odd => .vpshufd .l256 d a 0xF5
  | .swap => .vpshufd .l256 d a 0x72
  | .lanes0 => .vperm2i128 d a b 0x20
  | .lanes1 => .vperm2i128 d a b 0x31
  | .blend => .vpblendd .l256 d a b 0xAA
  | .lqdq => .vbin .vpunpcklqdq .l256 d a b
  | .hqdq => .vbin .vpunpckhqdq .l256 d a b
  | .ldq => .vbin .vpunpckldq .l256 d a b
  | .hdq => .vbin .vpunpckhdq .l256 d a b
  | .sl4 => .vshift .pslldq .l256 d a 4
  | .sr4 => .vshift .psrldq .l256 d a 4

/-- One or more instructions. -/
inductive M
  | ld (d : XReg) (k : Nat) | st (k : Nat) (r : XReg)
  | row (d : XReg) (k : Nat) | row8 (d : XReg) (k : Nat)
  | mv (o : Mv) (d a b : XReg)
  | mul (x z n0 n1 : XReg)
  | add (d a b : XReg) | sub (d a b : XReg)
  | red (x : XReg) | cadd (x : XReg)
  | first | at_ (k : Nat) | dx (k : Nat) | r8 (k : Nat) | r8s (k : Nat)

def M.code : M → List Instr
  | .ld d k => [load d k]
  | .st k r => [store k r]
  | .row d k => [Shoup.row d k]
  | .row8 d k => [Shoup.row8 d k]
  | .mv o d a b => [.vop (o.op d a b)]
  | .mul x z n0 n1 => Shoup.mul x z n0 n1
  | .add d a b => [yb .vpaddd d a b]
  | .sub d a b => [yb .vpsubd d a b]
  | .red x => Shoup.red x
  | .cadd x => Shoup.cadd x
  | .first => [Shoup.first]
  | .at_ k => [at_row k]
  | .dx k => [fwdBy .rdx k]
  | .r8 k => [fwdBy .r8 k]
  | .r8s k => [back k]

/-- The registers, the polynomial's 32 pieces, and which of these `rdx` is at and which row `r8`. -/
structure St where
  regs : List Y
  mem : List Y
  px : Nat
  pz : Nat

def St.reg (σ : St) (r : XReg) : Y := σ.regs.getD (xi r) []

def St.set (σ : St) (d : XReg) (v : Y) : St := { σ with regs := σ.regs.set (xi d) v }

/-- Doubleword `i` of `a` and `b`. -/
def pick (a b : Y) (i : Nat) : E := bif Nat.blt i 8 then a.get i else bif Nat.blt i 16 then b.get (i - 8) else .junk

/-- `a` starts with `n` constants `11 q`. -/
def isQ11 : Nat → Y → Bool
  | 0, _ => true
  | n + 1, .c .q11 :: l => isQ11 n l
  | _, _ => false

/-- `a` starts with `n` constants `2²³ - 1`. -/
def isM23 : Nat → Y → Bool
  | 0, _ => true
  | n + 1, .c .m23 :: l => isM23 n l
  | _, _ => false

def St.step (R : Rules) (σ : St) : M → Option St
  | .ld d k => bif Nat.blt (σ.px + k) 32 then some (σ.set d (σ.mem.getD (σ.px + k) [])) else none
  | .st k r => bif Nat.blt (σ.px + k) 32 then some { σ with mem := σ.mem.set (σ.px + k) (σ.reg r) } else none
  | .row d k => bif Nat.blt k 100 then some (σ.set d ((rows.getD k []).map .c)) else none
  | .row8 d k => bif Nat.blt (σ.pz + k) 100 then some (σ.set d ((rows.getD (σ.pz + k) []).map .c)) else none
  | .mv o d a b => some (σ.set d (o.idx.map (pick (σ.reg a) (σ.reg b))))
  | .mul x z n0 n1 => some (((σ.set .xmm2 []).set .xmm4 []).set x (mulL R (σ.reg x) (σ.reg z) (σ.reg n0) (σ.reg n1)))
  | .add d a b => some (σ.set d ((σ.reg a).zipWith R.add (σ.reg b)))
  | .sub d a b => some (σ.set d ((σ.reg a).zipWith R.sub (σ.reg b)))
  | .red x => bif isQ11 8 (σ.reg .xmm11) && isM23 8 (σ.reg .xmm10) then
      some ((σ.set .xmm2 []).set x ((σ.reg x).map R.red)) else none
  | .cadd x => some ((σ.set .xmm2 []).set x ((σ.reg x).map R.cadd))
  | .first => some { σ with px := 0 }
  | .at_ k => some { σ with pz := k }
  | .dx k => some { σ with px := σ.px + k }
  | .r8 k => some { σ with pz := σ.pz + k }
  | .r8s k => bif Nat.ble k σ.pz then some { σ with pz := σ.pz - k } else none

/-- The registers and immediates of a step are ones the machine follows. -/
def M.ok : M → Bool
  | .ld d _ | .row d _ | .row8 d _ | .mv _ d _ _ | .add d _ _ | .sub d _ _ => d != .xmm15
  | .mul x z n0 n1 => !([XReg.xmm2, .xmm4, .xmm15].contains x) && !([XReg.xmm2, .xmm4].contains z) && n0 != .xmm4 &&
      !([XReg.xmm2, .xmm4].contains n1)
  | .red x => !([XReg.xmm2, .xmm10, .xmm11, .xmm15].contains x)
  | .cadd x => x != .xmm2 && x != .xmm15
  | .at_ k | .dx k | .r8 k | .r8s k => Nat.blt k 67108864
  | _ => true

def St.run (R : Rules) (σ : St) : List M → Option St
  | [] => some σ
  | i :: is => (σ.step R i).bind fun σ' => σ'.run R is

inductive P
  | blk (l : List M) | seq (c d : P) | rcx (n : Nat) (l : List M) | rax (n : Nat) (c : P)

def P.code : P → Prog isa
  | .blk l => .block (l.flatMap M.code)
  | .seq c d => .seq c.code d.code
  | .rcx n l => rcxLoop n (l.flatMap M.code)
  | .rax n c => raxLoop n c.code

/-- `c`'s code, then the function's last instructions. -/
def P.fin : P → Prog isa
  | .seq c d => .seq c.code d.fin
  | c => .seq c.code (.block yepi)

/-- The function whose code between its prologue, which starts at row `k`, and its epilogue is `c`'s. -/
def P.fn (k : Nat) : P → Prog isa
  | .seq (.blk l) d => .seq (.block (pro k ++ l.flatMap M.code)) d.fin
  | _ => .block []

/-- No step but in the loops of `raxLoop` writes `rax`. -/
def P.noRax : P → Bool
  | .blk _ | .rcx _ _ => true
  | .seq c d => c.noRax && d.noRax
  | .rax _ _ => false

def P.ok : P → Bool
  | .blk l => l.all M.ok
  | .seq c d => c.ok && d.ok
  | .rcx n l => Nat.ble 1 n && Nat.blt n 256 && l.all M.ok
  | .rax n c => Nat.ble 1 n && Nat.blt n 256 && (c.ok && c.noRax)

def P.run (R : Rules) : P → St → Option St
  | .blk l, σ => σ.run R l
  | .seq c d, σ => (c.run R σ).bind (d.run R)
  | .rcx n l, σ => iter (·.run R l) n σ
  | .rax n c, σ => iter (c.run R) n σ

/-! ## The transforms -/

def modd (d a : XReg) : M := .mv .odd d a a
def mbf (a b o z n n' : XReg) : List M := [.mul b z n n'] ++ [.sub o a b, .add a a b]
def mibf (a b o z n n' : XReg) : List M := [.sub o b a, .add a a b] ++ [.mul o z n n']
def mzeta3 : List M := [.row8 .xmm7 0, .row8 .xmm9 1, .row8 .xmm11 2, modd .xmm8 .xmm7, modd .xmm10 .xmm9, modd .xmm12 .xmm11]
def mload4 (d : Nat) : List M := [.ld .xmm0 0, .ld .xmm1 d, .ld .xmm5 (2 * d), .ld .xmm6 (3 * d)]
def mfwdQuad (d : Nat) : List M :=
  mload4 d ++ mbf .xmm0 .xmm5 .xmm3 .xmm8 .xmm7 .xmm7 ++ mbf .xmm1 .xmm6 .xmm5 .xmm8 .xmm7 .xmm7 ++
    mbf .xmm0 .xmm1 .xmm6 .xmm10 .xmm9 .xmm9 ++ mbf .xmm3 .xmm5 .xmm1 .xmm12 .xmm11 .xmm11 ++
    [.st 0 .xmm0, .st d .xmm6, .st (2 * d) .xmm3, .st (3 * d) .xmm1]
def mbfRow : List M :=
  [.row8 .xmm12 0, modd .xmm13 .xmm12] ++ mbf .xmm0 .xmm1 .xmm3 .xmm13 .xmm12 .xmm12 ++
    [.st 0 .xmm0, .st 1 .xmm3, .dx 2, .r8 1]
def mfwd8 : List M := [.ld .xmm0 0, .ld .xmm1 1] ++ mbfRow
def mfwd4 : List M := [.ld .xmm5 0, .ld .xmm6 1, .mv .lanes0 .xmm0 .xmm5 .xmm6, .mv .lanes1 .xmm1 .xmm5 .xmm6] ++ mbfRow
def mfwd2 : List M := [.ld .xmm5 0, .ld .xmm6 1, .mv .lqdq .xmm0 .xmm5 .xmm6, .mv .hqdq .xmm1 .xmm5 .xmm6] ++ mbfRow
def mtrn (d e a b : XReg) : List M := [.mv .sl4 .xmm2 b b, .mv .sr4 .xmm4 a a, .mv .blend d a .xmm2, .mv .blend e .xmm4 b]
def mfwd1 : List M :=
  [.ld .xmm5 0, .ld .xmm6 1] ++ mtrn .xmm0 .xmm1 .xmm5 .xmm6 ++ [.row8 .xmm13 0, .row8 .xmm12 1, modd .xmm14 .xmm12] ++
    mbf .xmm0 .xmm1 .xmm3 .xmm13 .xmm12 .xmm14 ++ [.red .xmm0] ++ [.red .xmm3] ++
    [.mv .ldq .xmm5 .xmm0 .xmm3, .mv .hdq .xmm6 .xmm0 .xmm3, .mv .lanes0 .xmm0 .xmm5 .xmm6, .mv .lanes1 .xmm1 .xmm5 .xmm6,
      .st 0 .xmm0, .st 1 .xmm1, .dx 2, .r8 2]

/-- `ntt`, between its prologue and its epilogue. -/
def fwd : P :=
  .seq (.blk mzeta3) <| .seq (.rcx 8 (mfwdQuad 8 ++ [.dx 1])) <| .seq (.blk [.first]) <|
  .seq (.rax 4 (.seq (.blk (.r8 3 :: mzeta3)) (.seq (.rcx 2 (mfwdQuad 2 ++ [.dx 1])) (.blk [.dx 6])))) <|
  .seq (.blk [.first, .r8 3]) <| .seq (.rcx 16 mfwd8) <| .seq (.blk [.first]) <| .seq (.rcx 16 mfwd4) <|
  .seq (.blk [.first]) <| .seq (.rcx 16 mfwd2) <| .seq (.blk [.first, .row .xmm11 1, .row .xmm10 2]) <| .rcx 16 mfwd1

def minv1 : List M :=
  [.ld .xmm5 0, .ld .xmm6 1, .mv .lanes1 .xmm0 .xmm6 .xmm5, .mv .lanes0 .xmm1 .xmm6 .xmm5,
    .mv .swap .xmm0 .xmm0 .xmm0, .mv .swap .xmm1 .xmm1 .xmm1,
    .mv .lqdq .xmm5 .xmm0 .xmm1, .mv .hqdq .xmm6 .xmm0 .xmm1, .row8 .xmm13 0, .row8 .xmm12 1, modd .xmm14 .xmm12] ++
    mibf .xmm5 .xmm6 .xmm3 .xmm13 .xmm12 .xmm14 ++ mtrn .xmm1 .xmm0 .xmm5 .xmm3 ++ [.st 0 .xmm0, .st 1 .xmm1, .dx 2, .r8s 2]
def mibfRow : List M :=
  [.ld .xmm0 0, .ld .xmm1 1, .row8 .xmm12 0, modd .xmm13 .xmm12] ++ mibf .xmm0 .xmm1 .xmm3 .xmm13 .xmm12 .xmm12
def minv2 : List M :=
  mibfRow ++ [.mv .hqdq .xmm5 .xmm0 .xmm3, .mv .lqdq .xmm6 .xmm0 .xmm3, .st 0 .xmm5, .st 1 .xmm6, .dx 2, .r8s 1]
def minv4 : List M :=
  mibfRow ++ [.mv .lanes1 .xmm5 .xmm0 .xmm3, .mv .lanes0 .xmm6 .xmm0 .xmm3, .st 0 .xmm5, .st 1 .xmm6, .dx 2, .r8s 1]
def minv8 : List M := mibfRow ++ [.st 0 .xmm0, .st 1 .xmm3, .dx 2, .r8s 1]
def minvQuad (d : Nat) : List M :=
  mload4 d ++ mibf .xmm0 .xmm1 .xmm3 .xmm12 .xmm11 .xmm11 ++ mibf .xmm5 .xmm6 .xmm1 .xmm10 .xmm9 .xmm9 ++
    mibf .xmm0 .xmm5 .xmm6 .xmm8 .xmm7 .xmm7 ++ mibf .xmm3 .xmm1 .xmm5 .xmm8 .xmm7 .xmm7
def mstore4 (d : Nat) : List M := [.st 0 .xmm0, .st d .xmm3, .st (2 * d) .xmm6, .st (3 * d) .xmm5]
def minvLast : List M :=
  minvQuad 8 ++ [.mul .xmm0 .xmm14 .xmm13 .xmm13] ++ [.mul .xmm3 .xmm14 .xmm13 .xmm13] ++ [.cadd .xmm0] ++ [.cadd .xmm3] ++
    [.cadd .xmm6] ++ [.cadd .xmm5] ++ mstore4 8 ++ [.dx 1]

/-- `nttInv`, between its prologue and its epilogue. -/
def inv : P :=
  .seq (.blk []) <| .seq (.rcx 16 minv1) <| .seq (.blk [.first, .r8 1]) <| .seq (.rcx 16 minv2) <|
  .seq (.blk [.first]) <| .seq (.rcx 16 minv4) <| .seq (.blk [.first]) <| .seq (.rcx 16 minv8) <|
  .seq (.blk [.first, .r8s 2]) <|
  .seq (.rax 4 (.seq (.blk mzeta3) (.seq (.rcx 2 (minvQuad 2 ++ mstore4 2 ++ [.dx 1])) (.blk [.dx 6, .r8s 3])))) <|
  .seq (.blk [.first, .row .xmm7 98, .row .xmm9 4, .row .xmm11 5, .row .xmm13 99, modd .xmm8 .xmm7, modd .xmm10 .xmm9,
    modd .xmm12 .xmm11, modd .xmm14 .xmm13]) <|
  .rcx 8 minvLast

/-- The polynomial in memory, and `r8` at row `k`. -/
def init (k : Nat) : St :=
  ⟨List.replicate 16 [], (List.range 32).map fun j => (List.range 8).map fun e => .v 0 (8 * j + e), 0, k⟩

def outOk : Option St → Bool
  | some σ => (List.range 32).all fun j => isOut 8 (8 * j) (σ.mem.getD j [])
  | none => false

/-! ## The instructions, doubleword by doubleword -/

/-- `s'` is `s` with the first eight doublewords of `d` set to `v 0` to `v 7`. -/
structure DUpd (s s' : State) (d : XReg) (v : Nat → BitVec 32) : Prop where
  val : ∀ e < 8, s'.zdword d e = v e
  other : ∀ r, r ≠ d → ∀ e < 8, s'.zdword r e = s.zdword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem zd_lane (s : State) (r : XReg) {e : Nat} (he : e < 8) : s.zdword r e = dword (s.lane r (e / 4)) (e % 4) := by
  rw [State.zdword, State.zlane, ifp (by omega_using [he])]

theorem DUpd.setV (s : State) (d : XReg) (f : Nat → BitVec 128) :
    DUpd s (s.setV .l256 d (f 0) (f 1)) d (fun e => dword (f (e / 4)) (e % 4)) :=
  ⟨fun e he => by
      rw [zd_lane _ _ he, State.lane_setV256, ifp rfl]
      rcases (by omega_using [he] : e / 4 = 0 ∨ e / 4 = 1) with h | h <;> rw [h] <;> rfl,
    fun r hr e he => by rw [zd_lane _ _ he, zd_lane _ _ he, State.lane_setV256, ifn hr],
    State.setV_gpr .., State.setV_mem .., State.setV_rd .., State.setV_wr .., rfl⟩

theorem DUpd.congr {s s' : State} {d : XReg} {v w : Nat → BitVec 32} (h : DUpd s s' d v) (hv : ∀ e < 8, v e = w e) :
    DUpd s s' d w := { h with val := fun e he => (h.val e he).trans (hv e he) }

theorem wp_vop {is : List Instr} {s : State} {Q : State → Prop} {o : VOp} {d : XReg} {v : Nat → BitVec 32} (h : DUpd s (o.exec s) d v)
    (k : ∀ s', DUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.vop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

theorem upd_bin (op : VBinOp) (s : State) (d a b : XReg) :
    DUpd s ((VOp.vbin op .l256 d a b).exec s) d fun e => dword (op.sse.eval (s.lane a (e / 4)) (s.lane b (e / 4))) (e % 4) :=
  DUpd.setV s d fun l => op.sse.eval (s.lane a l) (s.lane b l)

theorem upd_addd (s : State) (d a b : XReg) :
    DUpd s ((VOp.vbin .vpaddd .l256 d a b).exec s) d fun e => s.zdword a e + s.zdword b e :=
  (upd_bin ..).congr fun e he => by rw [zd_lane _ _ he, zd_lane _ _ he]; exact dword_paddd _ _ (mod4_lt e)

theorem upd_subd (s : State) (d a b : XReg) :
    DUpd s ((VOp.vbin .vpsubd .l256 d a b).exec s) d fun e => s.zdword a e - s.zdword b e :=
  (upd_bin ..).congr fun e he => by rw [zd_lane _ _ he, zd_lane _ _ he]; exact dword_psubd _ _ (mod4_lt e)

theorem upd_mulld (s : State) (d a b : XReg) :
    DUpd s ((VOp.vbin .vpmulld .l256 d a b).exec s) d fun e => s.zdword a e * s.zdword b e :=
  (upd_bin ..).congr fun e he => by rw [zd_lane _ _ he, zd_lane _ _ he]; exact dword_pmulld _ _ (mod4_lt e)

theorem upd_and (s : State) (d a b : XReg) :
    DUpd s ((VOp.vbin .vpand .l256 d a b).exec s) d fun e => s.zdword a e &&& s.zdword b e :=
  (upd_bin ..).congr fun e he => by
    rw [zd_lane _ _ he, zd_lane _ _ he]; exact BitVec.extractLsb'_and

theorem upd_minud (s : State) (d a b : XReg) : DUpd s ((VOp.vbin .vpminud .l256 d a b).exec s) d fun e =>
      if (s.zdword a e).ult (s.zdword b e) then s.zdword a e else s.zdword b e :=
  (upd_bin ..).congr fun e he => by rw [zd_lane _ _ he, zd_lane _ _ he]; exact dword_pminud _ _ (mod4_lt e)

theorem upd_srld (s : State) (d a : XReg) :
    DUpd s ((VOp.vshift .psrld .l256 d a 23).exec s) d fun e => s.zdword a e >>> 23 :=
  (DUpd.setV s d fun l => XShiftOp.eval .psrld (s.lane a l) 23).congr fun e he => by
    rw [zd_lane _ _ he]; exact Lazy.dword_psrld _ _ (by decide) (mod4_lt e)

/-- A register with `q` in every doubleword. -/
theorem lane_q {s : State} {r : XReg} (h : ∀ e < 8, s.zdword r e = 8380417#32) {l : Nat} (hl : l < 2) : s.lane r l = qV := by
  have hd : ∀ i < 4, dword (s.lane r l) i = dword qV i := fun i hi => by
    have := h (4 * l + i) (by omega_using [hl, hi])
    rw [zd_lane _ _ (by omega_using [hl, hi]), show (4 * l + i) / 4 = l by omega_using [hi], show (4 * l + i) % 4 = i by omega_using [hi]] at this
    rw [this, dword_qV hi]; rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (·.getLsbD (i % 32)) (hd (i / 32) (by omega_using [hi]))
  simpa only [dword, BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 32), decide_true, Bool.true_and, Nat.div_add_mod] using this

theorem upd_maddq (s : State) (d a b : XReg) (h : ∀ e < 8, s.zdword b e = 8380417#32) :
    DUpd s ((VOp.vbin .vpmaddwd .l256 d a b).exec s) d fun e => maddQ (s.zdword a e) :=
  (upd_bin ..).congr fun e he => by
    rw [zd_lane _ _ he, lane_q h (by omega_using [he])]; exact dword_pmaddwd_q _ (mod4_lt e)

theorem upd_muldq (s : State) (d a b : XReg) : DUpd s ((VOp.vbin .vpmuldq .l256 d a b).exec s) d fun e =>
      (mulS (s.zdword a (2 * (e / 2))) (s.zdword b (2 * (e / 2)))).extractLsb' (32 * (e % 2)) 32 :=
  (upd_bin ..).congr fun e he => by
    have hq := qword_pmuldq (s.lane a (e / 4)) (s.lane b (e / 4)) (mod2_lt (e / 2))
    rw [zd_lane _ _ (by omega_using [he]), zd_lane _ _ (by omega_using [he]), show 2 * (e / 2) / 4 = e / 4 by omega_using [],
      show 2 * (e / 2) % 4 = 2 * (e / 2 % 2) by omega_using [], ← hq]
    rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h <;> rw [h]
    · rw [show e % 4 = 2 * (e / 2 % 2) by omega_using [h]]; exact dword_lo _ _
    · rw [show e % 4 = 2 * (e / 2 % 2) + 1 by omega_using [h]]; exact dword_hi _ _

/-- What an instruction that moves doublewords leaves. -/
def Mv.lane (o : Mv) (a b : Nat → BitVec 128) (l : Nat) : BitVec 128 :=
  match o with
  | .odd => shufDwords (a l) 0xF5
  | .swap => shufDwords (a l) 0x72
  | .lanes0 => perm2Lanes a b 0x20 l
  | .lanes1 => perm2Lanes a b 0x31 l
  | .blend => blendDwords (a l) (b l) 0xA
  | .lqdq => XBinOp.eval .punpcklqdq (a l) (b l)
  | .hqdq => XBinOp.eval .punpckhqdq (a l) (b l)
  | .ldq => XBinOp.eval .punpckldq (a l) (b l)
  | .hdq => XBinOp.eval .punpckhdq (a l) (b l)
  | .sl4 => XShiftOp.eval .pslldq (a l) 4
  | .sr4 => XShiftOp.eval .psrldq (a l) 4

theorem upd_mv (o : Mv) (s : State) (d a b : XReg) :
    DUpd s ((o.op d a b).exec s) d fun e => dword (o.lane (s.lane a) (s.lane b) (e / 4)) (e % 4) := by
  rw [show (o.op d a b).exec s = s.setV .l256 d (o.lane (s.lane a) (s.lane b) 0) (o.lane (s.lane a) (s.lane b) 1) by cases o <;> rfl]
  exact DUpd.setV s d (o.lane (s.lane a) (s.lane b))

theorem dword_qq (a b : BitVec 128) (i j : Nat) {e : Nat} (he : e < 4) :
    dword (qword b i ++ qword a j) e = if e < 2 then dword a (2 * j + e) else dword b (2 * i + (e - 2)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  split <;> rename_i h
  · simp only [dword, qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
      show 32 * e + k < 64 by omega_using [h, hk], ite_true, show 64 * j + (32 * e + k) = 32 * (2 * j + e) + k by omega_using []]
  · simp only [dword, qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
      show ¬ 32 * e + k < 64 by omega_using [h], ite_false, show 32 * e + k - 64 < 64 by omega_using [he, hk],
      show 64 * i + (32 * e + k - 64) = 32 * (2 * i + (e - 2)) + k by omega_using [h]]

theorem dword_shr (x : BitVec 128) (i : Nat) : dword (x >>> 32) i = dword x (i + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
  exact congrArg _ (by omega_using [])

theorem dword_shl (x : BitVec 128) {i : Nat} (hi : i < 3) : dword (x <<< 32) (i + 1) = dword x i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and,
    decide_eq_true (show 32 * (i + 1) + k < 128 by omega_using [hi, hk]), decide_eq_false (show ¬ 32 * (i + 1) + k < 32 by omega_using []),
    Bool.not_false]
  exact congrArg _ (by omega_using [])

theorem dword_blend (x y : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (blendDwords x y 0xA) i = if i % 2 = 0 then dword x i else dword y i := by
  rcases cases4 hi with rfl | rfl | rfl | rfl
  exacts [(dword_ofDwords_0 ..).trans (ite_eq_left rfl).symm, (dword_ofDwords_1 ..).trans (ite_eq_right (by decide)).symm,
    (dword_ofDwords_2 ..).trans (ite_eq_left rfl).symm, (dword_ofDwords_3 ..).trans (ite_eq_right (by decide)).symm]

theorem dword_ldq (x y : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .punpckldq x y) i = if i % 2 = 0 then dword x (i / 2) else dword y (i / 2) := by
  rcases cases4 hi with rfl | rfl | rfl | rfl
  exacts [(dword_ofDwords_0 ..).trans (ite_eq_left rfl).symm, (dword_ofDwords_1 ..).trans (ite_eq_right (by decide)).symm,
    (dword_ofDwords_2 ..).trans (ite_eq_left rfl).symm, (dword_ofDwords_3 ..).trans (ite_eq_right (by decide)).symm]

theorem dword_hdq (x y : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .punpckhdq x y) i = if i % 2 = 0 then dword x (2 + i / 2) else dword y (2 + i / 2) := by
  rcases cases4 hi with rfl | rfl | rfl | rfl
  exacts [(dword_ofDwords_0 ..).trans (ite_eq_left rfl).symm, (dword_ofDwords_1 ..).trans (ite_eq_right (by decide)).symm,
    (dword_ofDwords_2 ..).trans (ite_eq_left rfl).symm, (dword_ofDwords_3 ..).trans (ite_eq_right (by decide)).symm]

/-- Close a case of `mv_val` by a lemma about the move's operation. -/
macro "mvs " h:term : tactic =>
  `(tactic| (
    simp only [Mv.idx, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, reduceIte, Mv.lane]
    exact $h))

/-- `mvs` by a lemma whose right side is an `if`. -/
macro "mvd " h:term : tactic =>
  `(tactic| (
    simp only [Mv.idx, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, reduceIte, Mv.lane]
    refine Eq.trans $h ?_
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, reduceIte]))

theorem mv_val (o : Mv) (a b : Nat → BitVec 128) {e : Nat} (he : e < 8) (h : o.idx.getD e 16 < 16) :
    dword (o.lane a b (e / 4)) (e % 4) = if o.idx.getD e 16 < 8 then dword (a (o.idx.getD e 16 / 4)) (o.idx.getD e 16 % 4)
      else dword (b ((o.idx.getD e 16 - 8) / 4)) (o.idx.getD e 16 % 4) := by
  rcases (by omega_using [he] : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases o with
    | sl4 => first | exact absurd h (by decide) | mvs dword_shl _ (by decide)
    | sr4 => first | exact absurd h (by decide) | mvs dword_shr _ _
    | odd | swap => mvs dword_shufDwords _ _ (by decide)
    | lanes0 | lanes1 => mvs rfl
    | blend => mvd dword_blend _ _ (by decide)
    | ldq => mvd dword_ldq _ _ (by decide)
    | hdq => mvd dword_hdq _ _ (by decide)
    | lqdq => mvd dword_qq _ _ 0 0 (by decide)
    | hqdq => mvd dword_qq _ _ 1 1 (by decide)

/-- What a block leaves of the state: the doublewords of registers other than `ds`, and all but the registers. -/
structure Same (ds : List XReg) (s s' : State) : Prop where
  other : ∀ r, r ∉ ds → ∀ e < 8, s'.zdword r e = s.zdword r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem DUpd.same {s s' : State} {d : XReg} {v : Nat → BitVec 32} (h : DUpd s s' d v) : Same [d] s s' :=
  ⟨fun r hr => h.other r (by simpa using hr), h.gpr, h.mem, h.rd, h.wr, h.syms⟩

theorem Same.trans {ds ds' : List XReg} {s s' s'' : State} (h : Same ds s s') (h' : Same ds' s' s'') : Same (ds ++ ds') s s'' :=
  ⟨fun r hr e he => by
      rw [List.mem_append, not_or] at hr; rw [h'.other r hr.2 e he, h.other r hr.1 e he],
    h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms⟩

theorem Same.mono {ds ds' : List XReg} {s s' : State} (h : Same ds s s') (hs : ∀ r ∈ ds, r ∈ ds') : Same ds' s s' :=
  { h with other := fun r hr => h.other r fun h => hr (hs r h) }

theorem upd_odd (s : State) (d a : XReg) : DUpd s ((VOp.vpshufd .l256 d a 0xF5).exec s) d fun e => s.zdword a (2 * (e / 2) + 1) :=
  (upd_mv .odd s d a a).congr fun e he => by
    rw [zd_lane _ _ (by omega_using [he]), show (2 * (e / 2) + 1) / 4 = e / 4 by omega_using [], show (2 * (e / 2) + 1) % 4 = 2 * (e % 4 / 2) + 1 by omega_using []]
    refine (dword_shufDwords (s.lane a (e / 4)) 0xF5 (mod4_lt e)).trans (congrArg _ ?_)
    exact (by decide : ∀ i < 4, ((0xF5#8 : BitVec 8).extractLsb' (2 * i) 2).toNat = 2 * (i / 2) + 1) _ (mod4_lt e)

theorem upd_blend (s : State) (d a b : XReg) :
    DUpd s ((VOp.vpblendd .l256 d a b 0xAA).exec s) d fun e => if e % 2 = 0 then s.zdword a e else s.zdword b e :=
  (upd_mv .blend s d a b).congr fun e he => by
    rw [zd_lane _ _ he, zd_lane _ _ he]
    refine (dword_blend (s.lane a (e / 4)) (s.lane b (e / 4)) (mod4_lt e)).trans ?_
    rw [show e % 4 % 2 = e % 2 by omega_using []]

theorem mul_ok {x z n0 n1 : XReg} {s : State} (hx : x ∉ [XReg.xmm2, .xmm4, .xmm15]) (hz : z ∉ [XReg.xmm2, .xmm4])
    (h0 : n0 ≠ .xmm4) (h1 : n1 ∉ [XReg.xmm2, .xmm4]) (hq : ∀ e < 8, s.zdword .xmm15 e = 8380417#32) :
    WP isa (.block (mul x z n0 n1)) s fun s' => Same [x, .xmm2, .xmm4] s s' ∧ ∀ e < 8, s'.zdword x e =
      shoupD (s.zdword x e) (s.zdword z e) (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hz h1
  obtain ⟨x2, x4, x15⟩ := hx
  obtain ⟨z2, z4⟩ := hz
  obtain ⟨n2, n4⟩ := h1
  refine wp_vop (upd_odd s .xmm4 x) fun s1 u1 => wp_vop (upd_muldq s1 .xmm2 x n0) fun s2 u2 =>
    wp_vop (upd_muldq s2 .xmm4 .xmm4 n1) fun s3 u3 => wp_vop (upd_odd s3 .xmm2 .xmm2) fun s4 u4 =>
    wp_vop (upd_blend s4 .xmm2 .xmm2 .xmm4) fun s5 u5 =>
    wp_vop (upd_mulld s5 x x z) fun s6 u6 => wp_vop (upd_mulld s6 .xmm2 .xmm2 .xmm15) fun s7 u7 =>
    wp_vop (upd_subd s7 x x .xmm2) fun s8 u8 => WP.block_nil
      ⟨((u1.same.trans (u2.same.trans (u3.same.trans (u4.same.trans u5.same)))).trans (u6.same.trans (u7.same.trans u8.same))).mono (by simp),
        fun e he => ?_⟩
  have h5 : s5.zdword .xmm2 e = (mulS (s.zdword x e) (if e % 2 = 0 then s.zdword n0 e else s.zdword n1 (e - 1))).extractLsb' 32 32 := by
    rw [u5.val e he]
    rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h
    · rw [ifp h, ifp h, u4.val e he, u3.other _ (by decide) _ (by omega_using [he]), u2.val _ (by omega_using [he]),
        show 2 * ((2 * (e / 2) + 1) / 2) = e by omega_using [h], show (2 * (e / 2) + 1) % 2 = 1 by omega_using [],
        u1.other x x4 e he, u1.other n0 h0 e he]
    · have h' : e % 2 ≠ 0 := by omega_using [h]
      rw [ifn h', ifn h', u4.other _ (by decide) e he, u3.val e he, show 2 * (e / 2) = e - 1 by omega_using [h], h,
        u2.other _ (by decide) _ (by omega_using [he]), u2.other n1 n2 _ (by omega_using [he]), u1.other n1 n4 _ (by omega_using [he]),
        u1.val _ (by omega_using [he]), show 2 * ((e - 1) / 2) + 1 = e by omega_using [h]]
  rw [u8.val e he, u7.other x x2 e he, u7.val e he, u6.val e he, u6.other _ (Ne.symm x2) e he, u6.other _ (Ne.symm x15) e he, h5,
    u5.other x x2 e he, u5.other z z2 e he, u5.other _ (by decide) e he, u4.other x x2 e he, u4.other z z2 e he, u4.other _ (by decide) e he,
    u3.other x x4 e he, u3.other z z4 e he, u3.other _ (by decide) e he,
    u2.other x x2 e he, u2.other z z2 e he, u2.other _ (by decide) e he, u1.other x x4 e he, u1.other z z4 e he, u1.other _ (by decide) e he,
    hq e he]
  rfl

/-! ## The reductions -/

/-- `red` on a doubleword. -/
def redY (x : BitVec 32) : BitVec 32 :=
  csubS (((x + 92184587#32) &&& 8388607#32) - maddQ ((x + 92184587#32) >>> 23))

theorem maddQ_lt : ∀ k < 23, (maddQ (BitVec.ofNat 32 k)).toNat = (4294967296 - 8191 * k) % 4294967296 := by decide

theorem redY_ok {x : Word} (hx : Below 11 x) : redY (bv x) = redZ (bv x) := by
  apply BitVec.eq_of_toNat_eq
  rw [redZ_ok hx, redY]
  obtain ⟨h1, h2⟩ := hx
  obtain hw : (bv x + 92184587#32).toNat = (sval x + 92184587).toNat := by
    have := sval_eq x; have := x.isLt
    rw [BitVec.toNat_add, bv_toNat, BitVec.toNat_ofNat]; omega
  generalize bv x + 92184587#32 = w at hw ⊢
  have hk : (w >>> 23).toNat = w.toNat / 8388608 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm := maddQ_lt (w.toNat / 8388608) (by omega)
  rw [← hk, BitVec.ofNat_toNat, BitVec.setWidth_eq, hk] at hm
  have ha : (w &&& 8388607#32).toNat = w.toNat % 8388608 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 23
  have hs : ((w &&& 8388607#32) - maddQ (w >>> 23)).toNat = w.toNat - 8380417 * (w.toNat / 8388608) := by
    rw [BitVec.toNat_sub, hm, ha]; omega
  rw [residue_val, csubS_toNat (by rw [hs]; omega), hs]
  omega

theorem red_ok {x : XReg} {s : State} (hx : x ∉ [XReg.xmm2, .xmm10, .xmm11, .xmm15])
    (hq : ∀ e < 8, s.zdword .xmm15 e = 8380417#32) (h11 : ∀ e < 8, s.zdword .xmm11 e = 92184587#32)
    (h10 : ∀ e < 8, s.zdword .xmm10 e = 8388607#32) :
    WP isa (.block (red x)) s fun s' => Same [x, .xmm2] s s' ∧ ∀ e < 8, s'.zdword x e = redY (s.zdword x e) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨x2, x10, x11, x15⟩ := hx
  refine wp_vop (upd_addd s x x .xmm11) fun s1 u1 => wp_vop (upd_srld s1 .xmm2 x) fun s2 u2 =>
    wp_vop (upd_and s2 x x .xmm10) fun s3 u3 =>
    wp_vop (upd_maddq s3 .xmm2 .xmm2 .xmm15 fun e he => by
      rw [u3.other _ (Ne.symm x15) e he, u2.other _ (by decide) e he, u1.other _ (Ne.symm x15) e he, hq e he]) fun s4 u4 =>
    wp_vop (upd_subd s4 x x .xmm2) fun s5 u5 =>
    wp_vop (upd_subd s5 .xmm2 x .xmm15) fun s6 u6 => wp_vop (upd_minud s6 x x .xmm2) fun s7 u7 => WP.block_nil
      ⟨((u1.same.trans (u2.same.trans u3.same)).trans (u4.same.trans (u5.same.trans (u6.same.trans u7.same)))).mono (by simp), fun e he => ?_⟩
  rw [u7.val e he, u6.other _ x2 e he, u6.val e he, u5.val e he, u5.other _ (Ne.symm x15) e he, u4.val e he, u4.other x x2 e he,
    u4.other .xmm15 (by decide) e he, u3.val e he, u3.other _ (Ne.symm x2) e he, u3.other _ (Ne.symm x15) e he, u2.val e he,
    u2.other x x2 e he, u2.other .xmm15 (by decide) e he, u2.other .xmm10 (by decide) e he, u1.val e he, u1.other _ (Ne.symm x15) e he,
    u1.other _ (Ne.symm x10) e he, hq e he, h11 e he, h10 e he]
  rfl

theorem cadd_ok {x : XReg} {s : State} (hx : x ≠ .xmm2) (hx15 : x ≠ .xmm15) (hq : ∀ e < 8, s.zdword .xmm15 e = 8380417#32) :
    WP isa (.block (cadd x)) s fun s' => Same [x, .xmm2] s s' ∧ ∀ e < 8, s'.zdword x e = csubS (caddS (s.zdword x e)) := by
  refine wp_vop (upd_addd s .xmm2 x .xmm15) fun s1 u1 => wp_vop (upd_minud s1 x x .xmm2) fun s2 u2 =>
    wp_vop (upd_subd s2 .xmm2 x .xmm15) fun s3 u3 => wp_vop (upd_minud s3 x x .xmm2) fun s4 u4 => WP.block_nil
      ⟨((u1.same.trans u2.same).trans (u3.same.trans u4.same)).mono (by simp), fun e he => ?_⟩
  rw [u4.val e he, u3.other x hx e he, u3.val e he, u2.other _ (Ne.symm hx15) e he, u1.other _ (by decide) e he, hq e he, u2.val e he, u1.other _ hx e he, u1.val e he, hq e he]
  rfl

/-! ## The table -/

theorem rows_length : rows.length = 100 := by decide +kernel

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

theorem tab_length : tab.length = 400 := by
  rw [tab, length_flatMap (m := 4) fun _ => by simp, rows_length]

theorem tab_get {k i : Nat} (hk : k < 100) (hi : i < 4) : tab.getD (4 * k + i) 0 =
    BitVec.ofNat 64 (((rows.getD k []).getD (2 * i) .q).val + 2 ^ 32 * ((rows.getD k []).getD (2 * i + 1) .q).val) := by
  rw [tab, getD_flatMap (m := 4) (fun _ => by simp) [] 0 rows k i (by rw [rows_length]; exact hk) hi]
  simp [List.getD_eq_getElem?_getD, hi]

theorem tbl_ok {s : State} {d : XReg} {m : MemOp} {k : Nat} (hk : k < 100) (hb : s.gpr m.base = s.syms tbl)
    (hm : s.ea m - s.gpr m.base = BitVec.ofNat 64 (32 * k)) :
    WP isa (.block [.vmovdquTbl d m tbl tab]) s fun s' =>
      DUpd s s' d fun e => BitVec.ofNat 32 ((rows.getD k []).getD e .q).val := by
  have hn : (s.ea m - s.gpr m.base).toNat = 32 * k := by
    rw [hm, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hk])
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [tab_length]; omega_using [hk]⟩], WP.block_nil ?_⟩
  refine (DUpd.setV s d fun l => tab.getD (32 * k / 8 + (2 * l + 1)) 0 ++ tab.getD (32 * k / 8 + 2 * l) 0).congr
    fun e he => ?_
  obtain ⟨l, i, b, hl, hi, hb', rfl⟩ : ∃ l i b, l < 2 ∧ i < 2 ∧ b < 2 ∧ e = 4 * l + 2 * i + b :=
    ⟨e / 4, e % 4 / 2, e % 2, by omega_using [he], by omega_using [], by omega_using [], by omega_using []⟩
  rw [show (4 * l + 2 * i + b) / 4 = l by omega_using [hi, hb'], show (4 * l + 2 * i + b) % 4 = 2 * i + b by omega_using [hi, hb'],
    show 32 * k / 8 = 4 * k by omega_using [], tab_get hk (by omega_using [hl]), tab_get hk (by omega_using [hl])]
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

theorem load_ok {s : State} {p : Addr} {d : XReg} {m : MemOp} {j : Nat} (hj : j < 32) (hm : s.ea m = coeffAddr p (8 * j))
    (hw : pR p ∈ s.rd ++ s.wr) : WP isa (.block [.vmovdquLoad .l256 d m]) s fun s' => DUpd s s' d fun e => coeffAt s.mem p (8 * j + e) := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.load256, hm]
    rw [ifp (f_in32 hw (by omega_using [hj]))]; rfl, WP.block_nil ?_⟩
  refine (DUpd.setV s d fun l => if l = 0 then (s.mem.readW (coeffAddr p (8 * j)) 256).extractLsb' 0 128
    else (s.mem.readW (coeffAddr p (8 * j)) 256).extractLsb' 128 128).congr fun e he => ?_
  rw [dword_load256 _ _ (by omega_using [he]) (mod4_lt e), show 16 * (e / 4) + 4 * (e % 4) = 4 * e by omega_using [], coeffAddr_add]
  rfl

theorem store_ok {s : State} {p : Addr} {r : XReg} {m : MemOp} {j : Nat} (hj : j < 32) (hm : s.ea m = coeffAddr p (8 * j))
    (hw : pR p ∈ s.wr) : WP isa (.block [.vmovdquStore .l256 m r]) s fun s' => Keep [] s s' ∧ s'.syms = s.syms ∧
      (∀ r e, s'.zdword r e = s.zdword r e) ∧ Frame [pR p] s.mem s'.mem ∧
      ∀ i < 256, coeffAt s'.mem p i = if i / 8 = j then s.zdword r (i % 8) else coeffAt s.mem p i := by
  refine WP.block_cons_iff.mpr ⟨s.setMem (s.mem.writeW (coeffAddr p (8 * j)) (s.ymm r)), by
    simp only [exec, State.store256_eq, hm]
    rw [ifp (f_in32 hw (by omega_using [hj]))], WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, fun r e => ?_, ?_, fun i hi => ?_⟩⟩
  · rw [State.zdword, State.setMem_zlane]; rfl
  · exact (Frame.refl [pR p] s.mem).writeW (w := 256) (List.mem_singleton_self _) (s.ymm r) (pR_contains32 p (by omega_using [hj]))
  · refine (coeffAt_write256 s.mem p (by omega_using [hj]) _ hi).trans ?_
    by_cases h : i / 8 = j
    · rw [ifp (by omega_using [h]), ifp h, zd_lane _ _ (by omega_using []), ← VG.X86_64.extract_ymm s r (by omega_using []) (by omega_using []),
        show 8 * (16 * (i % 8 / 4) + 4 * (i % 8 % 4)) = 32 * (i - 8 * j) by omega_using [h]]
    · rw [ifn (by omega_using [h]), ifn h]

/-! ## The relation -/

theorem reg_set {σ : St} (h : σ.regs.length = 16) (d r : XReg) (v : Y) : (σ.set d v).reg r = if r = d then v else σ.reg r := by
  simp only [St.reg, St.set, List.getD_eq_getElem?_getD]
  by_cases hr : r = d
  · subst hr; rw [List.getElem?_set_self (by rw [h]; exact xi_lt r), ifp rfl]; rfl
  · rw [List.getElem?_set_ne fun e => hr (xi_inj.mp e).symm, ifn hr]

/-- The terms `σ` hold of `s`, from a state `s₀` with the polynomial at `p`. -/
structure Rel (ev : Ev) (p : Addr) (s₀ : State) (σ : St) (s : State) : Prop where
  reg : ∀ r, ∀ e < 8, Hd ev ((σ.reg r).get e) (s.zdword r e)
  mem : ∀ j < 32, ∀ e < 8, Hd ev (Y.get (σ.mem.getD j []) e) (coeffAt s.mem p (8 * j + e))
  q : ∀ e < 8, s.zdword .xmm15 e = 8380417#32
  len : σ.regs.length = 16
  lenm : σ.mem.length = 32
  dx : s.gpr .rdx = coeffAddr p (8 * σ.px)
  r8 : s.gpr .r8 = BitVec.ofNat 64 (32 * σ.pz)
  keep : Keep [.rax, .rcx, .rdx, .r8] s₀ s
  syms : s.syms = s₀.syms
  frame : Frame [pR p] s₀.mem s.mem

/-- What holds of `s₀`. -/
structure Ctx (p : Addr) (s₀ : State) : Prop where
  di : s₀.gpr .rdi = p
  r9 : s₀.gpr .r9 = s₀.syms tbl
  wr : pR p ∈ s₀.wr

section
variable {ev : Ev} {p : Addr} {s₀ : State} {σ : St} {s s' : State}

/-- Registers `ds` that change. -/
theorem Rel.same (h : Rel ev p s₀ σ s) {ds : List XReg} {rg : List Y} (hs : Same ds s s') (hd : .xmm15 ∉ ds)
    (hl : rg.length = 16) (hv : ∀ r, ∀ e < 8, Hd ev ((St.reg { σ with regs := rg } r).get e) (s'.zdword r e)) :
    Rel ev p s₀ { σ with regs := rg } s' where
  reg := hv
  mem j hj e he := by rw [hs.mem]; exact h.mem j hj e he
  q e he := by rw [hs.other _ hd e he]; exact h.q e he
  len := hl
  lenm := h.lenm
  dx := by rw [hs.gpr]; exact h.dx
  r8 := by rw [hs.gpr]; exact h.r8
  keep := ⟨fun r hr => by rw [hs.gpr]; exact h.keep.1 r hr, hs.rd.trans h.keep.2.1, hs.wr.trans h.keep.2.2⟩
  syms := hs.syms.trans h.syms
  frame := by rw [hs.mem]; exact h.frame

/-- A register that becomes `v`. -/
theorem Rel.set1 (h : Rel ev p s₀ σ s) {d : XReg} {v : Y} (hs : Same [d] s s') (hd : d ≠ .xmm15)
    (hv : ∀ e < 8, Hd ev (v.get e) (s'.zdword d e)) : Rel ev p s₀ (σ.set d v) s' :=
  h.same hs (by simpa using hd.symm) (by rw [List.length_set]; exact h.len) fun r e he => by
    change Hd ev (((σ.set d v).reg r).get e) _
    rw [reg_set h.len]
    split
    · rename_i hr; subst hr; exact hv e he
    · rename_i hr; rw [hs.other r (by simpa using hr) e he]; exact h.reg r e he

/-- `set1`, and `xmm2` is forgotten. -/
theorem Rel.set2 (h : Rel ev p s₀ σ s) {d : XReg} {v : Y} (hs : Same [d, .xmm2] s s') (hd : d ≠ .xmm15)
    (hv : ∀ e < 8, Hd ev (v.get e) (s'.zdword d e)) : Rel ev p s₀ ((σ.set .xmm2 []).set d v) s' := by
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
    (hv : ∀ e < 8, Hd ev (v.get e) (s'.zdword d e)) : Rel ev p s₀ (((σ.set .xmm2 []).set .xmm4 []).set d v) s' := by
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

/-- A general register but `rdx` and `r8`, or one of these. -/
theorem Rel.one (h : Rel ev p s₀ σ s) {r : Reg} {v : BitVec 64} (o : One r v s s') (hr : r ∈ [Reg.rax, .rcx, .rdx, .r8]) {px pz : Nat}
    (hdx : s'.gpr .rdx = coeffAddr p (8 * px)) (hr8 : s'.gpr .r8 = BitVec.ofNat 64 (32 * pz)) :
    Rel ev p s₀ { σ with px := px, pz := pz } s' where
  reg r e he := by rw [o.zd]; exact h.reg r e he
  mem j hj e he := by rw [o.mem]; exact h.mem j hj e he
  q e he := by rw [o.zd]; exact h.q e he
  len := h.len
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

theorem fwdBy_ok (s : State) (r : Reg) {k : Nat} (hk : k < 67108864) :
    WP isa (.block [fwdBy r k]) s (One r (s.gpr r + BitVec.ofNat 64 (32 * k)) s) := by
  rw [← sx_ofNat (n := 32 * k) (by omega_using [hk])]
  simp only [fwdBy]
  vrund
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem back_ok (s : State) {k : Nat} (hk : k < 67108864) :
    WP isa (.block [back k]) s (One .r8 (s.gpr .r8 - BitVec.ofNat 64 (32 * k)) s) := by
  rw [← sx_ofNat (n := 32 * k) (by omega_using [hk])]
  simp only [back]
  vrund
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem at_row_ok (s : State) {k : Nat} (hk : k < 67108864) : WP isa (.block [at_row k]) s (One .r8 (BitVec.ofNat 64 (32 * k)) s) := by
  have h : (BitVec.ofNat 32 (32 * k)).setWidth 64 = BitVec.ofNat 64 (32 * k) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hk]
  rw [← h]
  exact WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

theorem first_ok (s : State) : WP isa (.block [first]) s (One .rdx (s.gpr .rdi) s) :=
  WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

/-! ## Steps -/

theorem isQ11_get : ∀ {n : Nat} {a : Y}, isQ11 n a = true → ∀ e < n, a.get e = .c .q11
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, .c .q11 :: _, _, 0, _ => rfl
  | n + 1, .c .q11 :: _, h, e + 1, he => isQ11_get (n := n) h e (Nat.lt_of_succ_lt_succ he)

theorem isM23_get : ∀ {n : Nat} {a : Y}, isM23 n a = true → ∀ e < n, a.get e = .c .m23
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, .c .m23 :: _, _, 0, _ => rfl
  | n + 1, .c .m23 :: _, h, e + 1, he => isM23_get (n := n) h e (Nat.lt_of_succ_lt_succ he)

theorem idx_length (o : Mv) : o.idx.length = 8 := by cases o <;> rfl

theorem mv_get {ev : Ev} {s : State} {a b : XReg} {A B : Y} (ha : ∀ e < 8, Hd ev (A.get e) (s.zdword a e))
    (hb : ∀ e < 8, Hd ev (B.get e) (s.zdword b e)) (o : Mv) {e : Nat} (he : e < 8) :
    Hd ev (Y.get (o.idx.map (pick A B)) e) (dword (o.lane (s.lane a) (s.lane b) (e / 4)) (e % 4)) := by
  have hg : Y.get (o.idx.map (pick A B)) e = pick A B (o.idx.getD e 16) := by
    have : e < o.idx.length := by rw [idx_length]; exact he
    simp [Y.get, List.getD_eq_getElem?_getD, this]
  rw [hg, pick]
  have hv := mv_val o (s.lane a) (s.lane b) he
  generalize o.idx.getD e 16 = i at hv ⊢
  simp only [cond_eq_ite, Nat.blt_eq]
  split
  · rename_i h; rw [hv (by omega_using [h]), ifp h, ← zd_lane _ _ h]; exact ha i h
  · split
    · rename_i h h'
      rw [hv h', ifn h, show i % 4 = (i - 8) % 4 by omega_using [h], ← zd_lane _ _ (by omega_using [h'])]; exact hb _ (by omega_using [h'])
    · exact Hd.junk

/-- What a step leaves. -/
def Post (ev : Ev) (p : Addr) (s₀ : State) (σ : St) (s s' : State) : Prop :=
  Rel ev p s₀ σ s' ∧ s'.gpr .rcx = s.gpr .rcx ∧ s'.gpr .rax = s.gpr .rax

theorem step_ok {R : Rules} {ev : Ev} (hR : R.Ok ev) (hr : ∀ a, R.red a ≠ .junk → redY (ev a) = redZ (ev a)) {p : Addr} {s₀ : State} (hc : Ctx p s₀) {σ σ' : St} {s : State} {i : M}
    (hi : i.ok = true) (h : σ.step R i = some σ') (hs : Rel ev p s₀ σ s) :
    WP isa (.block i.code) s (Post ev p s₀ σ' s) := by
  cases i with
  | ld d k =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (load_ok (p := p) hk (by rw [ea_atD, hs.dx, show 32 * k = 4 * (8 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add])
      (List.mem_append_right _ (by rw [hs.keep.2.2]; exact hc.wr))) fun s' u => ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => ?_, by rw [u.gpr], by rw [u.gpr]⟩
    rw [u.val e he]; exact hs.mem _ hk e he
  | st k r =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (store_ok (p := p) hk (by rw [ea_atD, hs.dx, show 32 * k = 4 * (8 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add])
      (by rw [hs.keep.2.2]; exact hc.wr)) fun s' ⟨ku, sy, hz, hf, hm⟩ => ⟨?_, ku.gpr (by simp), ku.gpr (by simp)⟩
    exact {
      reg := fun r e he => by rw [hz]; exact hs.reg r e he
      mem := fun j hj e he => by
        rw [hm _ (by omega_using [hj, he]), show (8 * j + e) / 8 = j by omega_using [he], show (8 * j + e) % 8 = e by omega_using [he],
          List.getD_eq_getElem?_getD]
        split
        · rename_i h; subst h
          rw [List.getElem?_set_self (by rw [hs.lenm]; exact hj)]; exact hs.reg r e he
        · rename_i h
          rw [List.getElem?_set_ne (Ne.symm h), ← List.getD_eq_getElem?_getD]; exact hs.mem j hj e he
      q := fun e he => by rw [hz]; exact hs.q e he
      len := hs.len
      lenm := by simp only [List.length_set, hs.lenm]
      dx := by rw [ku.gpr (by simp)]; exact hs.dx
      r8 := by rw [ku.gpr (by simp)]; exact hs.r8
      keep := (hs.keep.trans ku).mono (by simp)
      syms := sy.trans hs.syms
      frame := hs.frame.trans hf }
  | mv o d a b =>
    obtain rfl := Option.some.inj h
    exact wp_vop (upd_mv o s d a b) fun s' u => WP.block_nil ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]; exact mv_get (hs.reg a) (hs.reg b) o he, by rw [u.gpr], by rw [u.gpr]⟩
  | add d a b =>
    obtain rfl := Option.some.inj h
    exact wp_vop (upd_addd s d a b) fun s' u => WP.block_nil ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]
      rcases get_zipWith R.add (σ.reg a) (σ.reg b) e with h | h <;> rw [h]
      · exact Hd.junk
      · intro hj
        obtain ⟨h1, h2, h3⟩ := hR.add _ _ hj
        rw [h3, hs.reg a e he h1, hs.reg b e he h2], by rw [u.gpr], by rw [u.gpr]⟩
  | sub d a b =>
    obtain rfl := Option.some.inj h
    exact wp_vop (upd_subd s d a b) fun s' u => WP.block_nil ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by
      rw [u.val e he]
      rcases get_zipWith R.sub (σ.reg a) (σ.reg b) e with h | h <;> rw [h]
      · exact Hd.junk
      · intro hj
        obtain ⟨h1, h2, h3⟩ := hR.sub _ _ hj
        rw [h3, hs.reg a e he h1, hs.reg b e he h2], by rw [u.gpr], by rw [u.gpr]⟩
  | mul x z n0 n1 =>
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne] at hi
    obtain ⟨⟨⟨ix, iz⟩, i0⟩, i1⟩ := hi
    refine WP.mono (mul_ok ix iz i0 i1 hs.q) fun s' ⟨u, hv⟩ => ⟨hs.set3 u (fun h => ix (by rw [h]; simp)) fun e he => ?_,
      by rw [u.gpr], by rw [u.gpr]⟩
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
      rw [hv e he, en, ez, hz, hR.c, h2, hs.reg x e he h1]
      rfl
  | red x =>
    simp only [St.step, cond_eq_ite, Bool.and_eq_true] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hi
    refine WP.mono (red_ok hi hs.q (fun e he => ?_) fun e he => ?_) fun s' ⟨u, hv⟩ => ⟨hs.set2 u (fun h => hi (by rw [h]; simp)) fun e he => ?_,
      by rw [u.gpr], by rw [u.gpr]⟩
    · have h := isQ11_get hk.1 e he
      rw [hs.reg _ e he (by rw [h]; simp), h, hR.c]; rfl
    · have h := isM23_get hk.2 e he
      rw [hs.reg _ e he (by rw [h]; simp), h, hR.c]; rfl
    · rw [hv e he]
      rcases get_map R.red (σ.reg x) e with h | h <;> rw [h]
      · exact Hd.junk
      · intro hj
        obtain ⟨h1, h2⟩ := hR.red _ hj
        rw [h2, hs.reg x e he h1, hr _ hj]
  | cadd x =>
    obtain rfl := Option.some.inj h
    simp only [M.ok, Bool.and_eq_true, bne_iff_ne] at hi
    refine WP.mono (cadd_ok hi.1 hi.2 hs.q) fun s' ⟨u, hv⟩ => ⟨hs.set2 u hi.2 fun e he => ?_, by rw [u.gpr], by rw [u.gpr]⟩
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
    refine WP.mono (tbl_ok hk (by rw [hs.keep.gpr (by simp), hc.r9, hs.syms]) (Offset.add_sub_cancel_left _ _))
      fun s' u => ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by rw [u.val e he]; exact row_get hR.c _ _,
        by rw [u.gpr], by rw [u.gpr]⟩
  | row8 d k =>
    simp only [St.step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (tbl_ok hk (by rw [hs.keep.gpr (by simp), hc.r9, hs.syms]) (by
        simp only [State.ea, hs.r8]
        rw [BitVec.add_assoc, Offset.add_sub_cancel_left, BitVec.mul_one, Nat.mul_add, BitVec.ofNat_add]
        rfl))
      fun s' u => ⟨hs.set1 u.same (by simpa [M.ok] using hi) fun e he => by rw [u.val e he]; exact row_get hR.c _ _,
        by rw [u.gpr], by rw [u.gpr]⟩
  | first =>
    obtain rfl := Option.some.inj h
    refine WP.mono (first_ok s) fun s' o => ⟨hs.one o (by simp) (pz := σ.pz) ?_ (by rw [o.keep.gpr (by simp)]; exact hs.r8),
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    rw [o.val, hs.keep.gpr (by simp), hc.di, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero]
  | at_ k =>
    obtain rfl := Option.some.inj h
    exact WP.mono (at_row_ok s (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (px := σ.px) (by rw [o.keep.gpr (by simp)]; exact hs.dx) o.val,
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
  | dx k =>
    obtain rfl := Option.some.inj h
    refine WP.mono (fwdBy_ok s .rdx (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (pz := σ.pz) ?_ (by rw [o.keep.gpr (by simp)]; exact hs.r8),
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    rw [o.val, hs.dx, show 32 * k = 4 * (8 * k) by omega_using [], coeffAddr_add, ← Nat.mul_add]
  | r8 k =>
    obtain rfl := Option.some.inj h
    refine WP.mono (fwdBy_ok s .r8 (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (px := σ.px) (by rw [o.keep.gpr (by simp)]; exact hs.dx) ?_,
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    rw [o.val, hs.r8, ← BitVec.ofNat_add, ← Nat.mul_add]
  | r8s k =>
    simp only [St.step, cond_eq_ite, Nat.ble_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (back_ok s (Nat.blt_eq.mp hi)) fun s' o => ⟨hs.one o (by simp) (px := σ.px) (by rw [o.keep.gpr (by simp)]; exact hs.dx) ?_,
      o.keep.gpr (by simp), o.keep.gpr (by simp)⟩
    rw [o.val, hs.r8]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    rw [hj, Nat.add_sub_cancel_left, Nat.mul_add, BitVec.ofNat_add, Offset.add_sub_cancel_left]

/-! ## Programs -/

section
variable {R : Rules} {ev : Ev} (hR : R.Ok ev) (hr : ∀ a, R.red a ≠ .junk → redY (ev a) = redZ (ev a)) {p : Addr} {s₀ : State} (hc : Ctx p s₀)
include hR hr hc

theorem run_ok : ∀ {l : List M} {σ σ' : St} {s : State}, l.all M.ok = true → σ.run R l = some σ' → Rel ev p s₀ σ s →
    WP isa (.block (l.flatMap M.code)) s (Post ev p s₀ σ' s)
  | [], _, _, _, _, h, hs => by cases h; exact WP.block_nil ⟨hs, rfl, rfl⟩
  | i :: l, σ, σ', s, ho, h, hs => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [List.flatMap_cons, WP.block_append_iff]
    exact WP.mono (step_ok hR hr hc ho.1 h1 hs) fun s1 ⟨hs1, c1, a1⟩ => WP.mono (run_ok ho.2 h2 hs1) fun s2 ⟨hs2, c2, a2⟩ =>
      ⟨hs2, c2.trans c1, a2.trans a1⟩

omit hR hr hc in
/-- A register that only counts. -/
theorem Rel.cnt {σ : St} {s s' : State} (h : Rel ev p s₀ σ s) {r : Reg} {v : BitVec 64} (hr : r ∈ [Reg.rax, .rcx]) (o : One r v s s') :
    Rel ev p s₀ σ s' := by
  obtain ⟨h1, h2, h3⟩ : r ∈ [Reg.rax, .rcx, .rdx, .r8] ∧ Reg.rdx ∉ [r] ∧ Reg.r8 ∉ [r] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide
  exact h.one o h1 (px := σ.px) (pz := σ.pz) (by rw [o.keep.gpr h2]; exact h.dx) (by rw [o.keep.gpr h3]; exact h.r8)

omit hR hr hc in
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
  | .blk l, _, _, _, ho, h, hs => WP.mono (run_ok hR hr hc ho h hs) fun _ ⟨a, _, b⟩ => ⟨a, fun _ => b⟩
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
    exact WP.mono (run_ok hR hr hc ho.2 h1 hs1) fun s2 ⟨hs2, c2, a2⟩ => WP.mono (zdec_ok s2 .rcx) fun s3 ⟨o, z⟩ =>
      ⟨⟨hs2.cnt (by simp) o, by rw [o.keep.gpr (by simp), a2, g1]⟩, by rw [o.val, c2], by rw [z, c2]⟩
  | .rax n c, σ, σ', s, ho, h, hs => by
    simp only [P.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ho
    obtain ⟨⟨n1, n2⟩, o1, o2⟩ := ho
    refine WP.mono (loop_ok (cnt := .rax) (G := fun _ => True) n1 n2 (by simp)
      (fun σ1 σ2 s1 h1 hs1 _ => ?_) h hs fun s' o => trivial) fun s' ⟨a, _⟩ => ⟨a, fun h => absurd h (by simp [P.noRax])⟩
    exact WP.seq (WP.mono (prog_ok o1 h1 hs1) fun s2 ⟨hs2, a2⟩ => WP.mono (zdec_ok s2 .rax) fun s3 ⟨o, z⟩ =>
      ⟨⟨hs2.cnt (by simp) o, trivial⟩, by rw [o.val, a2 o2], by rw [z, a2 o2]⟩)

end

/-! ## The functions run -/

kernel_fn P.run fwdR, P.run invR

theorem fwd_run : outOk (fwd.run fwdR (init 3)) = true := by lit_decide
theorem inv_run : outOk (inv.run invR (init 96)) = true := by lit_decide

theorem fwd_fn : fwd.fn 3 = Shoup.ntt := by kernel_rfl
theorem inv_fn : inv.fn 96 = Shoup.nttInv := by kernel_rfl

/-! ## The functions -/

theorem fin_ok {Q R : State → Prop} (h : ∀ s, Q s → WP isa (.block yepi) s R) :
    ∀ {c : P} {s : State}, WP isa c.code s Q → WP isa c.fin s R
  | .blk _, _, hc | .rcx _ _, _, hc | .rax _ _, _, hc => WP.seq (WP.mono hc h)
  | .seq _ _, _, hc => WP.seq (WP.mono (WP.seq_iff.mp hc) fun _ hd => fin_ok h hd)

theorem init_mem {k j e : Nat} (hj : j < 32) (he : e < 8) : Y.get ((init k).mem.getD j []) e = .v 0 (8 * j + e) := by
  simp [init, Y.get, hj, he]

/-- The prologue, from `s`. -/
theorem pro_ok {ev : Ev} {s : State} {p : Addr} (hdi : s.gpr .rdi = p) (hw : pR p ∈ s.wr)
    (hF : ∀ i < 256, coeffAt s.mem p i = ev (.v 0 i)) {k : Nat} (hk : k < 67108864) :
    WP isa (.block (pro k)) s fun s' => Ctx p s' ∧ Rel ev p s' (init k) s' ∧ s'.mem = s.mem := by
  refine WP.block_cons_iff.mpr ⟨s.setReg .r9 (s.syms tbl), by simp only [exec], ?_⟩
  have h9 : (s.setReg .r9 (s.syms tbl)).gpr .r9 = (s.setReg .r9 (s.syms tbl)).syms tbl := by rw [RegUpd.gpr_setReg, ifp rfl]; rfl
  have k1 : Keep [.r9] s (s.setReg .r9 (s.syms tbl)) :=
    ⟨fun r hr => by simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl⟩
  have m1 : (s.setReg .r9 (s.syms tbl)).mem = s.mem := rfl
  generalize s.setReg .r9 (s.syms tbl) = s1 at h9 k1 m1 ⊢
  refine (WP.block_append_iff (M := isa) (l₁ := ([row .xmm15 0] : List Instr)) (l₂ := ([first, at_row k] : List Instr))).mpr ?_
  refine WP.mono (tbl_ok (k := 0) (by decide) h9 (Offset.add_sub_cancel_left _ _)) fun s2 u2 => ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([first] : List Instr)) (l₂ := ([at_row k] : List Instr))).mpr ?_
  refine WP.mono (first_ok s2) fun s4 o4 => WP.mono (at_row_ok s4 hk) fun s5 o5 => ?_
  have g3 : ∀ r, r ≠ .r9 → s2.gpr r = s.gpr r := fun r hr => by rw [u2.gpr, k1.gpr (by simpa using hr)]
  have hm : s5.mem = s.mem := by rw [o5.mem, o4.mem, u2.mem, m1]
  refine ⟨⟨by rw [o5.keep.gpr (by decide), o4.keep.gpr (by decide), g3 _ (by decide), hdi],
    by rw [o5.keep.gpr (by decide), o4.keep.gpr (by decide), u2.gpr, o5.syms, o4.syms, u2.syms, h9],
    by rw [o5.keep.2.2, o4.keep.2.2, u2.wr, k1.2.2]; exact hw⟩, ?_, hm⟩
  refine ⟨fun r e he => ?_, fun j hj e he => ?_, fun e he => ?_, rfl, rfl, ?_, o5.val, Keep.refl _ _, rfl, Frame.refl _ _⟩
  · rw [show Y.get (St.reg (init k) r) e = .junk by cases r <;> rfl]; exact Hd.junk
  · rw [init_mem hj he, hm]; exact fun _ => hF _ (by omega_using [hj, he])
  · rw [o5.zd, o4.zd, u2.val e he]
    revert e; decide
  · rw [o5.keep.gpr (by decide), o4.val, g3 _ (by decide), hdi, init, coeffAddr, Nat.mul_zero, Nat.mul_zero, BitVec.add_zero]

/-- A transform's code, on the coefficients `ev (.v 0 i)` at `p`. -/
theorem body_ok {R : Rules} {ev : Ev} (hR : R.Ok ev) (hr : ∀ a, R.red a ≠ .junk → redY (ev a) = redZ (ev a)) {l : List M} {d : P} (ho : (P.seq (.blk l) d).ok = true) {k : Nat} (hk : k < 67108864)
    (ho' : outOk ((P.seq (.blk l) d).run R (init k)) = true) {p : Addr} {s : State} (hdi : s.gpr .rdi = p) (hw : pR p ∈ s.wr)
    (hF : ∀ i < 256, coeffAt s.mem p i = ev (.v 0 i)) :
    WP isa ((P.seq (.blk l) d).fn k) s fun s' => (∀ i < 256, coeffAt s'.mem p i = ev (.o i)) ∧ Frame [pR p] s.mem s'.mem := by
  obtain ⟨σ, hσ, hO⟩ : ∃ σ, (P.seq (.blk l) d).run R (init k) = some σ ∧ outOk (some σ) = true := by
    cases h : (P.seq (.blk l) d).run R (init k) with
    | none => rw [h] at ho'; exact absurd ho' (by decide)
    | some σ => exact ⟨σ, rfl, by rw [← h]; exact ho'⟩
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (pro_ok hdi hw hF hk) fun s1 ⟨hc, h1, m1⟩ => ?_))
  refine WP.mono (WP.seq_iff.mp (prog_ok hR hr hc ho hσ h1)) fun s2 h2 => fin_ok (fun s3 ⟨h3, _⟩ => ?_) h2
  refine WP.mono (Q := fun (u' : State) => u'.mem = s3.mem) (by simp only [yepi]; vrund; rfl) fun u' hm => ?_
  rw [hm]
  refine ⟨fun i hi => ?_, by rw [← m1]; exact h3.frame⟩
  have h := isOut_get (List.all_eq_true.mp hO (i / 8) (by rw [List.mem_range]; omega_using [hi])) (i % 8) (by omega_using [])
  have h' := h3.mem (i / 8) (by omega_using [hi]) (i % 8) (by omega_using []) (by rw [h]; simp)
  rw [h, Nat.div_add_mod] at h'
  exact h'

theorem ntt_correct (s : State) (hs : (inPlaceK Spec.MlDsa.ntt).pre s) :
    ∃ t s', Exec isa Shoup.ntt s t s' ∧ abiPreserved s s' ∧ (inPlaceK Spec.MlDsa.ntt).post s s' :=
  correct_of s hs (by decide +kernel) (by decide +kernel) fun f p s hdi hw hF => by
    rw [← fwd_fn]
    have hb : ∀ i < 256, Below 11 (fl (lift f) 8)[i]! := fun i hi => by
      obtain ⟨h1, -⟩ := fl_rel f i hi
      exact ⟨by omega_using [h1.1], by omega_using [h1.2]⟩
    refine WP.mono (body_ok (fwd_ok (lift f)) (fun a h => ?_) (by decide +kernel) (by decide) fwd_run hdi hw hF)
      fun s' ⟨h, hf⟩ => ⟨fun i hi => by rw [h i hi, fwdE, redZ_ok (hb i hi), (fl_rel f i hi).2], hf⟩
    simp only [fwdR] at h
    split at h <;> [skip; exact absurd rfl h]
    rename_i i
    by_cases hi : i < 256
    · exact redY_ok (hb i hi)
    · rw [fwdE, getElem!_neg (fl (lift f) 8) i hi]; decide

theorem inv_correct (s : State) (hs : (inPlaceK Proof.MlDsa.montgomeryNttInv).pre s) :
    ∃ t s', Exec isa Shoup.nttInv s t s' ∧ abiPreserved s s' ∧ (inPlaceK Proof.MlDsa.montgomeryNttInv).post s s' :=
  correct_of s hs (by decide +kernel) (by decide +kernel) fun f p s hdi hw hF => by
    rw [← inv_fn]
    refine WP.mono (body_ok (inv_ok (lift f)) (fun _ h => absurd rfl h) (by decide +kernel) (by decide) inv_run hdi hw hF)
      fun s' ⟨h, hf⟩ => ⟨fun i hi => ?_, hf⟩
    rw [h i hi, invE, lastW_ok f hi]

theorem ntt_ct : ConstantTime isa (inPlaceK Spec.MlDsa.ntt).pre (inPlaceK Spec.MlDsa.ntt).pub Shoup.ntt :=
  VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]) inPlace_agree (by taint_decide)

theorem inv_ct : ConstantTime isa (inPlaceK Proof.MlDsa.montgomeryNttInv).pre (inPlaceK Proof.MlDsa.montgomeryNttInv).pub Shoup.nttInv :=
  VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]) inPlace_agree (by taint_decide)

theorem ntt_verified : Verified X86_64.target Shoup.ntt (Proof.MlDsa.nttContract X86_64.abi) :=
  Verified.of_correct ntt_correct ntt_ct (by
    mldsa_implies [Proof.MlDsa.nttContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, inPlaceK,
      X86_64.abi, X86_64.argRegs] [inPlaceSat] using inPlaceSat)

theorem inv_verified : Verified X86_64.target Shoup.nttInv (Proof.MlDsa.montgomeryNttInvContract X86_64.abi) :=
  Verified.of_correct inv_correct inv_ct (by
    mldsa_implies [Proof.MlDsa.montgomeryNttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, inPlaceK,
      X86_64.abi, X86_64.argRegs] [inPlaceSat] using inPlaceSat)

end VG.Proof.MlDsa.X86_64.Arith.Shoup
