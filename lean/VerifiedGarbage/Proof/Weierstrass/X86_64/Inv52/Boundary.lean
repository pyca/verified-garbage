module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side2
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx512

/-!
# The P-384 IFMA inversion on x86-64: the end of a pass

After the second group's steps (`B = rbx`, `c = r8`), the boundary rounds
`v2`, `r2` out of `A`, `B`, finds `u2`, `q2` from them, multiplies the two
groups' matrices, stores the product for the next update, sets the signs'
masks, finds the low words of the next `f` and `g` from the lanes' low limbs
and splits them into the next pass's `A`, `B`, `f_0`, `g_0`, `f_h`, `g_h`
(`boundary_ok`). It runs in thirteen chunks, each from one stage of `Bd` to
the next.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-- `sext32(x)`. -/
def sxW (x : BitVec 64) : BitVec 64 := (x <<< 32).sshiftRight 32

/-- The low and high words of the unsigned product. -/
def mlo (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat)
def mhi (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

/-- `(p F + q G) >> 52 mod 2^64` from limbs 0–2 of `F` and `G`, as `lowWord` finds it. -/
def lowW (p q x0f x0g x1f x1g x2f x2g : BitVec 64) : BitVec 64 :=
  let h := mhi x0f p - (p.sshiftRight 63 &&& x0f) + mhi x0g q +
    (BitVec.ofBool (decide (2 ^ 64 ≤ (mlo x0f p).toNat + (mlo x0g q).toNat))).setWidth 64 -
    (q.sshiftRight 63 &&& x0g)
  ((h <<< 12) ||| ((mlo x0f p + mlo x0g q) >>> 52)) + x1f * p + x1g * q + ((x2f * p + x2g * q) <<< 52)

/-- The signs' mask `s(a) · 5 + s(b) · 10`, as `signMask` finds it. -/
def smW (a b : BitVec 64) : BitVec 64 :=
  (a >>> 63 + (a >>> 63) * 4#64) + ((b >>> 63 + (b >>> 63) * 4#64) + (b >>> 63 + (b >>> 63) * 4#64))

/-- What the boundary starts from: `A`, `B` and the counter in registers, the rest in the frame. -/
structure BIn where
  A : BitVec 64
  B : BitVec 64
  c : BitVec 64
  g0b : BitVec 64
  fib : BitVec 64
  u1 : BitVec 64
  q1 : BitVec 64
  v1 : BitVec 64
  r1 : BitVec 64
  x0f : BitVec 64
  x0g : BitVec 64
  x1f : BitVec 64
  x1g : BitVec 64
  x2f : BitVec 64
  x2g : BitVec 64

namespace BIn
variable (I : BIn)
def v2 : BitVec 64 := (I.A + 8589934592).sshiftRight 34
def r2 : BitVec 64 := (I.B + 8589934592 * 2#64).sshiftRight 35
def u2 : BitVec 64 := sxW (pW I.v2 I.g0b I.A 0xffffffffffffffc0 19 * I.fib)
def q2 : BitVec 64 := sxW (pW I.r2 I.g0b I.B 0xffffffffffffff80 18 * I.fib)
def a1 : BitVec 64 := I.u2 * I.u1 + I.v2 * I.q1
def a2 : BitVec 64 := I.u2 * I.v1 + I.v2 * I.r1
def a3 : BitVec 64 := I.q2 * I.u1 + I.r2 * I.q1
def a4 : BitVec 64 := I.q2 * I.v1 + I.r2 * I.r1
def fl : BitVec 64 := lowW I.a1 I.a2 I.x0f I.x0g I.x1f I.x1g I.x2f I.x2g
def gl : BitVec 64 := lowW I.a3 I.a4 I.x0f I.x0g I.x1f I.x1g I.x2f I.x2g
end BIn

/-- The product's slots. -/
def NdOk (I : BIn) (sp : Addr) (m : Mem) : Prop :=
  sl m sp ND 64 = I.a1 ∧ sl m sp (ND + 8) 64 = I.a4 ∧ sl m sp (ND + 16) 64 = I.a1 ∧
    sl m sp (ND + 24) 64 = I.a4 ∧ sl m sp NC 64 = I.a2 ∧ sl m sp (NC + 8) 64 = I.a3 ∧
    sl m sp (NC + 16) 64 = I.a2 ∧ sl m sp (NC + 24) 64 = I.a3

/-- Where the boundary is after `i` chunks. -/
def Bd (I : BIn) (sp : Addr) (i : Nat) (s : State) : Prop :=
  FrameOk s ∧ s.gpr .rdi = sp ∧ sl s.mem sp K60 64 = (1 : BitVec 64) <<< (60 : Nat) ∧ s.gpr .r8 = I.c ∧ sl s.mem sp G0B 64 = I.g0b ∧
    sl s.mem sp FIB 64 = I.fib ∧ sl s.mem sp U1 64 = I.u1 ∧ sl s.mem sp Q1 64 = I.q1 ∧
    sl s.mem sp V1 64 = I.v1 ∧ sl s.mem sp R1 64 = I.r1 ∧ sl s.mem sp X0 64 = I.x0f ∧
    sl s.mem sp (X0 + 8) 64 = I.x0g ∧ sl s.mem sp X1 64 = I.x1f ∧ sl s.mem sp (X1 + 8) 64 = I.x1g ∧
    sl s.mem sp X2 64 = I.x2f ∧ sl s.mem sp (X2 + 8) 64 = I.x2g ∧
    match i with
    | 0 => s.gpr .r9 = I.A ∧ s.gpr .rbx = I.B
    | 1 => s.gpr .r9 = I.A ∧ s.gpr .rbx = I.B ∧ s.gpr .r13 = I.v2 ∧ s.gpr .r14 = I.r2 ∧
      sl s.mem sp CSAVE 64 = I.c
    | 2 => s.gpr .r9 = I.u2 ∧ s.gpr .rbx = I.B ∧ s.gpr .r13 = I.v2 ∧ s.gpr .r14 = I.r2 ∧
      sl s.mem sp CSAVE 64 = I.c
    | 3 => s.gpr .r9 = I.u2 ∧ s.gpr .rbx = I.q2 ∧ s.gpr .r13 = I.v2 ∧ s.gpr .r14 = I.r2 ∧
      sl s.mem sp CSAVE 64 = I.c
    | 4 => s.gpr .r9 = I.u2 ∧ s.gpr .rbx = I.q2 ∧ s.gpr .r13 = I.v2 ∧ s.gpr .r14 = I.r2 ∧
      s.gpr .r12 = I.a1 ∧ sl s.mem sp CSAVE 64 = I.c
    | 5 => s.gpr .rbx = I.q2 ∧ s.gpr .r14 = I.r2 ∧ s.gpr .r12 = I.a1 ∧ s.gpr .r15 = I.a2 ∧
      sl s.mem sp CSAVE 64 = I.c
    | 6 => s.gpr .rbx = I.q2 ∧ s.gpr .r14 = I.r2 ∧ s.gpr .r12 = I.a1 ∧ s.gpr .r15 = I.a2 ∧
      s.gpr .rcx = I.a3 ∧ sl s.mem sp CSAVE 64 = I.c
    | 7 => s.gpr .r12 = I.a1 ∧ s.gpr .r15 = I.a2 ∧ s.gpr .rcx = I.a3 ∧ s.gpr .rsi = I.a4 ∧
      sl s.mem sp CSAVE 64 = I.c
    | 8 => s.gpr .r12 = I.a1 ∧ s.gpr .r15 = I.a2 ∧ s.gpr .rcx = I.a3 ∧ s.gpr .rsi = I.a4 ∧
      sl s.mem sp CSAVE 64 = I.c ∧ NdOk I sp s.mem
    | 9 => s.gpr .r12 = I.a1 ∧ s.gpr .r15 = I.a2 ∧ s.gpr .rcx = I.a3 ∧ s.gpr .rsi = I.a4 ∧
      sl s.mem sp CSAVE 64 = I.c ∧ NdOk I sp s.mem ∧ s.kreg .k1 = kmovw (smW I.a1 I.a4)
    | 10 => s.gpr .r12 = I.a1 ∧ s.gpr .r15 = I.a2 ∧ s.gpr .rcx = I.a3 ∧ s.gpr .rsi = I.a4 ∧
      sl s.mem sp CSAVE 64 = I.c ∧ NdOk I sp s.mem ∧ s.kreg .k1 = kmovw (smW I.a1 I.a4) ∧
      s.kreg .k2 = kmovw (smW I.a2 I.a3)
    | 11 => s.gpr .r10 = I.fl ∧ s.gpr .rcx = I.a3 ∧ s.gpr .rsi = I.a4 ∧
      sl s.mem sp CSAVE 64 = I.c ∧ NdOk I sp s.mem ∧ s.kreg .k1 = kmovw (smW I.a1 I.a4) ∧
      s.kreg .k2 = kmovw (smW I.a2 I.a3)
    | 12 => s.gpr .r10 = I.fl ∧ s.gpr .rbx = I.gl ∧
      sl s.mem sp CSAVE 64 = I.c ∧ NdOk I sp s.mem ∧ s.kreg .k1 = kmovw (smW I.a1 I.a4) ∧
      s.kreg .k2 = kmovw (smW I.a2 I.a3)
    | _ => s.gpr .r9 = (I.fl <<< 38) >>> 32 ∧ s.gpr .r12 = I.fl &&& 0x3ffffff ∧
      s.gpr .rbx = ((I.gl <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat) ∧ s.gpr .r11 = I.c ∧
      s.gpr .r10 = 0 ∧ sl s.mem sp FH 64 = I.fl >>> 26 ∧ sl s.mem sp G0 64 = I.gl &&& 0x3ffffff ∧
      sl s.mem sp GH 64 = I.gl >>> 26 ∧ NdOk I sp s.mem ∧ s.kreg .k1 = kmovw (smW I.a1 I.a4) ∧
      s.kreg .k2 = kmovw (smW I.a2 I.a3)

/-- The registers a chunk may write. -/
def BRegs : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r9, .r10, .r12, .r13, .r14, .r15]

/-- What a chunk keeps: the vector registers, the masks but `k1` and `k2`, the regions, the
registers outside `BRegs`, the slots outside `[CSAVE, GH + 8)` and `[ND, NC + 32)`. -/
def BOut (s s' : State) : Prop :=
  s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi ∧ s'.ymmH = s.ymmH ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
    (∀ k, k ≠ .k1 → k ≠ .k2 → s'.kreg k = s.kreg k) ∧ GKeep BRegs s s' ∧
    ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ CSAVE ∨ GH + 8 ≤ o) →
      (o + n / 8 ≤ ND ∨ NC + 32 ≤ o) → sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n

theorem BOut.trans {s t u : State} (h : BOut s t) (h' : BOut t u) : BOut s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  have sp : t.gpr .rdi = s.gpr .rdi := a7 .rdi (by decide)
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    fun k h1 h2 => (b6 k h1 h2).trans (a6 k h1 h2), fun r hr => (b7 r hr).trans (a7 r hr),
    fun o n h1 h2 h3 h4 => ?_⟩
  rw [← a8 o n h1 h2 h3 h4, ← sp]; exact b8 o n h1 h2 h3 h4

theorem xmm_setK (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).xmm = s.xmm := rfl
theorem ymmHi_setK (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).ymmHi = s.ymmHi := rfl
theorem ymmH_setK (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).ymmH = s.ymmH := rfl

theorem kreg_setK (s : State) (k : KReg) (v : BitVec 64) :
    (s.setK k v).kreg = fun k' => if k' = k then v else s.kreg k' := rfl

/-- A read of an 8-byte slot after a store to another (`decide` proves the side conditions). -/
theorem sl_wd (m : Mem) (sp : Addr) (v : BitVec 64) (d e : Nat) (h : d + 8 ≤ e ∨ e + 8 ≤ d)
    (hd : d < 2 ^ 62) (he : e < 2 ^ 62) : sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp d 64 = sl m sp d 64 :=
  sl_write m sp v (by decide) (by omega) (by omega) (by omega)

/-- A store to a slot the boundary writes keeps the slots `BOut` keeps. -/
theorem sl_wb (m : Mem) (sp : Addr) (v : BitVec 64) {o n e : Nat} (h1 : n % 8 = 0) (h2 : o + n / 8 < 2 ^ 63)
    (h3 : o + n / 8 ≤ CSAVE ∨ GH + 8 ≤ o) (h4 : o + n / 8 ≤ ND ∨ NC + 32 ≤ o)
    (he : (CSAVE ≤ e ∧ e + 8 ≤ GH + 8) ∨ (ND ≤ e ∧ e + 8 ≤ NC + 32)) :
    sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp o n = sl m sp o n := by
  simp only [CSAVE, GH, ND, NC] at h3 h4 he
  exact sl_write m sp v h1 h2 (by omega) (by omega)

/-- The slots `BOut` keeps, after the stores of a chunk. -/
macro "bd_slots" : tactic =>
  `(tactic| (intro o n h1 h2 h3 h4
             simp (disch := decide) only [sl_wb _ _ _ h1 h2 h3 h4]))

/-- The bookkeeping after a chunk run by `irun`. -/
macro "bd_fin" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (set_option linter.unusedSimpArgs false in
    simp (config := { contextual := true }) (disch := decide) only [Bd, BOut, BRegs, GKeep, FrameOk,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, RegUpd.mem_setReg, RegUpd.mem_arithFlags,
      RegUpd.mem_setFlags, RegUpd.rd_setReg, RegUpd.rd_arithFlags, RegUpd.rd_setFlags, RegUpd.wr_setReg,
      RegUpd.wr_arithFlags, RegUpd.wr_setFlags, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags,
      RegUpd.ymmHi_setReg, RegUpd.ymmHi_arithFlags, RegUpd.ymmHi_setFlags, ymmH_setReg, ymmH_setFlags,
      ymmH_arithFlags, kreg_setReg, kreg_setFlags, kreg_arithFlags, gpr_setMem, mem_setMem, rd_setMem,
      wr_setMem, xmm_setMem, ymmHi_setMem, ymmH_setMem, kreg_setMem, State.setK_gpr, State.setK_mem,
      State.setK_rd, State.setK_wr, kreg_setK, xmm_setK, ymmHi_setK, ymmH_setK, reduceCtorEq, ↓reduceIte, true_and, and_true, and_self, ne_eq,
      List.mem_cons, List.not_mem_nil, or_false, not_or, implies_true, BitVec.mul_one, readW_sl, se64, se128,
      sl_write_self, sl_wd, $ls,*]))

/-! ## The chunks -/

def bd0 : List Instr :=
  [.store (fr CSAVE) .r8, .movImm64 .r12 0x200000000, .lea .r13 { base := .r9, index := some .r12 },
    .shift .sar .r13 34, .lea .r14 { base := .rbx, index := some .r12, scale := 2 }, .shift .sar .r14 35]
def bd1 : List Instr :=
  [.mov .r15 (.reg .r13), .mov .r10 (.mem (fr G0B)), .imul .r15 .r10, .alu .and .r9 (.imm (-64)),
    .shift .shl .r9 19, .alu .sub .r9 (.reg .r15), .mov .r10 (.mem (fr FIB)), .imul .r9 .r10,
    .shift .shl .r9 32, .shift .sar .r9 32]
def bd2 : List Instr :=
  [.mov .r15 (.reg .r14), .mov .r10 (.mem (fr G0B)), .imul .r15 .r10, .alu .and .rbx (.imm (-128)),
    .shift .shl .rbx 18, .alu .sub .rbx (.reg .r15), .mov .r10 (.mem (fr FIB)), .imul .rbx .r10,
    .shift .shl .rbx 32, .shift .sar .rbx 32]

theorem bd_ok0 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 0 s) :
    WP isa (.block bd0) s fun s' => Bd I sp 1 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hA, hB⟩ := h
  unfold FrameOk at hF
  subst hsp
  have w1 := fr_wr hF (o := CSAVE) (k := 8) (by decide)
  unfold bd0
  irun [ea_idx, store64_setMem, ea_fr, w1, gpr_setMem, wr_setMem]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hA, hB, BIn.v2, BIn.r2]
  all_goals bd_slots

def bd7 : List Instr :=
  [.store (fr ND) .r12, .store (fr (ND + 8)) .rsi, .store (fr (ND + 16)) .r12, .store (fr (ND + 24)) .rsi,
    .store (fr NC) .r15, .store (fr (NC + 8)) .rcx, .store (fr (NC + 16)) .r15, .store (fr (NC + 24)) .rcx]
def bd12 : List Instr :=
  [.mov .r9 (.reg .r10), .shift .shl .r9 38, .shift .shr .r9 32, .mov .r12 (.reg .r10),
    .alu32 .and .r12 (.imm 0x3ffffff), .shift .shr .r10 26, .store (fr FH) .r10,
    .mov32 .rax (.reg .rbx), .alu32 .and .rax (.imm 0x3ffffff), .store (fr G0) .rax,
    .mov .rax (.reg .rbx), .shift .shr .rax 26, .store (fr GH) .rax,
    .shift .shl .rbx 38, .shift .shr .rbx 31, .alu .or .rbx (.mem (fr K60)),
    .mov .r11 (.mem (fr CSAVE)), .alu32 .xor .r10 (.reg .r10)]

/-- The boundary's chunks. -/
def bdc : List (List Instr) :=
  [bd0, bd1, bd2, lin2 .r12 .r9 .r13 .r11 .r10 U1 Q1, lin2 .r15 .r9 .r13 .r11 .r10 V1 R1,
    lin2 .rcx .rbx .r14 .r11 .r10 U1 Q1, lin2 .rsi .rbx .r14 .r11 .r10 V1 R1, bd7,
    signMask .k1 .r12 .rsi, signMask .k2 .r15 .rcx, lowWord .r12 .r15 .r10 .r11, lowWord .rcx .rsi .rbx .r11,
    bd12]

theorem boundary_eq : boundary rot3 = bdc.flatten := by kernel_rfl

theorem mask26 (x : BitVec 64) : (x.setWidth 32).setWidth 64 &&& 67108863 = x &&& 67108863 := by
  have h := and32_zext' x 67108863
  rw [BitVec.setWidth_and] at h
  exact h

theorem zx32 (x : BitVec 32) : (x ^^^ x).setWidth 64 = 0 := by simp

theorem c26 : BitVec.setWidth 64 (0x3ffffff : BitVec 32) = 0x3ffffff := rfl

theorem bd_ok1 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 1 s) :
    WP isa (.block bd1) s fun s' => Bd I sp 2 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hA, hB, h13, h14, hc⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold bd1
  have r0 := fr_rw hF (o := G0B) (k := 8) (by decide)
  have r1 := fr_rw hF (o := FIB) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, r0, r1]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hA, hB, h13, h14, hc, BIn.u2, sxW, pW]

theorem bd_ok2 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 2 s) :
    WP isa (.block bd2) s fun s' => Bd I sp 3 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h9, hB, h13, h14, hc⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold bd2
  have r0 := fr_rw hF (o := G0B) (k := 8) (by decide)
  have r1 := fr_rw hF (o := FIB) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, r0, r1]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h9, hB, h13, h14, hc, BIn.q2, sxW, pW]

theorem bd_ok3 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 3 s) :
    WP isa (.block (lin2 .r12 .r9 .r13 .r11 .r10 U1 Q1)) s fun s' => Bd I sp 4 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h9, hB, h13, h14, hc⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold lin2
  have r0 := fr_rw hF (o := U1) (k := 8) (by decide)
  have r1 := fr_rw hF (o := Q1) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, r0, r1]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h9, hB, h13, h14, hc, BIn.a1]

theorem bd_ok4 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 4 s) :
    WP isa (.block (lin2 .r15 .r9 .r13 .r11 .r10 V1 R1)) s fun s' => Bd I sp 5 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h9, hB, h13, h14, h12, hc⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold lin2
  have r0 := fr_rw hF (o := V1) (k := 8) (by decide)
  have r1 := fr_rw hF (o := R1) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, r0, r1]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h9, hB, h13, h14, h12, hc, BIn.a2]

theorem bd_ok5 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 5 s) :
    WP isa (.block (lin2 .rcx .rbx .r14 .r11 .r10 U1 Q1)) s fun s' => Bd I sp 6 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hB, h14, h12, h15, hc⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold lin2
  have r0 := fr_rw hF (o := U1) (k := 8) (by decide)
  have r1 := fr_rw hF (o := Q1) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, r0, r1]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hB, h14, h12, h15, hc, BIn.a3]

theorem bd_ok6 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 6 s) :
    WP isa (.block (lin2 .rsi .rbx .r14 .r11 .r10 V1 R1)) s fun s' => Bd I sp 7 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hB, h14, h12, h15, hcx, hc⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold lin2
  have r0 := fr_rw hF (o := V1) (k := 8) (by decide)
  have r1 := fr_rw hF (o := R1) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, r0, r1]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hB, h14, h12, h15, hcx, hc, BIn.a4]

theorem bd_ok7 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 7 s) :
    WP isa (.block bd7) s fun s' => Bd I sp 8 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold bd7
  have w0 := fr_wr hF (o := ND) (k := 8) (by decide)
  have w1 := fr_wr hF (o := ND + 8) (k := 8) (by decide)
  have w2 := fr_wr hF (o := ND + 16) (k := 8) (by decide)
  have w3 := fr_wr hF (o := ND + 24) (k := 8) (by decide)
  have w4 := fr_wr hF (o := NC) (k := 8) (by decide)
  have w5 := fr_wr hF (o := NC + 8) (k := 8) (by decide)
  have w6 := fr_wr hF (o := NC + 16) (k := 8) (by decide)
  have w7 := fr_wr hF (o := NC + 24) (k := 8) (by decide)
  irun [store64_setMem, ea_fr, gpr_setMem, wr_setMem, w0, w1, w2, w3, w4, w5, w6, w7]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc, NdOk]
  all_goals bd_slots

theorem bd_ok8 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 8 s) :
    WP isa (.block (signMask .k1 .r12 .rsi)) s fun s' => Bd I sp 9 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc, hnd⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold signMask
  irun [ea_idx]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc, hnd, smW]

theorem bd_ok9 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 9 s) :
    WP isa (.block (signMask .k2 .r15 .rcx)) s fun s' => Bd I sp 10 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc, hnd, hk1⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold signMask
  irun [ea_idx]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc, hnd, hk1, smW]

theorem bd_ok10 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 10 s) :
    WP isa (.block (lowWord .r12 .r15 .r10 .r11)) s fun s' => Bd I sp 11 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc, hnd, hk1, hk2⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold lowWord
  have r0 := fr_rw hF (o := X0) (k := 8) (by decide)
  have r1 := fr_rw hF (o := X0 + 8) (k := 8) (by decide)
  have r2 := fr_rw hF (o := X1) (k := 8) (by decide)
  have r3 := fr_rw hF (o := X1 + 8) (k := 8) (by decide)
  have r4 := fr_rw hF (o := X2) (k := 8) (by decide)
  have r5 := fr_rw hF (o := X2 + 8) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, execShld, RegUpd.cf_setReg, r0, r1, r2, r3, r4, r5]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h12, h15, hcx, hsi, hc, hnd, hk1, hk2, BIn.fl, lowW, mlo, mhi]
  all_goals rfl

theorem bd_ok11 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 11 s) :
    WP isa (.block (lowWord .rcx .rsi .rbx .r11)) s fun s' => Bd I sp 12 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h10, hcx, hsi, hc, hnd, hk1, hk2⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold lowWord
  have r0 := fr_rw hF (o := X0) (k := 8) (by decide)
  have r1 := fr_rw hF (o := X0 + 8) (k := 8) (by decide)
  have r2 := fr_rw hF (o := X1) (k := 8) (by decide)
  have r3 := fr_rw hF (o := X1 + 8) (k := 8) (by decide)
  have r4 := fr_rw hF (o := X2) (k := 8) (by decide)
  have r5 := fr_rw hF (o := X2 + 8) (k := 8) (by decide)
  irun [State.load64, ea_fr, execImul, imul_eq, execShld, RegUpd.cf_setReg, r0, r1, r2, r3, r4, r5]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h10, hcx, hsi, hc, hnd, hk1, hk2, BIn.gl, lowW, mlo, mhi]
  all_goals rfl

theorem bd_ok12 {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 12 s) :
    WP isa (.block bd12) s fun s' => Bd I sp 13 s' ∧ BOut s s' := by
  obtain ⟨hF, hsp, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h10, hB, hc, ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩, hk1, hk2⟩ := h
  unfold FrameOk at hF
  subst hsp
  unfold bd12
  have r0 := fr_rw hF (o := CSAVE) (k := 8) (by decide)
  have w0 := fr_wr hF (o := FH) (k := 8) (by decide)
  have w1 := fr_wr hF (o := G0) (k := 8) (by decide)
  have w2 := fr_wr hF (o := GH) (k := 8) (by decide)
  have r6 := fr_rw hF (o := K60) (k := 8) (by decide)
  irun [State.load64, ea_fr, store64_setMem, ea_fr, gpr_setMem, wr_setMem, execAlu32, readSrc32, State.setReg32, and32_zext', rd_setMem, mem_setMem, r0, r6, w0, w1, w2]
  bd_fin [hF, h11, h8, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h10, hB, hc, n1, n2, n3, n4, n5, n6, n7, n8, hk1, hk2, NdOk, c26, mask26, zx32]
  all_goals bd_slots

theorem bd_ok {I : BIn} {sp : Addr} {j : Nat} (hj : j < bdc.length) {s : State} (h : Bd I sp j s) :
    WP isa (.block bdc[j]) s fun s' => Bd I sp (j + 1) s' ∧ BOut s s' := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
        j = 12 := by simp only [bdc, List.length_cons, List.length_nil] at hj; omega
  · exact bd_ok0 h
  · exact bd_ok1 h
  · exact bd_ok2 h
  · exact bd_ok3 h
  · exact bd_ok4 h
  · exact bd_ok5 h
  · exact bd_ok6 h
  · exact bd_ok7 h
  · exact bd_ok8 h
  · exact bd_ok9 h
  · exact bd_ok10 h
  · exact bd_ok11 h
  · exact bd_ok12 h

/-- The boundary after the second group (`B = rbx`, `c = r8`). -/
theorem boundary_ok {I : BIn} {sp : Addr} {s : State} (h : Bd I sp 0 s) :
    WP isa (.block (boundary rot3)) s fun s' => Bd I sp 13 s' ∧ BOut s s' := by
  have hO : BOut s s := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  have := items_ok bdc (fun j t => Bd I sp j t) (fun _ _ t => BOut s t)
    (fun j _ _ t hj hS hC => (bd_ok hj hS).mono fun t' ⟨h1, h2⟩ => ⟨h1, hC.trans h2⟩)
    bdc.length 0 0 rot3 s h hO
  have l : bdc.length = 13 := rfl
  rw [List.drop_zero, List.take_length] at this
  rw [boundary_eq]
  simpa only [l, Nat.zero_add, Nat.zero_max, Nat.min_self] using this

end VG.Proof.Weierstrass.X86_64.Inv52
