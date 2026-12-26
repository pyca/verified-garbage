module

public import VerifiedGarbage.Proof.Poly1305.X86_64.Avx2.Sym
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Lane
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Finish
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv30
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Steps

-- separate module: the vector code's proofs, which the scalar code's (with the divsteps') do not rebuild.

/-!
# The P-384 AVX2 inversion on x86-64: the update, quadword by quadword

The update of the lanes (`Impl.Weierstrass.X86_64.Inv30.piece`) runs
`VEX.256` instructions, each writing one register (`setV .l256`), and
reads and writes the frame at `rdi`. `VSet s s' d f` says that `s'` is `s`
with quadword `k` of `ymm d` set to `f k`; each instruction of the update
gives one (`vs_*`, `ex_*`), and a register's quadwords (`qw`) are read
through it (`VSet.qw_eq`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64
open VG.Proof.Poly1305.X86_64.Avx2 (qw qword256_ymm qw_setV256 qw_setV128 qword_psllq qword_punpcklqdq qword_paddq qword_and qword_psrlq qword_pmuludq qword_app0
  qword_app1 dword_lo qword_eq)

/-- `s'` is `s` with quadword `k` of `ymm d` set to `f k`. -/
def VSet (s s' : State) (d : XReg) (f : Nat → BitVec 64) : Prop :=
  ∃ lo hi : BitVec 128, s' = s.setV .l256 d lo hi ∧ ∀ k, k < 4 → qword (if k / 2 = 0 then lo else hi) (k % 2) = f k

/-- What a write of a vector register leaves. -/
structure VKeep (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  kreg : s'.kreg = s.kreg
  mxcsr : s'.mxcsr = s.mxcsr
  cf : s'.cf = s.cf
  zf : s'.zf = s.zf
  sf : s'.sf = s.sf
  of : s'.of = s.of
  syms : s'.syms = s.syms
  unknowns : s'.unknowns = s.unknowns

theorem VKeep.refl (s : State) : VKeep s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem VKeep.trans {s t u : State} (h : VKeep s t) (h' : VKeep t u) : VKeep s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.kreg.trans h.kreg,
    h'.mxcsr.trans h.mxcsr, h'.cf.trans h.cf, h'.zf.trans h.zf, h'.sf.trans h.sf, h'.of.trans h.of,
    h'.syms.trans h.syms, h'.unknowns.trans h.unknowns⟩

theorem VKeep.setV (s : State) (d : XReg) (lo hi : BitVec 128) : VKeep s (s.setV .l256 d lo hi) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace VSet

variable {s s' : State} {d : XReg} {f : Nat → BitVec 64}

theorem qw_eq (h : VSet s s' d f) (r : XReg) {k : Nat} (hk : k < 4) :
    qw s' r k = if r = d then f k else qw s r k := by
  obtain ⟨lo, hi, rfl, hv⟩ := h
  rw [qw_setV256, hv k hk]

theorem keep (h : VSet s s' d f) : VKeep s s' := by
  obtain ⟨lo, hi, rfl, -⟩ := h
  exact VKeep.setV s d lo hi

end VSet

/-! ## Quadwords of the operations -/

/-- `vpmuldq` in a quadword: the product of the low doublewords as signed numbers. -/
theorem qword_pmuldq (x y : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (XBinOp.eval .pmuldq x y) i = mulS (qword x i) (qword y i) := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have ex := dword_lo x 0; have ey := dword_lo y 0
    simp only [Nat.mul_zero] at ex ey
    simp only [XBinOp.eval, qword_app0, mulS, lo32, ex, ey]
  · have ex := dword_lo x 1; have ey := dword_lo y 1
    simp only [Nat.mul_one] at ex ey
    simp only [XBinOp.eval, qword_app1, mulS, lo32, ex, ey]

/-- `vpmuludq` in a quadword, as `mulU`. -/
theorem qword_pmuludq' (x y : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (XBinOp.eval .pmuludq x y) i = mulU (qword x i) (qword y i) := by
  rw [qword_pmuludq x y hi]; rfl

/-- `vpshufd` by `0x4e` exchanges the quadwords of each half. -/
theorem qword_shuf4e (x : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (shufDwords x 0x4e) i = qword x (1 - i) := by
  have e : shufDwords x 0x4e = ofDwords (dword x 2) (dword x 3) (dword x 0) (dword x 1) := rfl
  rw [e, VG.Proof.Poly1305.X86_64.Avx2.qword_ofDwords _ _ _ _ hi]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact (qword_eq x 1).symm
  · exact (qword_eq x 0).symm

/-! ## Each instruction -/

/-- A lane-wise binary operation of `VEX.256`. -/
theorem vs_bin (s : State) (op : VBinOp) (d a b : XReg) {g : BitVec 64 → BitVec 64 → BitVec 64}
    (hg : ∀ x y i, i < 2 → qword (op.sse.eval x y) i = g (qword x i) (qword y i)) :
    VSet s ((VOp.vbin op .l256 d a b).exec s) d fun k => g (qw s a k) (qw s b k) := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> exact hg _ _ _ (by decide)

theorem vs_add (s : State) (d a b : XReg) :
    VSet s ((VOp.vbin .vpaddq .l256 d a b).exec s) d fun k => qw s a k + qw s b k :=
  vs_bin s .vpaddq d a b fun x y _ hi => by simp only [reduceVBinOpSse]; exact qword_paddq x y hi

theorem vs_and (s : State) (d a b : XReg) :
    VSet s ((VOp.vbin .vpand .l256 d a b).exec s) d fun k => qw s a k &&& qw s b k :=
  vs_bin s .vpand d a b fun x y i _ => by simp only [reduceVBinOpSse, XBinOp.eval]; exact qword_and x y i

theorem vs_muldq (s : State) (d a b : XReg) :
    VSet s ((VOp.vbin .vpmuldq .l256 d a b).exec s) d fun k => mulS (qw s a k) (qw s b k) :=
  vs_bin s .vpmuldq d a b fun x y _ hi => by simp only [reduceVBinOpSse]; exact qword_pmuldq x y hi

theorem vs_xor_self (s : State) (d a : XReg) :
    VSet s ((VOp.vbin .vpxor .l256 d a a).exec s) d fun _ => 0 := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  simp only [reduceVBinOpSse, XBinOp.eval, BitVec.xor_self]
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> simp [qword]

theorem vs_srlq (s : State) (d a : XReg) {n : BitVec 8} (hn : n.toNat < 64) :
    VSet s ((VOp.vshift .psrlq .l256 d a n).exec s) d fun k => qw s a k >>> n.toNat := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> exact qword_psrlq _ hn (by decide)

theorem vs_shuf4e (s : State) (d a : XReg) :
    VSet s ((VOp.vpshufd .l256 d a 0x4e).exec s) d fun k => qw s a (k ^^^ 1) := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> exact qword_shuf4e _ (by decide)

/-- `vmovdqu` from memory, 32 bytes. -/
theorem ex_load (s : State) (d : XReg) (m : MemOp) (hin : InRegions (s.rd ++ s.wr) (s.ea m) 32) :
    ∃ s', exec (.vmovdquLoad .l256 d m) s = some s' ∧
      VSet s s' d fun k => qword256 (s.mem.readW (s.ea m) 256) k := by
  refine ⟨s.setV .l256 d ((s.mem.readW (s.ea m) 256).extractLsb' 0 128) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128),
    by simp only [reduceExec, State.load256, hin, ite_true, Option.map_some], _, _, rfl, fun k hk => ?_⟩
  dsimp only
  rw [VG.Proof.Poly1305.X86_64.Avx2.qword256_eq]
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> rfl

/-- A lane-wise binary operation of `VEX.256` with its second source 32 bytes of memory. -/
theorem ex_binM (s : State) (op : VBinOp) (d a : XReg) (m : MemOp) {g : BitVec 64 → BitVec 64 → BitVec 64}
    (hg : ∀ x y i, i < 2 → qword (op.sse.eval x y) i = g (qword x i) (qword y i))
    (hin : InRegions (s.rd ++ s.wr) (s.ea m) 32) :
    ∃ s', exec (.vbinLoad op .l256 d a m) s = some s' ∧
      VSet s s' d fun k => g (qw s a k) (qword256 (s.mem.readW (s.ea m) 256) k) := by
  refine ⟨s.setV .l256 d (op.sse.eval (s.lane a 0) ((s.mem.readW (s.ea m) 256).extractLsb' 0 128))
      (op.sse.eval (s.lane a 1) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128)),
    by simp only [reduceExec, State.load256, hin, ite_true, Option.map_some], _, _, rfl, fun k hk => ?_⟩
  dsimp only
  rw [VG.Proof.Poly1305.X86_64.Avx2.qword256_eq]
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> exact hg _ _ _ (by decide)

/-! ## The frame -/

open VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm Rot stepCode group newton sext cntDec W8 w K60 CNT G0 FH GH FI GAM64
  GAM128 G0B FIB U1 Q1 V1 R1 AOLD BOLD)

/-- The frame `[rdi, rdi + FRAME)` is writable: in a writable region (of at most `2^64` bytes). -/
def FrameOk (s : State) : Prop := ∃ r ∈ s.wr, r.Contains (s.gpr .rdi) FRAME ∧ r.len ≤ 2 ^ 64

/-- Slot `o` of the frame at `sp`, `n` bits. -/
def sl (m : Mem) (sp : Addr) (o n : Nat) : BitVec n := m.readW (sp + BitVec.ofNat 64 o) n

/-- Quadword `k` of the 32-byte slot `o`. -/
def fq (s : State) (o k : Nat) : BitVec 64 := qword256 (sl s.mem (s.gpr .rdi) o 256) k

theorem ea_fr (s : State) (o : Nat) : s.ea (fr o) = s.gpr .rdi + BitVec.ofNat 64 o := by
  simp only [State.ea, fr, BitVec.ofInt_natCast]

theorem fr_wr {s : State} (h : FrameOk s) {o k : Nat} (hk : o + k ≤ FRAME) (hk0 : 0 < k := by decide) :
    InRegions s.wr (s.ea (fr o)) k := by
  obtain ⟨r, hr, hc, hl⟩ := h
  refine ⟨r, hr, ?_⟩
  rw [ea_fr]
  unfold Region.Contains at hc ⊢
  rw [show s.gpr .rdi + BitVec.ofNat 64 o - r.base = (s.gpr .rdi - r.base) + BitVec.ofNat 64 o by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o),
      ← BitVec.add_assoc], BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [FRAME] at hk hc
  rw [Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem fr_rw {s : State} (h : FrameOk s) {o k : Nat} (hk : o + k ≤ FRAME) (hk0 : 0 < k := by decide) :
    InRegions (s.rd ++ s.wr) (s.ea (fr o)) k := by
  obtain ⟨r, hr, hc⟩ := fr_wr h hk hk0
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem FrameOk.of {s t : State} (h : FrameOk s) (hg : t.gpr = s.gpr) (hw : t.wr = s.wr) : FrameOk t := by
  unfold FrameOk; rw [hw, hg]; exact h

/-- A read of a slot after a write to another, apart. -/
theorem sl_write (m : Mem) (sp : Addr) {w : Nat} (v : BitVec w) {d e n : Nat} (hn : n % 8 = 0)
    (hd : d + n / 8 < 2 ^ 63) (he : e + w / 8 < 2 ^ 63) (h : d + n / 8 ≤ e ∨ e + w / 8 ≤ d) :
    sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp d n = sl m sp d n := by
  unfold sl
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k := ⟨n / 8, by omega⟩
  rw [show 8 * k / 8 = k by omega] at hd h
  exact readW_writeW_off m sp v hd he h

theorem sl_write_self256 (m : Mem) (sp : Addr) (o : Nat) (v : BitVec 256) :
    sl (m.writeW (sp + BitVec.ofNat 64 o) v) sp o 256 = v := by
  unfold sl
  exact Mem.readW_writeW_self m _ 32 v (by decide)

/-- `t` with memory `m`: a store's state, kept as one term. -/
def setMem (t : State) (m : Mem) : State := { t with mem := m }

section
variable (t : State) (m : Mem)
theorem gpr_setMem : (setMem t m).gpr = t.gpr := rfl
theorem mem_setMem : (setMem t m).mem = m := rfl
theorem qw_setMem (r : XReg) (k : Nat) : qw (setMem t m) r k = qw t r k := rfl
end

/-- A store of `ymm r` to the frame: memory written at the slot. -/
theorem ex_store {s : State} (h : FrameOk s) {o : Nat} (hk : o + 32 ≤ FRAME) (r : XReg) :
    exec (vstore (fr o) r) s = some (setMem s (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) (s.ymm r))) := by
  have hw := fr_wr h hk
  rw [ea_fr] at hw
  simp only [vstore, reduceExec, State.store256, ea_fr, hw, ite_true]
  rfl

theorem xor1_lt {k : Nat} (hk : k < 4) : k ^^^ 1 < 4 := by
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> decide

/-! ## A piece -/

theorem wp_vs {o : VOp} {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {f : Nat → BitVec 64}
    (hv : VSet s (o.exec s) d f) (k : ∀ s', VSet s s' d f → WP isa (.block is) s' Q) :
    WP isa (.block (.vop o :: is)) s Q := VG.X86_64.Steps.WP.cons rfl (k _ hv)

theorem wp_ex {i : Instr} {is : List Instr} {s : State} {Q : State → Prop} {P : State → Prop}
    (h : ∃ s', exec i s = some s' ∧ P s') (k : ∀ s', P s' → WP isa (.block is) s' Q) :
    WP isa (.block (i :: is)) s Q := by
  obtain ⟨s', e, p⟩ := h
  exact VG.X86_64.Steps.WP.cons e (k _ p)

theorem ea_eq {s s' : State} (h : s'.gpr = s.gpr) (m : MemOp) : s'.ea m = s.ea m := by
  unfold State.ea; rw [h]

/-- What the update leaves of a state but its vector registers and memory. -/
structure MKeep (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  kreg : s'.kreg = s.kreg
  mxcsr : s'.mxcsr = s.mxcsr
  cf : s'.cf = s.cf
  zf : s'.zf = s.zf
  sf : s'.sf = s.sf
  of : s'.of = s.of
  syms : s'.syms = s.syms
  unknowns : s'.unknowns = s.unknowns

theorem VKeep.m {s s' : State} (h : VKeep s s') : MKeep s s' :=
  ⟨h.gpr, h.rd, h.wr, h.kreg, h.mxcsr, h.cf, h.zf, h.sf, h.of, h.syms, h.unknowns⟩

theorem mul_lane (op : VBinOp) (h : op = .vpmuldq) :
    ∀ x y i, i < 2 → qword (op.sse.eval x y) i = mulS (qword x i) (qword y i) := by
  subst h; intro x y i hi; simp only [reduceVBinOpSse]; exact qword_pmuldq x y hi

theorem add_lane : ∀ x y i, i < 2 → qword (VBinOp.vpaddq.sse.eval x y) i = qword x i + qword y i := by
  intro x y i hi; simp only [reduceVBinOpSse]; exact qword_paddq x y hi

theorem piece_mid {p : Nat} (h2 : 2 ≤ p) (h13 : p < 13) : piece p =
    [vload XX (fr (XV + 32 * p)), .vop (.vpshufd .l256 YY XX 0x4e), vbin .vpmuldq PP XX LO0,
      vbin .vpmuldq QQ YY LO1, vbin .vpaddq PP PP QQ,
      vbinM .vpmuldq RR T0 (fr (MV + 32 * p)), vbin .vpaddq PP PP RR,
      vbinM .vpmuldq RR T1 (fr (MV + 32 * (p - 1))), vbin .vpaddq PP PP RR,
      vbin .vpaddq PP PP NXT,
      vbin .vpmuldq NXT XX HI0, vbin .vpmuldq QQ YY HI1, vbin .vpaddq NXT NXT QQ, vbinM .vpaddq NXT NXT (fr NEXTB),
      vshift .psrlq SUM SUM 30, vbin .vpaddq SUM SUM PP,
      vbin .vpand QQ SUM MASK, vstore (fr (XV + 32 * (p - 2))) QQ] := by
  simp only [piece, h13, ↓reduceIte, show p ≠ 0 by omega, show 1 < p by omega, show ¬p < 2 by omega,
    show p ≠ 13 by omega, ne_eq, not_false_eq_true, List.cons_append, List.nil_append, List.append_nil]

/-- Piece `p` of `2 … 12`: column `p` from the carry of column `p - 1`, limb `p`'s low products and
`t`'s, and the high products of limb `p - 1`; its low 30 bits to the frame at limb `p - 2`; limb `p`'s
high products for the next column. -/
theorem mid_ok (s : State) (hF : FrameOk s) {p : Nat} (h2 : 2 ≤ p) (h13 : p < 13) :
    WP isa (.block (piece p)) s fun s' => MKeep s s' ∧ ∀ k, k < 4 →
      let X := fq s (XV + 32 * p) k
      let Y := fq s (XV + 32 * p) (k ^^^ 1)
      let pp := mulS X (qw s LO0 k) + mulS Y (qw s LO1 k) + mulS (qw s T0 k) (fq s (MV + 32 * p) k) +
        mulS (qw s T1 k) (fq s (MV + 32 * (p - 1)) k)
      let sum := qw s SUM k >>> 30 + (pp + qw s NXT k)
      qw s' SUM k = sum ∧
        qw s' NXT k = mulS X (qw s HI0 k) + mulS Y (qw s HI1 k) + fq s NEXTB k ∧
        fq s' (XV + 32 * (p - 2)) k = sum &&& qw s MASK k ∧
        (∀ r, r ≠ PP → r ≠ QQ → r ≠ RR → r ≠ XX → r ≠ YY → r ≠ SUM → r ≠ NXT → qw s' r k = qw s r k) ∧
        ∀ o, o + 32 ≤ XV + 32 * (p - 2) ∨ XV + 32 * (p - 2) + 32 ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k := by
  have hx := fr_rw hF (o := XV + 32 * p) (k := 32) (by simp only [XV, FRAME]; omega)
  have hm1 := fr_rw hF (o := MV + 32 * p) (k := 32) (by simp only [MV, FRAME]; omega)
  have hm2 := fr_rw hF (o := MV + 32 * (p - 1)) (k := 32) (by simp only [MV, FRAME]; omega)
  have hnb := fr_rw hF (o := NEXTB) (k := 32) (by decide)
  rw [piece_mid h2 h13]
  refine wp_ex (ex_load s XX _ hx) fun t1 v1 => ?_
  refine wp_vs (vs_shuf4e t1 YY XX) fun t2 v2 => ?_
  refine wp_vs (vs_muldq t2 PP XX LO0) fun t3 v3 => ?_
  refine wp_vs (vs_muldq t3 QQ YY LO1) fun t4 v4 => ?_
  refine wp_vs (vs_add t4 PP PP QQ) fun t5 v5 => ?_
  have k5 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans v5.keep)))
  refine wp_ex (ex_binM t5 .vpmuldq RR T0 _ (mul_lane _ rfl) (by rw [k5.rd, k5.wr, ea_eq k5.gpr]; exact hm1))
    fun t6 v6 => ?_
  refine wp_vs (vs_add t6 PP PP RR) fun t7 v7 => ?_
  have k7 := k5.trans (v6.keep.trans v7.keep)
  refine wp_ex (ex_binM t7 .vpmuldq RR T1 _ (mul_lane _ rfl) (by rw [k7.rd, k7.wr, ea_eq k7.gpr]; exact hm2))
    fun t8 v8 => ?_
  refine wp_vs (vs_add t8 PP PP RR) fun t9 v9 => ?_
  refine wp_vs (vs_add t9 PP PP NXT) fun t10 v10 => ?_
  refine wp_vs (vs_muldq t10 NXT XX HI0) fun t11 v11 => ?_
  refine wp_vs (vs_muldq t11 QQ YY HI1) fun t12 v12 => ?_
  refine wp_vs (vs_add t12 NXT NXT QQ) fun t13 v13 => ?_
  have k13 := k7.trans (v8.keep.trans (v9.keep.trans (v10.keep.trans (v11.keep.trans (v12.keep.trans v13.keep)))))
  refine wp_ex (ex_binM t13 .vpaddq NXT NXT _ add_lane (by rw [k13.rd, k13.wr, ea_eq k13.gpr]; exact hnb))
    fun t14 v14 => ?_
  refine wp_vs (vs_srlq t14 SUM SUM (n := 30) (by decide)) fun t15 v15 => ?_
  refine wp_vs (vs_add t15 SUM SUM PP) fun t16 v16 => ?_
  refine wp_vs (vs_and t16 QQ SUM MASK) fun t17 v17 => ?_
  have k17 := k13.trans (v14.keep.trans (v15.keep.trans (v16.keep.trans v17.keep)))
  have hF17 : FrameOk t17 := hF.of k17.gpr k17.wr
  refine VG.X86_64.Steps.WP.cons (ex_store hF17 (o := XV + 32 * (p - 2)) (by simp only [XV, FRAME]; omega) QQ)
    (WP.block_nil ?_)
  refine ⟨⟨k17.gpr, k17.rd, k17.wr, k17.kreg, k17.mxcsr, k17.cf, k17.zf, k17.sf, k17.of, k17.syms, k17.unknowns⟩,
    fun k hk => ?_⟩
  simp only [qw_setMem, fq, mem_setMem, gpr_setMem, k17.gpr, k17.mem, sl_write_self256, qword256_ymm _ _ hk]
  have hk1 := xor1_lt hk
  have m1 : t5.mem.readW (t5.ea (fr (MV + 32 * p))) 256 = sl s.mem (s.gpr .rdi) (MV + 32 * p) 256 := by
    rw [k5.mem, ea_eq k5.gpr, ea_fr]; rfl
  have m2 : t7.mem.readW (t7.ea (fr (MV + 32 * (p - 1)))) 256 = sl s.mem (s.gpr .rdi) (MV + 32 * (p - 1)) 256 := by
    rw [k7.mem, ea_eq k7.gpr, ea_fr]; rfl
  have m3 : t13.mem.readW (t13.ea (fr NEXTB)) 256 = sl s.mem (s.gpr .rdi) NEXTB 256 := by
    rw [k13.mem, ea_eq k13.gpr, ea_fr]; rfl
  have m0 : s.mem.readW (s.ea (fr (XV + 32 * p))) 256 = sl s.mem (s.gpr .rdi) (XV + 32 * p) 256 := by
    rw [ea_fr]; rfl
  have e30 : (30 : BitVec 8).toNat = 30 := rfl
  set_option linter.unusedSimpArgs false in
  simp only [v17.qw_eq _ hk, v16.qw_eq _ hk, v15.qw_eq _ hk, v14.qw_eq _ hk, v13.qw_eq _ hk, v12.qw_eq _ hk,
    v11.qw_eq _ hk, v10.qw_eq _ hk, v9.qw_eq _ hk, v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk,
    v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, v1.qw_eq _ hk1, m0, m1, m2, m3, e30, fq,
    ↓reduceIte, reduceCtorEq, PP, QQ, RR, XX, YY, SUM, NXT, LO0, LO1, HI0, HI1, T0, T1, MASK, true_and]
  refine ⟨fun r q1 q2 q3 q4 q5 q6 q7 => ?_, fun o ho ho' => ?_⟩
  · simp only [q1, q2, q3, q4, q5, q6, q7, ↓reduceIte]
  · rw [sl_write _ _ _ (by decide) (by omega) (by simp only [XV]; omega) (by omega)]

theorem mulU_lane : ∀ x y i, i < 2 → qword (VBinOp.vpmuludq.sse.eval x y) i = mulU (qword x i) (qword y i) := by
  intro x y i hi; simp only [reduceVBinOpSse]; exact qword_pmuludq' x y hi

theorem and_lane : ∀ x y i, i < 2 → qword (VBinOp.vpand.sse.eval x y) i = qword x i &&& qword y i := by
  intro x y i _; simp only [reduceVBinOpSse, XBinOp.eval]; exact qword_and x y i

theorem piece_0 : piece 0 =
    [vload XX (fr (XV + 32 * 0)), .vop (.vpshufd .l256 YY XX 0x4e), vbin .vpmuldq PP XX LO0,
      vbin .vpmuldq QQ YY LO1, vbin .vpaddq PP PP QQ,
      vbin .vpmuldq NXT XX HI0, vbin .vpmuldq QQ YY HI1, vbin .vpaddq NXT NXT QQ, vbinM .vpaddq NXT NXT (fr NEXTB),
      vbinM .vpaddq SUM PP (fr BIASV),
      vbinM .vpmuludq T0 SUM (fr INVDE), vbinM .vpand T0 T0 (fr MASKDE), vbinM .vpmuldq RR T0 (fr MV),
      vbin .vpaddq SUM SUM RR] := by decide

/-- Piece 0: column 0 held `2^62` larger, `t₀` from it, and `t₀ m₀` added. -/
theorem piece0_ok (s : State) (hF : FrameOk s) :
    WP isa (.block (piece 0)) s fun s' => MKeep s s' ∧ s'.mem = s.mem ∧ ∀ k, k < 4 →
      let X := fq s (XV + 32 * 0) k
      let Y := fq s (XV + 32 * 0) (k ^^^ 1)
      let sum0 := mulS X (qw s LO0 k) + mulS Y (qw s LO1 k) + fq s BIASV k
      let t := mulU sum0 (fq s INVDE k) &&& fq s MASKDE k
      qw s' T0 k = t ∧ qw s' SUM k = sum0 + mulS t (fq s MV k) ∧
        qw s' NXT k = mulS X (qw s HI0 k) + mulS Y (qw s HI1 k) + fq s NEXTB k ∧
        (∀ r, r ≠ PP → r ≠ QQ → r ≠ RR → r ≠ XX → r ≠ YY → r ≠ SUM → r ≠ NXT → r ≠ T0 → qw s' r k = qw s r k) := by
  have hx := fr_rw hF (o := XV + 32 * 0) (k := 32) (by decide)
  have hnb := fr_rw hF (o := NEXTB) (k := 32) (by decide)
  have hb := fr_rw hF (o := BIASV) (k := 32) (by decide)
  have hi := fr_rw hF (o := INVDE) (k := 32) (by decide)
  have hd := fr_rw hF (o := MASKDE) (k := 32) (by decide)
  have hm := fr_rw hF (o := MV) (k := 32) (by decide)
  rw [piece_0]
  refine wp_ex (ex_load s XX _ hx) fun t1 v1 => ?_
  refine wp_vs (vs_shuf4e t1 YY XX) fun t2 v2 => ?_
  refine wp_vs (vs_muldq t2 PP XX LO0) fun t3 v3 => ?_
  refine wp_vs (vs_muldq t3 QQ YY LO1) fun t4 v4 => ?_
  refine wp_vs (vs_add t4 PP PP QQ) fun t5 v5 => ?_
  refine wp_vs (vs_muldq t5 NXT XX HI0) fun t6 v6 => ?_
  refine wp_vs (vs_muldq t6 QQ YY HI1) fun t7 v7 => ?_
  refine wp_vs (vs_add t7 NXT NXT QQ) fun t8 v8 => ?_
  have k8 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans (v5.keep.trans (v6.keep.trans
    (v7.keep.trans v8.keep))))))
  refine wp_ex (ex_binM t8 .vpaddq NXT NXT _ add_lane (by rw [k8.rd, k8.wr, ea_eq k8.gpr]; exact hnb))
    fun t9 v9 => ?_
  have k9 := k8.trans v9.keep
  refine wp_ex (ex_binM t9 .vpaddq SUM PP _ add_lane (by rw [k9.rd, k9.wr, ea_eq k9.gpr]; exact hb))
    fun t10 v10 => ?_
  have k10 := k9.trans v10.keep
  refine wp_ex (ex_binM t10 .vpmuludq T0 SUM _ mulU_lane (by rw [k10.rd, k10.wr, ea_eq k10.gpr]; exact hi))
    fun t11 v11 => ?_
  have k11 := k10.trans v11.keep
  refine wp_ex (ex_binM t11 .vpand T0 T0 _ and_lane (by rw [k11.rd, k11.wr, ea_eq k11.gpr]; exact hd))
    fun t12 v12 => ?_
  have k12 := k11.trans v12.keep
  refine wp_ex (ex_binM t12 .vpmuldq RR T0 _ (mul_lane _ rfl) (by rw [k12.rd, k12.wr, ea_eq k12.gpr]; exact hm))
    fun t13 v13 => ?_
  refine wp_vs (vs_add t13 SUM SUM RR) fun t14 v14 => ?_
  have k14 := k12.trans (v13.keep.trans v14.keep)
  refine WP.block_nil ⟨k14.m, k14.mem, fun k hk => ?_⟩
  have hk1 := xor1_lt hk
  have rd : ∀ {t : State} (o : Nat), VKeep s t → t.mem.readW (t.ea (fr o)) 256 = sl s.mem (s.gpr .rdi) o 256 :=
    fun o h => by rw [h.mem, ea_eq h.gpr, ea_fr]; rfl
  have m0 : s.mem.readW (s.ea (fr (XV + 32 * 0))) 256 = sl s.mem (s.gpr .rdi) (XV + 32 * 0) 256 := by
    rw [ea_fr]; rfl
  set_option linter.unusedSimpArgs false in
  simp only [v14.qw_eq _ hk, v13.qw_eq _ hk, v12.qw_eq _ hk, v11.qw_eq _ hk, v10.qw_eq _ hk, v9.qw_eq _ hk,
    v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk,
    v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, v1.qw_eq _ hk1, m0, rd _ k8, rd _ k9, rd _ k10,
    rd _ k11, rd _ k12, fq, ↓reduceIte, reduceCtorEq, PP, QQ, RR, XX, YY, SUM, NXT, LO0, LO1, HI0, HI1, T0, true_and]
  intro r q1 q2 q3 q4 q5 q6 q7 q8
  simp only [q1, q2, q3, q4, q5, q6, q7, q8, ↓reduceIte]

theorem piece_1 : piece 1 =
    [vload XX (fr (XV + 32 * 1)), .vop (.vpshufd .l256 YY XX 0x4e), vbin .vpmuldq PP XX LO0,
      vbin .vpmuldq QQ YY LO1, vbin .vpaddq PP PP QQ,
      vbinM .vpmuldq RR T0 (fr (MV + 32 * 1)), vbin .vpaddq PP PP RR,
      vbin .vpaddq PP PP NXT,
      vbin .vpmuldq NXT XX HI0, vbin .vpmuldq QQ YY HI1, vbin .vpaddq NXT NXT QQ, vbinM .vpaddq NXT NXT (fr NEXTB),
      vshift .psrlq SUM SUM 30, vbin .vpaddq SUM SUM PP,
      vbinM .vpmuludq T1 SUM (fr INVDE), vbinM .vpand T1 T1 (fr MASKDE), vbinM .vpmuldq RR T1 (fr MV),
      vbin .vpaddq SUM SUM RR] := by decide

/-- Piece 1: column 1, `t₁` from it, and `t₁ m₀` added. -/
theorem piece1_ok (s : State) (hF : FrameOk s) :
    WP isa (.block (piece 1)) s fun s' => MKeep s s' ∧ s'.mem = s.mem ∧ ∀ k, k < 4 →
      let X := fq s (XV + 32 * 1) k
      let Y := fq s (XV + 32 * 1) (k ^^^ 1)
      let pp := mulS X (qw s LO0 k) + mulS Y (qw s LO1 k) + mulS (qw s T0 k) (fq s (MV + 32 * 1) k)
      let sum1 := qw s SUM k >>> 30 + (pp + qw s NXT k)
      let t := mulU sum1 (fq s INVDE k) &&& fq s MASKDE k
      qw s' T1 k = t ∧ qw s' SUM k = sum1 + mulS t (fq s MV k) ∧
        qw s' NXT k = mulS X (qw s HI0 k) + mulS Y (qw s HI1 k) + fq s NEXTB k ∧
        (∀ r, r ≠ PP → r ≠ QQ → r ≠ RR → r ≠ XX → r ≠ YY → r ≠ SUM → r ≠ NXT → r ≠ T1 → qw s' r k = qw s r k) := by
  have hx := fr_rw hF (o := XV + 32 * 1) (k := 32) (by decide)
  have hm1 := fr_rw hF (o := MV + 32 * 1) (k := 32) (by decide)
  have hnb := fr_rw hF (o := NEXTB) (k := 32) (by decide)
  have hi := fr_rw hF (o := INVDE) (k := 32) (by decide)
  have hd := fr_rw hF (o := MASKDE) (k := 32) (by decide)
  have hm := fr_rw hF (o := MV) (k := 32) (by decide)
  rw [piece_1]
  refine wp_ex (ex_load s XX _ hx) fun t1 v1 => ?_
  refine wp_vs (vs_shuf4e t1 YY XX) fun t2 v2 => ?_
  refine wp_vs (vs_muldq t2 PP XX LO0) fun t3 v3 => ?_
  refine wp_vs (vs_muldq t3 QQ YY LO1) fun t4 v4 => ?_
  refine wp_vs (vs_add t4 PP PP QQ) fun t5 v5 => ?_
  have k5 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans v5.keep)))
  refine wp_ex (ex_binM t5 .vpmuldq RR T0 _ (mul_lane _ rfl) (by rw [k5.rd, k5.wr, ea_eq k5.gpr]; exact hm1))
    fun t6 v6 => ?_
  refine wp_vs (vs_add t6 PP PP RR) fun t7 v7 => ?_
  refine wp_vs (vs_add t7 PP PP NXT) fun t8 v8 => ?_
  refine wp_vs (vs_muldq t8 NXT XX HI0) fun t9 v9 => ?_
  refine wp_vs (vs_muldq t9 QQ YY HI1) fun t10 v10 => ?_
  refine wp_vs (vs_add t10 NXT NXT QQ) fun t11 v11 => ?_
  have k11 := k5.trans (v6.keep.trans (v7.keep.trans (v8.keep.trans (v9.keep.trans (v10.keep.trans v11.keep)))))
  refine wp_ex (ex_binM t11 .vpaddq NXT NXT _ add_lane (by rw [k11.rd, k11.wr, ea_eq k11.gpr]; exact hnb))
    fun t12 v12 => ?_
  refine wp_vs (vs_srlq t12 SUM SUM (n := 30) (by decide)) fun t13 v13 => ?_
  refine wp_vs (vs_add t13 SUM SUM PP) fun t14 v14 => ?_
  have k14 := k11.trans (v12.keep.trans (v13.keep.trans v14.keep))
  refine wp_ex (ex_binM t14 .vpmuludq T1 SUM _ mulU_lane (by rw [k14.rd, k14.wr, ea_eq k14.gpr]; exact hi))
    fun t15 v15 => ?_
  have k15 := k14.trans v15.keep
  refine wp_ex (ex_binM t15 .vpand T1 T1 _ and_lane (by rw [k15.rd, k15.wr, ea_eq k15.gpr]; exact hd))
    fun t16 v16 => ?_
  have k16 := k15.trans v16.keep
  refine wp_ex (ex_binM t16 .vpmuldq RR T1 _ (mul_lane _ rfl) (by rw [k16.rd, k16.wr, ea_eq k16.gpr]; exact hm))
    fun t17 v17 => ?_
  refine wp_vs (vs_add t17 SUM SUM RR) fun t18 v18 => ?_
  have k18 := k16.trans (v17.keep.trans v18.keep)
  refine WP.block_nil ⟨k18.m, k18.mem, fun k hk => ?_⟩
  have hk1 := xor1_lt hk
  have rd : ∀ {t : State} (o : Nat), VKeep s t → t.mem.readW (t.ea (fr o)) 256 = sl s.mem (s.gpr .rdi) o 256 :=
    fun o h => by rw [h.mem, ea_eq h.gpr, ea_fr]; rfl
  have m0 : s.mem.readW (s.ea (fr (XV + 32 * 1))) 256 = sl s.mem (s.gpr .rdi) (XV + 32 * 1) 256 := by
    rw [ea_fr]; rfl
  have e30 : (30 : BitVec 8).toNat = 30 := rfl
  set_option linter.unusedSimpArgs false in
  simp only [v18.qw_eq _ hk, v17.qw_eq _ hk, v16.qw_eq _ hk, v15.qw_eq _ hk, v14.qw_eq _ hk, v13.qw_eq _ hk,
    v12.qw_eq _ hk, v11.qw_eq _ hk, v10.qw_eq _ hk, v9.qw_eq _ hk, v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk,
    v5.qw_eq _ hk, v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, v1.qw_eq _ hk1, m0, rd _ k5,
    rd _ k11, rd _ k14, rd _ k15, rd _ k16, e30, fq, ↓reduceIte, reduceCtorEq, PP, QQ, RR, XX, YY, SUM, NXT, LO0,
    LO1, HI0, HI1, T0, T1, true_and]
  intro r q1 q2 q3 q4 q5 q6 q7 q8
  simp only [q1, q2, q3, q4, q5, q6, q7, q8, ↓reduceIte]

theorem piece_13 : piece 13 =
    [vbin .vpxor PP PP PP, vbinM .vpmuldq RR T1 (fr (MV + 32 * 12)), vbin .vpaddq PP PP RR,
      vbin .vpaddq PP PP NXT, vshift .psrlq SUM SUM 30, vbin .vpaddq SUM SUM PP,
      vbin .vpand QQ SUM MASK, vstore (fr (XV + 32 * 11)) QQ,
      vshift .psrlq QQ SUM 30, vstore (fr (XV + 32 * 12)) QQ] := by decide

/-- Piece 13: column 13, from `t₁ m₁₂` and the high products of limb 12; its low 30 bits to limb 11
and its carry, held `2^32` larger, to limb 12. -/
theorem piece13_ok (s : State) (hF : FrameOk s) :
    WP isa (.block (piece 13)) s fun s' => MKeep s s' ∧ ∀ k, k < 4 →
      let sum := qw s SUM k >>> 30 + (0 + mulS (qw s T1 k) (fq s (MV + 32 * 12) k) + qw s NXT k)
      qw s' SUM k = sum ∧
        fq s' (XV + 32 * 11) k = sum &&& qw s MASK k ∧ fq s' (XV + 32 * 12) k = sum >>> 30 ∧
        (∀ r, r ≠ PP → r ≠ QQ → r ≠ RR → r ≠ SUM → qw s' r k = qw s r k) ∧
        ∀ o, o + 32 ≤ XV + 32 * 11 ∨ XV + 32 * 13 ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k := by
  have hm := fr_rw hF (o := MV + 32 * 12) (k := 32) (by decide)
  rw [piece_13]
  refine wp_vs (vs_xor_self s PP PP) fun t1 v1 => ?_
  have hm' : InRegions (t1.rd ++ t1.wr) (t1.ea (fr (MV + 32 * 12))) 32 := by
    rw [v1.keep.rd, v1.keep.wr, ea_eq v1.keep.gpr]; exact hm
  refine wp_ex (ex_binM t1 .vpmuldq RR T1 _ (mul_lane _ rfl) hm') fun t2 v2 => ?_
  refine wp_vs (vs_add t2 PP PP RR) fun t3 v3 => ?_
  refine wp_vs (vs_add t3 PP PP NXT) fun t4 v4 => ?_
  refine wp_vs (vs_srlq t4 SUM SUM (n := 30) (by decide)) fun t5 v5 => ?_
  refine wp_vs (vs_add t5 SUM SUM PP) fun t6 v6 => ?_
  refine wp_vs (vs_and t6 QQ SUM MASK) fun t7 v7 => ?_
  have k7 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans (v5.keep.trans (v6.keep.trans v7.keep)))))
  have hF7 : FrameOk t7 := hF.of k7.gpr k7.wr
  refine VG.X86_64.Steps.WP.cons (ex_store hF7 (o := XV + 32 * 11) (by decide) QQ) ?_
  generalize ht8 : setMem t7 _ = t8
  have g8 : t8.gpr = s.gpr := by rw [← ht8, gpr_setMem, k7.gpr]
  refine wp_vs (vs_srlq t8 QQ SUM (n := 30) (by decide)) fun t9 v9 => ?_
  have hF9 : FrameOk t9 := hF.of (v9.keep.gpr.trans g8) (by rw [v9.keep.wr, ← ht8]; exact k7.wr)
  refine VG.X86_64.Steps.WP.cons (ex_store hF9 (o := XV + 32 * 12) (by decide) QQ) (WP.block_nil ?_)
  have k9 : MKeep s t9 := by
    subst ht8
    exact ⟨v9.keep.gpr.trans k7.gpr, v9.keep.rd.trans k7.rd, v9.keep.wr.trans k7.wr, v9.keep.kreg.trans k7.kreg,
      v9.keep.mxcsr.trans k7.mxcsr, v9.keep.cf.trans k7.cf, v9.keep.zf.trans k7.zf, v9.keep.sf.trans k7.sf,
      v9.keep.of.trans k7.of, v9.keep.syms.trans k7.syms, v9.keep.unknowns.trans k7.unknowns⟩
  refine ⟨⟨k9.gpr, k9.rd, k9.wr, k9.kreg, k9.mxcsr, k9.cf, k9.zf, k9.sf, k9.of, k9.syms, k9.unknowns⟩,
    fun k hk => ?_⟩
  have hm9 : t9.mem = t7.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 (XV + 32 * 11)) (t7.ymm QQ) := by
    rw [v9.keep.mem, ← ht8, mem_setMem, k7.gpr]
  have rd2 : t1.mem.readW (t1.ea (fr (MV + 32 * 12))) 256 = sl s.mem (s.gpr .rdi) (MV + 32 * 12) 256 := by
    rw [v1.keep.mem, ea_eq v1.keep.gpr, ea_fr]; rfl
  have e30 : (30 : BitVec 8).toNat = 30 := rfl
  have q9 : ∀ r, qw t9 r k = if r = QQ then qw t8 SUM k >>> 30 else qw t8 r k := fun r => v9.qw_eq r hk
  have q8 : ∀ r, qw t8 r k = qw t7 r k := fun r => by rw [← ht8, qw_setMem]
  have w11 : ∀ (m : Mem) (v : BitVec 256), sl (m.writeW (s.gpr .rdi + BitVec.ofNat 64 (XV + 32 * 12)) v)
      (s.gpr .rdi) (XV + 32 * 11) 256 = sl m (s.gpr .rdi) (XV + 32 * 11) 256 := fun m v =>
    sl_write _ _ _ (by decide) (by simp only [XV]; omega) (by simp only [XV]; omega) (by omega)
  simp only [qw_setMem, fq, mem_setMem, gpr_setMem, k9.gpr, hm9, w11, sl_write_self256, qword256_ymm _ _ hk, q9,
    q8]
  set_option linter.unusedSimpArgs false in
  simp only [v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk, v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk,
    v1.qw_eq _ hk, rd2, e30, fq, k7.mem, ↓reduceIte, reduceCtorEq, PP, QQ, RR, SUM, NXT, T1, MASK, true_and]
  refine ⟨fun r q1 q2 q3 q4 => ?_, fun o ho ho' => ?_⟩
  · simp only [q1, q2, q3, q4, ↓reduceIte]
  · rw [sl_write _ _ _ (by decide) (by omega) (by simp only [XV]; omega) (by omega),
      sl_write _ _ _ (by decide) (by omega) (by simp only [XV]; omega) (by omega)]

/-! ## The update, piece by piece -/

/-- The update's inputs, quadword `k` (lane `k`) of each: the limbs `X j k` at the frame, the modulus's
limbs, the matrix's words, and `-1/m mod 2^30` and its mask (both zero in the lanes of `f`, `g`). -/
structure UIn where
  X : Nat → Nat → BitVec 64
  M : Nat → Nat → BitVec 64
  LO : Nat → BitVec 64
  LO' : Nat → BitVec 64
  HI : Nat → BitVec 64
  HI' : Nat → BitVec 64
  inv : Nat → BitVec 64
  mde : Nat → BitVec 64

namespace UIn

variable (U : UIn)

/-- Lane `k` but the Montgomery factors. -/
def W0 (k : Nat) : LW :=
  ⟨fun j => U.X j k, fun j => U.X j (k ^^^ 1), fun j => U.M j k, U.LO k, U.LO' k, U.HI k, U.HI' k, 0, 0⟩

/-- `t₀` as the code makes it, from column 0. -/
def t0 (k : Nat) : BitVec 64 := mulU ((U.W0 k).pp 0 + wd (2 ^ 62)) (U.inv k) &&& U.mde k

def W1 (k : Nat) : LW := { U.W0 k with T0 := U.t0 k }

/-- `t₁`, from column 1. -/
def t1 (k : Nat) : BitVec 64 :=
  mulU ((U.W1 k).sum 0 >>> 30 + ((U.W1 k).pp 1 + (U.W1 k).nxt 0)) (U.inv k) &&& U.mde k

/-- Lane `k`, as the code computes it. -/
def W (k : Nat) : LW := { U.W1 k with T1 := U.t1 k }

end UIn

theorem bv_add0 (x : BitVec 64) : x + (0 : BitVec 64) = x := BitVec.add_zero x

theorem W_pp0 (U : UIn) (k : Nat) :
    (U.W k).pp 0 = mulS (U.X 0 k) (U.LO k) + mulS (U.X 0 (k ^^^ 1)) (U.LO' k) := by
  simp only [LW.pp, UIn.W, UIn.W1, UIn.W0, Nat.reduceLT, Nat.reduceLeDiff, ↓reduceIte, false_and, bv_add0]

theorem W_pp0' (U : UIn) (k : Nat) :
    (U.W0 k).pp 0 = mulS (U.X 0 k) (U.LO k) + mulS (U.X 0 (k ^^^ 1)) (U.LO' k) := by
  simp only [LW.pp, UIn.W0, Nat.reduceLT, Nat.reduceLeDiff, ↓reduceIte, false_and, bv_add0]

theorem W_pp1 (U : UIn) (k : Nat) :
    (U.W k).pp 1 = mulS (U.X 1 k) (U.LO k) + mulS (U.X 1 (k ^^^ 1)) (U.LO' k) + mulS (U.t0 k) (U.M 1 k) := by
  simp only [LW.pp, UIn.W, UIn.W1, UIn.W0, Nat.reduceLT, Nat.reduceLeDiff, ↓reduceIte, and_self,
    bv_add0]

theorem W1_pp1 (U : UIn) (k : Nat) :
    (U.W1 k).pp 1 = mulS (U.X 1 k) (U.LO k) + mulS (U.X 1 (k ^^^ 1)) (U.LO' k) + mulS (U.t0 k) (U.M 1 k) := by
  simp only [LW.pp, UIn.W1, UIn.W0, Nat.reduceLT, Nat.reduceLeDiff, ↓reduceIte, and_self, bv_add0]

theorem W_ppMid (U : UIn) (k : Nat) {p : Nat} (h2 : 2 ≤ p) (h13 : p < 13) :
    (U.W k).pp p = mulS (U.X p k) (U.LO k) + mulS (U.X p (k ^^^ 1)) (U.LO' k) + mulS (U.t0 k) (U.M p k) +
      mulS (U.t1 k) (U.M (p - 1) k) := by
  simp only [LW.pp, UIn.W, UIn.W1, UIn.W0, h13, h2, ↓reduceIte, show 1 ≤ p by omega, and_self]

theorem W_pp13 (U : UIn) (k : Nat) : (U.W k).pp 13 = 0 + mulS (U.t1 k) (U.M 12 k) := by
  simp only [LW.pp, UIn.W, UIn.W1, UIn.W0, Nat.reduceLT, Nat.reduceLeDiff, ↓reduceIte, and_false,
    bv_add0, Nat.add_one_sub_one]

theorem W_sum0 (U : UIn) (k : Nat) : (U.W k).sum 0 = (U.W k).pp 0 + wd (2 ^ 62) + mulS (U.t0 k) (U.M 0 k) := rfl

theorem W_sum1 (U : UIn) (k : Nat) :
    (U.W k).sum 1 = (U.W k).sum 0 >>> 30 + ((U.W k).pp 1 + (U.W k).nxt 0) + mulS (U.t1 k) (U.M 0 k) := rfl

theorem W_sum2 (U : UIn) (k q : Nat) :
    (U.W k).sum (q + 2) = (U.W k).sum (q + 1) >>> 30 + ((U.W k).pp (q + 2) + (U.W k).nxt (q + 1)) := rfl

theorem W_nxt (U : UIn) (k p : Nat) :
    (U.W k).nxt p = mulS (U.X p k) (U.HI k) + mulS (U.X p (k ^^^ 1)) (U.HI' k) + wd (2 ^ 62 - 2 ^ 32) := rfl

theorem t1_eq (U : UIn) (k : Nat) :
    U.t1 k = mulU ((U.W k).sum 0 >>> 30 + ((U.W k).pp 1 + (U.W k).nxt 0)) (U.inv k) &&& U.mde k := by
  have w1s : (U.W1 k).sum 0 = (U.W1 k).pp 0 + wd (2 ^ 62) + mulS (U.t0 k) (U.M 0 k) := rfl
  have w1p : (U.W1 k).pp 0 = mulS (U.X 0 k) (U.LO k) + mulS (U.X 0 (k ^^^ 1)) (U.LO' k) := by
    simp only [LW.pp, UIn.W1, UIn.W0, Nat.reduceLT, Nat.reduceLeDiff, ↓reduceIte, false_and, bv_add0]
  have e0 : (U.W k).sum 0 = (U.W1 k).sum 0 := by rw [W_sum0, w1s, W_pp0, w1p]
  have e1 : (U.W k).pp 1 = (U.W1 k).pp 1 := by rw [W_pp1, W1_pp1]
  have e2 : (U.W k).nxt 0 = (U.W1 k).nxt 0 := by simp only [LW.nxt, UIn.W]
  rw [e0, e1, e2, UIn.t1]

/-- The update's constants and inputs in place. -/
structure Base (U : UIn) (s : State) : Prop where
  frame : FrameOk s
  lanes : ∀ k, k < 4 → qw s LO0 k = U.LO k ∧ qw s LO1 k = U.LO' k ∧ qw s HI0 k = U.HI k ∧ qw s HI1 k = U.HI' k ∧
    qw s MASK k = wd (2 ^ 30 - 1) ∧ fq s BIASV k = wd (2 ^ 62) ∧ fq s NEXTB k = wd (2 ^ 62 - 2 ^ 32) ∧
    fq s INVDE k = U.inv k ∧ fq s MASKDE k = U.mde k ∧ ∀ j, j < 13 → fq s (MV + 32 * j) k = U.M j k

/-- The first `p` pieces of the update done. -/
def Prog (U : UIn) (p : Nat) (s : State) : Prop :=
  ∀ k, k < 4 →
    (1 ≤ p → qw s T0 k = U.t0 k) ∧ (2 ≤ p → qw s T1 k = U.t1 k) ∧
    (1 ≤ p → qw s SUM k = (U.W k).sum (p - 1)) ∧ (1 ≤ p → p ≤ 13 → qw s NXT k = (U.W k).nxt (p - 1)) ∧
    (∀ j, p ≤ j → j < 13 → fq s (XV + 32 * j) k = U.X j k) ∧
    (∀ j, j + 2 < p → j < 12 → fq s (XV + 32 * j) k = (U.W k).sum (j + 2) &&& wd (2 ^ 30 - 1)) ∧
    (p = 14 → fq s (XV + 32 * 12) k = (U.W k).sum 13 >>> 30)

/-- What a piece leaves: all but the registers it writes and the limbs' slots. -/
def VOut (s s' : State) : Prop :=
  MKeep s s' ∧ (∀ o k, k < 4 → (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → o < 2 ^ 32 → fq s' o k = fq s o k) ∧
    ∀ r k, k < 4 → r ≠ PP → r ≠ QQ → r ≠ RR → r ≠ XX → r ≠ YY → r ≠ SUM → r ≠ NXT → r ≠ T0 → r ≠ T1 →
      qw s' r k = qw s r k

theorem Base.of {U : UIn} {s s' : State} (hB : Base U s) (h : VOut s s') : Base U s' := by
  obtain ⟨hk, hm, hr⟩ := h
  refine ⟨hB.frame.of hk.gpr hk.wr, fun k hk4 => ?_⟩
  obtain ⟨l0, l1, h0, h1, mk, bi, nb, iv, md, mv⟩ := hB.lanes k hk4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hr _ k hk4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact l0
  · rw [hr _ k hk4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact l1
  · rw [hr _ k hk4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h0
  · rw [hr _ k hk4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h1
  · rw [hr _ k hk4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact mk
  · rw [hm _ k hk4 (by decide) (by decide)]; exact bi
  · rw [hm _ k hk4 (by decide) (by decide)]; exact nb
  · rw [hm _ k hk4 (by decide) (by decide)]; exact iv
  · rw [hm _ k hk4 (by decide) (by decide)]; exact md
  · rw [hm _ k hk4 (.inr (by simp only [MV, XV]; omega)) (by simp only [MV]; omega)]; exact mv j hj

/-- Pieces `2 … 12`. -/
theorem stepMid (U : UIn) {s : State} (hB : Base U s) {p : Nat} (h2 : 2 ≤ p) (h13 : p < 13)
    (hP : Prog U p s) : WP isa (.block (piece p)) s fun s' => Prog U (p + 1) s' ∧ VOut s s' := by
  refine (mid_ok s hB.frame h2 h13).mono fun s' ⟨hk, hv⟩ => ?_
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have key : ∀ k, k < 4 → qw s' SUM k = (U.W k).sum (q + 2) ∧ qw s' NXT k = (U.W k).nxt (q + 2) ∧
      fq s' (XV + 32 * q) k = (U.W k).sum (q + 2) &&& wd (2 ^ 30 - 1) := by
    intro k hk4
    obtain ⟨l0, l1, h0, h1, mk, -, nb, -, -, mv⟩ := hB.lanes k hk4
    obtain ⟨p0, p1, ps, pn, px, -, -⟩ := hP k hk4
    have px' := (hP _ (xor1_lt hk4)).2.2.2.2.1
    obtain ⟨vs, vn, vf, -, -⟩ := hv k hk4
    have hs : (U.W k).sum (q + 2) = qw s SUM k >>> 30 +
        (mulS (fq s (XV + 32 * (q + 2)) k) (qw s LO0 k) + mulS (fq s (XV + 32 * (q + 2)) (k ^^^ 1)) (qw s LO1 k) +
          mulS (qw s T0 k) (fq s (MV + 32 * (q + 2)) k) + mulS (qw s T1 k) (fq s (MV + 32 * (q + 2 - 1)) k) +
          qw s NXT k) := by
      rw [W_sum2, W_ppMid U k (by omega) h13, ps (by omega), pn (by omega) (by omega), l0, l1,
        p0 (by omega), p1 (by omega), px _ (le_refl _) h13, px' _ (le_refl _) h13, mv _ h13,
        mv _ (by omega), show q + 2 - 1 = q + 1 by omega]
    refine ⟨by rw [vs, hs], ?_, ?_⟩
    · rw [vn, W_nxt, h0, h1, nb, px _ (le_refl _) h13, px' _ (le_refl _) h13]
    · rw [show q + 2 - 2 = q by omega] at vf; rw [vf, hs, mk]
  refine ⟨fun k hk4 => ?_, hk, fun o k hk4 ho ho' => ?_, fun r k hk4 a1 a2 a3 a4 a5 a6 a7 _ _ => ?_⟩
  · obtain ⟨p0, p1, -, -, px, pl, -⟩ := hP k hk4
    obtain ⟨-, -, -, hr, hm⟩ := hv k hk4
    obtain ⟨ks, kn, kf⟩ := key k hk4
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun j hj hj' => ?_, fun j hj hj' => ?_,
      fun h => absurd h (by omega)⟩
    · rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact p0 (by omega)
    · rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact p1 (by omega)
    · rw [ks]; rfl
    · rw [kn]; rfl
    · rw [hm _ (.inr (by omega)) (by simp only [XV]; omega)]; exact px j (by omega) hj'
    · rcases Nat.lt_or_ge j q with h | h
      · rw [hm _ (.inl (by omega)) (by simp only [XV]; omega)]; exact pl j (by omega) hj'
      · rw [show j = q by omega]; exact kf
  · obtain ⟨-, -, -, -, hm⟩ := hv k hk4
    exact hm o (by simp only [XV] at ho ⊢; omega) ho'
  · exact (hv k hk4).2.2.2.1 r a1 a2 a3 a4 a5 a6 a7

/-- Piece 0. -/
theorem step0 (U : UIn) {s : State} (hB : Base U s) (hP : Prog U 0 s) :
    WP isa (.block (piece 0)) s fun s' => Prog U 1 s' ∧ VOut s s' := by
  refine (piece0_ok s hB.frame).mono fun s' ⟨hk, hm, hv⟩ => ?_
  have hfq : ∀ o k, fq s' o k = fq s o k := fun o k => by simp only [fq, hm, hk.gpr]
  refine ⟨fun k hk4 => ?_, hk, fun o k _ _ _ => hfq o k,
    fun r k hk4 a1 a2 a3 a4 a5 a6 a7 a8 _ => (hv k hk4).2.2.2 r a1 a2 a3 a4 a5 a6 a7 a8⟩
  obtain ⟨l0, l1, h0, h1, -, bi, nb, iv, md, mv⟩ := hB.lanes k hk4
  obtain ⟨-, -, -, -, px, -, -⟩ := hP k hk4
  have px' := (hP _ (xor1_lt hk4)).2.2.2.2.1
  obtain ⟨vt, vs, vn, -⟩ := hv k hk4
  have e0 : mulS (fq s (XV + 32 * 0) k) (qw s LO0 k) + mulS (fq s (XV + 32 * 0) (k ^^^ 1)) (qw s LO1 k) +
      fq s BIASV k = (U.W0 k).pp 0 + wd (2 ^ 62) := by
    rw [W_pp0', l0, l1, bi, px 0 (le_refl _) (by decide), px' 0 (le_refl _) (by decide)]
  have ht : qw s' T0 k = U.t0 k := by rw [vt, e0, iv, md]; rfl
  refine ⟨fun _ => ht, fun h => absurd h (by decide), fun _ => ?_, fun _ _ => ?_, fun j hj hj' => ?_,
    fun j hj => absurd hj (by omega), fun h => absurd h (by decide)⟩
  · have mv0 : fq s MV k = U.M 0 k := mv 0 (by decide)
    have et : mulU ((U.W0 k).pp 0 + wd (2 ^ 62)) (U.inv k) &&& U.mde k = U.t0 k := rfl
    rw [vs, e0, iv, md, et, mv0, show 1 - 1 = 0 from rfl, W_sum0, W_pp0, ← W_pp0']
  · rw [vn, W_nxt, h0, h1, nb, px 0 (le_refl _) (by decide), px' 0 (le_refl _) (by decide)]
  · rw [hfq]; exact px j (by omega) hj'

/-- Piece 1. -/
theorem step1 (U : UIn) {s : State} (hB : Base U s) (hP : Prog U 1 s) :
    WP isa (.block (piece 1)) s fun s' => Prog U 2 s' ∧ VOut s s' := by
  refine (piece1_ok s hB.frame).mono fun s' ⟨hk, hm, hv⟩ => ?_
  have hfq : ∀ o k, fq s' o k = fq s o k := fun o k => by simp only [fq, hm, hk.gpr]
  refine ⟨fun k hk4 => ?_, hk, fun o k _ _ _ => hfq o k,
    fun r k hk4 a1 a2 a3 a4 a5 a6 a7 _ a9 => (hv k hk4).2.2.2 r a1 a2 a3 a4 a5 a6 a7 a9⟩
  obtain ⟨l0, l1, h0, h1, -, -, nb, iv, md, mv⟩ := hB.lanes k hk4
  obtain ⟨p0, -, ps, pn, px, -, -⟩ := hP k hk4
  have px' := (hP _ (xor1_lt hk4)).2.2.2.2.1
  obtain ⟨vt, vs, vn, vr⟩ := hv k hk4
  have e1 : qw s SUM k >>> 30 + (mulS (fq s (XV + 32 * 1) k) (qw s LO0 k) +
      mulS (fq s (XV + 32 * 1) (k ^^^ 1)) (qw s LO1 k) + mulS (qw s T0 k) (fq s (MV + 32 * 1) k) + qw s NXT k) =
      (U.W k).sum 0 >>> 30 + ((U.W k).pp 1 + (U.W k).nxt 0) := by
    rw [W_pp1, ps (le_refl _), pn (le_refl _) (by decide), l0, l1, p0 (le_refl _), px 1 (le_refl _) (by decide),
      px' 1 (le_refl _) (by decide), mv 1 (by decide)]
  have ht : qw s' T1 k = U.t1 k := by rw [vt, e1, iv, md, t1_eq]
  refine ⟨fun _ => ?_, fun _ => ht, fun _ => ?_, fun _ _ => ?_, fun j hj hj' => ?_,
    fun j hj => absurd hj (by omega), fun h => absurd h (by decide)⟩
  · rw [vr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact p0 (le_refl _)
  · have mv0 : fq s MV k = U.M 0 k := mv 0 (by decide)
    rw [vs, e1, iv, md, ← t1_eq, mv0, show 2 - 1 = 1 from rfl, W_sum1]
  · rw [vn, W_nxt, h0, h1, nb, px 1 (le_refl _) (by decide), px' 1 (le_refl _) (by decide)]
  · rw [hfq]; exact px j (by omega) hj'

/-- Piece 13. -/
theorem step13 (U : UIn) {s : State} (hB : Base U s) (hP : Prog U 13 s) :
    WP isa (.block (piece 13)) s fun s' => Prog U 14 s' ∧ VOut s s' := by
  refine (piece13_ok s hB.frame).mono fun s' ⟨hk, hv⟩ => ?_
  have key : ∀ k, k < 4 → qw s' SUM k = (U.W k).sum 13 ∧
      fq s' (XV + 32 * 11) k = (U.W k).sum 13 &&& wd (2 ^ 30 - 1) ∧
      fq s' (XV + 32 * 12) k = (U.W k).sum 13 >>> 30 := by
    intro k hk4
    obtain ⟨-, -, -, -, mk, -, -, -, -, mv⟩ := hB.lanes k hk4
    obtain ⟨-, p1, ps, pn, -, -, -⟩ := hP k hk4
    obtain ⟨vs, v11, v12, -, -⟩ := hv k hk4
    have hs : (U.W k).sum 13 = qw s SUM k >>> 30 + (0 + mulS (qw s T1 k) (fq s (MV + 32 * 12) k) + qw s NXT k) := by
      rw [W_sum2 U k 11, W_pp13, ps (by decide), pn (by decide) (by decide), p1 (by decide), mv 12 (by decide)]
    exact ⟨by rw [vs, hs], by rw [v11, hs, mk], by rw [v12, hs]⟩
  refine ⟨fun k hk4 => ?_, hk, fun o k hk4 ho ho' => ?_, fun r k hk4 a1 a2 a3 _ _ a6 _ _ _ => ?_⟩
  · obtain ⟨p0, p1, -, -, -, pl, -⟩ := hP k hk4
    obtain ⟨-, -, -, hr, hm⟩ := hv k hk4
    obtain ⟨ks, k11, k12⟩ := key k hk4
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => by rw [ks], fun _ h => absurd h (by decide),
      fun j hj hj' => absurd hj' (by omega), fun j hj hj' => ?_, fun _ => k12⟩
    · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact p0 (by decide)
    · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact p1 (by decide)
    · rcases Nat.lt_or_ge j 11 with h | h
      · rw [hm _ (.inl (by omega)) (by simp only [XV]; omega)]; exact pl j (by omega) hj'
      · rw [show j = 11 by omega]; exact k11
  · exact (hv k hk4).2.2.2.2 o (by simp only [XV] at ho ⊢; omega) ho'
  · exact (hv k hk4).2.2.2.1 r a1 a2 a3 a6

/-- Each piece of the update. -/
theorem upd_step (U : UIn) {s : State} (hB : Base U s) {p : Nat} (hp : p < 14) (hP : Prog U p s) :
    WP isa (.block (piece p)) s fun s' => Base U s' ∧ Prog U (p + 1) s' ∧ VOut s s' := by
  have h : WP isa (.block (piece p)) s fun s' => Prog U (p + 1) s' ∧ VOut s s' := by
    rcases Nat.lt_or_ge p 2 with h2 | h2
    · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact step0 U hB hP
      · exact step1 U hB hP
    · rcases Nat.lt_or_ge p 13 with h13 | h13
      · exact stepMid U hB h2 h13 hP
      · rw [show p = 13 by omega] at hP ⊢; exact step13 U hB hP
  exact h.mono fun s' ⟨hp', hv⟩ => ⟨hB.of hv, hp', hv⟩

/-! ## Work between the pieces -/

/-- What the scalar work between the pieces leaves: the vector registers, the frame's slots from
`BIASV` (the update's constants and limbs), `rdi` and the regions. -/
structure SKeep (s s' : State) : Prop where
  xmm : s'.xmm = s.xmm
  ymmHi : s'.ymmHi = s.ymmHi
  slots : ∀ o k, BIASV ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k
  rdi : s'.gpr .rdi = s.gpr .rdi
  wr : s'.wr = s.wr

theorem SKeep.of_mem {s s' : State} (xmm : s'.xmm = s.xmm) (ymmHi : s'.ymmHi = s.ymmHi) (mem : s'.mem = s.mem)
    (rdi : s'.gpr .rdi = s.gpr .rdi) (wr : s'.wr = s.wr) : SKeep s s' :=
  ⟨xmm, ymmHi, fun o k _ _ => by simp only [fq, mem, rdi], rdi, wr⟩

theorem SKeep.trans {s t u : State} (h : SKeep s t) (h' : SKeep t u) : SKeep s u :=
  ⟨h'.xmm.trans h.xmm, h'.ymmHi.trans h.ymmHi, fun o k a b => (h'.slots o k a b).trans (h.slots o k a b),
    h'.rdi.trans h.rdi, h'.wr.trans h.wr⟩

theorem qw_of_skeep {s s' : State} (h : SKeep s s') (r : XReg) (k : Nat) : qw s' r k = qw s r k := by
  simp only [qw, State.lane, h.xmm, h.ymmHi]

theorem Base.of_skeep {U : UIn} {s s' : State} (hB : Base U s) (h : SKeep s s') : Base U s' := by
  obtain ⟨⟨r, hr, hc, hl⟩, hl'⟩ := hB
  refine ⟨⟨r, by rw [h.wr]; exact hr, by rw [h.rdi]; exact hc, hl⟩, fun k hk => ?_⟩
  simp only [qw_of_skeep h]
  obtain ⟨a, b, c, d, e, f, g, i, j, m⟩ := hl' k hk
  refine ⟨a, b, c, d, e, ?_, ?_, ?_, ?_, fun j' hj' => ?_⟩
  · rw [h.slots _ _ (by decide) (by decide)]; exact f
  · rw [h.slots _ _ (by decide) (by decide)]; exact g
  · rw [h.slots _ _ (by decide) (by decide)]; exact i
  · rw [h.slots _ _ (by decide) (by decide)]; exact j
  · rw [h.slots _ _ (by simp only [BIASV, MV]; omega) (by simp only [MV]; omega)]; exact m j' hj'

theorem Prog.of_skeep {U : UIn} {p : Nat} {s s' : State} (hP : Prog U p s) (h : SKeep s s') : Prog U p s' := by
  intro k hk
  obtain ⟨a, b, c, d, e, f, g⟩ := hP k hk
  have hs : ∀ j, j < 13 → fq s' (XV + 32 * j) k = fq s (XV + 32 * j) k := fun j hj =>
    h.slots _ _ (by simp only [BIASV, XV]; omega) (by simp only [XV]; omega)
  simp only [qw_of_skeep h]
  exact ⟨a, b, c, d, fun j h1 h2 => by rw [hs j h2]; exact e j h1 h2,
    fun j h1 h2 => by rw [hs j (by omega)]; exact f j h1 h2, fun h1 => by rw [hs 12 (by decide)]; exact g h1⟩

/-- An 8-byte slot below the limbs, or above them, is kept by a piece. -/
theorem VOut.sl64 {s s' : State} (h : VOut s s') {o : Nat} (ho : o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o)
    (ho' : o < 2 ^ 32) : sl s'.mem (s'.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64 := by
  have e := h.2.1 o 0 (by decide) ho ho'
  have q : ∀ t : State, fq t o 0 = sl t.mem (t.gpr .rdi) o 64 := fun t => by
    simp only [fq, qword256, sl]
    have := readW_extract t.mem (t.gpr .rdi + BitVec.ofNat 64 o) (w := 256) (k := 0) (n := 8) (by decide)
    simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
  rw [← q, ← q, e]

/-! ## The matrix into the lanes -/

/-- `s'` is `s` with the low quadwords `i < 2` of `ymm d` set to `f i`, its high half zero. -/
def VSet128 (s s' : State) (d : XReg) (f : Nat → BitVec 64) : Prop :=
  ∃ lo hi : BitVec 128, s' = s.setV .l128 d lo hi ∧ ∀ i, i < 2 → qword lo i = f i

theorem VSet128.qw_eq {s s' : State} {d : XReg} {f : Nat → BitVec 64} (h : VSet128 s s' d f) (r : XReg)
    {k : Nat} (hk : k < 4) : qw s' r k = if r = d then (if k < 2 then f k else 0) else qw s r k := by
  obtain ⟨lo, hi, rfl, hv⟩ := h
  rw [qw_setV128]
  split
  · rcases cases4 hk with rfl | rfl | rfl | rfl
    · exact hv 0 (by decide)
    · exact hv 1 (by decide)
    · rfl
    · rfl
  · rfl

theorem VSet128.keep {s s' : State} {d : XReg} {f : Nat → BitVec 64} (h : VSet128 s s' d f) : VKeep s s' := by
  obtain ⟨lo, hi, rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qw_lo {s : State} (r : XReg) {i : Nat} (hi : i < 2) : qword (s.lane r 0) i = qw s r i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

theorem vs128_movq (s : State) (d : XReg) (g : Reg) :
    VSet128 s ((VOp.vmovq d g).exec s) d fun i => if i = 0 then s.gpr g else 0 := by
  refine ⟨_, 0, rfl, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _

theorem vs128_bin (s : State) (op : VBinOp) (d a b : XReg) {f : Nat → BitVec 64}
    (hv : ∀ i, i < 2 → qword (op.sse.eval (s.lane a 0) (s.lane b 0)) i = f i) :
    VSet128 s ((VOp.vbin op .l128 d a b).exec s) d f :=
  ⟨_, op.sse.eval (s.lane a 1) (s.lane b 1), rfl, hv⟩

theorem wp_vs128 {o : VOp} {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {f : Nat → BitVec 64}
    (hv : VSet128 s (o.exec s) d f) (k : ∀ s', VSet128 s s' d f → WP isa (.block is) s' Q) :
    WP isa (.block (.vop o :: is)) s Q := VG.X86_64.Steps.WP.cons rfl (k _ hv)

theorem vs128_unpl (s : State) (d a b : XReg) :
    VSet128 s ((VOp.vbin .vpunpcklqdq .l128 d a b).exec s) d fun i => if i = 0 then qw s a 0 else qw s b 0 :=
  vs128_bin s _ d a b fun i hi => by
    simp only [reduceVBinOpSse]; rw [qword_punpcklqdq _ _ hi, qw_lo a (by decide), qw_lo b (by decide)]

theorem vs128_add (s : State) (d a b : XReg) :
    VSet128 s ((VOp.vbin .vpaddq .l128 d a b).exec s) d fun i => qw s a i + qw s b i :=
  vs128_bin s _ d a b fun i hi => by rw [add_lane _ _ _ hi, qw_lo a hi, qw_lo b hi]

theorem ex128_muldqM (s : State) (d a : XReg) (m : MemOp) (hin : InRegions (s.rd ++ s.wr) (s.ea m) 16) :
    ∃ s', exec (.vbinLoad .vpmuldq .l128 d a m) s = some s' ∧
      VSet128 s s' d fun i => mulS (qw s a i) (qword (s.mem.readW (s.ea m) 128) i) := by
  refine ⟨s.setV .l128 d (VBinOp.vpmuldq.sse.eval (s.lane a 0) (s.mem.readW (s.ea m) 128)) 0,
    by simp only [reduceExec, State.load128, hin, ite_true, Option.map_some], _, _, rfl, fun i hi => ?_⟩
  rw [mul_lane _ rfl _ _ _ hi, qw_lo a hi]

theorem vs_ins (s : State) (d a : XReg) :
    VSet s ((VOp.vinserti128 d a a 1).exec s) d fun k => qw s a (k % 2) := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> rfl

theorem vs_sllq (s : State) (d a : XReg) {n : BitVec 8} (hn : n.toNat < 64) :
    VSet s ((VOp.vshift .psllq .l256 d a n).exec s) d fun k => qw s a k <<< n.toNat := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> exact qword_psllq _ hn (by decide)

/-- Quadword `i` of a 16-byte slot is the 8-byte slot `o + 8 i`. -/
theorem qword_sl128 (m : Mem) (sp : Addr) (o : Nat) {i : Nat} (hi : i < 2) :
    qword (sl m sp o 128) i = sl m sp (o + 8 * i) 64 := by
  unfold sl qword
  have := readW_extract m (sp + BitVec.ofNat 64 o) (k := 8 * i) (n := 8) (w := 128) (by omega)
  rw [show 8 * (8 * i) = 64 * i by omega, show 8 * 8 = 64 by rfl] at this
  rw [this, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem matCode_eq : matCode =
    [.vop (.vmovq XX .r15), .vop (.vmovq RR .rax), vbin128 .vpunpcklqdq XX XX RR,
      .vop (.vmovq YY .r13), .vop (.vmovq RR .r14), vbin128 .vpunpcklqdq YY YY RR,
      vbin128M .vpmuldq PP XX (fr CA), vbin128M .vpmuldq QQ YY (fr CB), vbin128 .vpaddq PP PP QQ,
      vbin128M .vpmuldq RR XX (fr CAS), vbin128M .vpmuldq QQ YY (fr CBS), vbin128 .vpaddq RR RR QQ,
      .vop (.vinserti128 PP PP PP 1), .vop (.vinserti128 RR RR RR 1),
      vshift .psllq LO0 PP 9, vbin .vpand LO0 LO0 MASK, vshift .psrlq HI0 PP 21,
      vshift .psllq LO1 RR 9, vbin .vpand LO1 LO1 MASK, vshift .psrlq HI1 RR 21] := by decide

/-- The matrix's entries in lane `k`, from `u₂, q₂` (`r15`, `rax`), `v₂, r₂` (`r13`, `r14`) and the first
group's columns at the frame: `(M₁₁, M₂₂)` and `(M₁₂, M₂₁)` by `i = k mod 2`. -/
def matE (s : State) (c d : Nat) (i : Nat) : BitVec 64 :=
  mulS (if i = 0 then s.gpr .r15 else s.gpr .rax) (sl s.mem (s.gpr .rdi) (c + 8 * i) 64) +
    mulS (if i = 0 then s.gpr .r13 else s.gpr .r14) (sl s.mem (s.gpr .rdi) (d + 8 * i) 64)

/-- The matrix into the lanes: each entry shifted to `2^60`, its low 30 bits and the rest. -/
theorem mat_ok (s : State) (hF : FrameOk s) :
    WP isa (.block matCode) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      qw s' LO0 k = matE s CA CB (k % 2) <<< 9 &&& qw s MASK k ∧ qw s' HI0 k = matE s CA CB (k % 2) >>> 21 ∧
      qw s' LO1 k = matE s CAS CBS (k % 2) <<< 9 &&& qw s MASK k ∧ qw s' HI1 k = matE s CAS CBS (k % 2) >>> 21 ∧
      ∀ r, r ≠ XX → r ≠ YY → r ≠ PP → r ≠ QQ → r ≠ RR → r ≠ LO0 → r ≠ HI0 → r ≠ LO1 → r ≠ HI1 →
        qw s' r k = qw s r k := by
  have hca := fr_rw hF (o := CA) (k := 16) (by decide)
  have hcb := fr_rw hF (o := CB) (k := 16) (by decide)
  have hcas := fr_rw hF (o := CAS) (k := 16) (by decide)
  have hcbs := fr_rw hF (o := CBS) (k := 16) (by decide)
  rw [matCode_eq]
  refine wp_vs128 (vs128_movq s XX .r15) fun t1 v1 => ?_
  refine wp_vs128 (vs128_movq t1 RR .rax) fun t2 v2 => ?_
  refine wp_vs128 (vs128_unpl t2 XX XX RR) fun t3 v3 => ?_
  refine wp_vs128 (vs128_movq t3 YY .r13) fun t4 v4 => ?_
  refine wp_vs128 (vs128_movq t4 RR .r14) fun t5 v5 => ?_
  refine wp_vs128 (vs128_unpl t5 YY YY RR) fun t6 v6 => ?_
  have k6 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans (v5.keep.trans v6.keep))))
  refine wp_ex (ex128_muldqM t6 PP XX _ (by rw [k6.rd, k6.wr, ea_eq k6.gpr]; exact hca)) fun t7 v7 => ?_
  have k7 := k6.trans v7.keep
  refine wp_ex (ex128_muldqM t7 QQ YY _ (by rw [k7.rd, k7.wr, ea_eq k7.gpr]; exact hcb)) fun t8 v8 => ?_
  refine wp_vs128 (vs128_add t8 PP PP QQ) fun t9 v9 => ?_
  have k9 := k7.trans (v8.keep.trans v9.keep)
  refine wp_ex (ex128_muldqM t9 RR XX _ (by rw [k9.rd, k9.wr, ea_eq k9.gpr]; exact hcas)) fun t10 v10 => ?_
  have k10 := k9.trans v10.keep
  refine wp_ex (ex128_muldqM t10 QQ YY _ (by rw [k10.rd, k10.wr, ea_eq k10.gpr]; exact hcbs)) fun t11 v11 => ?_
  refine wp_vs128 (vs128_add t11 RR RR QQ) fun t12 v12 => ?_
  refine wp_vs (vs_ins t12 PP PP) fun t13 v13 => ?_
  refine wp_vs (vs_ins t13 RR RR) fun t14 v14 => ?_
  refine wp_vs (vs_sllq t14 LO0 PP (n := 9) (by decide)) fun t15 v15 => ?_
  refine wp_vs (vs_and t15 LO0 LO0 MASK) fun t16 v16 => ?_
  refine wp_vs (vs_srlq t16 HI0 PP (n := 21) (by decide)) fun t17 v17 => ?_
  refine wp_vs (vs_sllq t17 LO1 RR (n := 9) (by decide)) fun t18 v18 => ?_
  refine wp_vs (vs_and t18 LO1 LO1 MASK) fun t19 v19 => ?_
  refine wp_vs (vs_srlq t19 HI1 RR (n := 21) (by decide)) fun t20 v20 => ?_
  have k20 := k10.trans (v11.keep.trans (v12.keep.trans (v13.keep.trans (v14.keep.trans (v15.keep.trans
    (v16.keep.trans (v17.keep.trans (v18.keep.trans (v19.keep.trans v20.keep)))))))))
  refine WP.block_nil ⟨k20, fun k hk => ?_⟩
  have hi : k % 2 < 4 := by omega
  have hi2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have rd : ∀ {t : State} (o : Nat), VKeep s t → t.mem.readW (t.ea (fr o)) 128 = sl s.mem (s.gpr .rdi) o 128 :=
    fun o h => by rw [h.mem, ea_eq h.gpr, ea_fr]; rfl
  have h0 : (0 : Nat) < 4 := by decide
  have g1 : t1.gpr = s.gpr := v1.keep.gpr
  have g3 : t3.gpr = s.gpr := (v1.keep.trans (v2.keep.trans v3.keep)).gpr
  have g4 : t4.gpr = s.gpr := (v1.keep.trans (v2.keep.trans (v3.keep.trans v4.keep))).gpr
  have e9 : (9 : BitVec 8).toNat = 9 := rfl
  have e21 : (21 : BitVec 8).toNat = 21 := rfl
  set_option linter.unusedSimpArgs false in
  simp only [v20.qw_eq _ hk, v19.qw_eq _ hk, v18.qw_eq _ hk, v17.qw_eq _ hk, v16.qw_eq _ hk, v15.qw_eq _ hk,
    v14.qw_eq _ hk, v13.qw_eq _ hk, v14.qw_eq _ hi, v13.qw_eq _ hi, v12.qw_eq _ hi, v11.qw_eq _ hi,
    v10.qw_eq _ hi, v9.qw_eq _ hi, v8.qw_eq _ hi, v7.qw_eq _ hi, v6.qw_eq _ hi, v5.qw_eq _ hi, v4.qw_eq _ hi,
    v3.qw_eq _ hi, v2.qw_eq _ hi, v1.qw_eq _ hi, v12.qw_eq _ hk, v11.qw_eq _ hk, v10.qw_eq _ hk, v9.qw_eq _ hk,
    v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk, v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk,
    v1.qw_eq _ hk, v5.qw_eq _ h0, v4.qw_eq _ h0, v3.qw_eq _ h0, v2.qw_eq _ h0, v1.qw_eq _ h0, g1, g3, g4, rd _ k6, rd _ k7, rd _ k9, rd _ k10, qword_sl128 _ _ _ hi2, e9,
    e21, hi2, Nat.reduceLT, ↓reduceIte, reduceCtorEq, PP, QQ, RR, XX, YY, LO0, LO1, HI0, HI1, MASK, true_and, matE]
  intro r q1 q2 q3 q4 q5 q6 q7 q8 q9
  simp only [q1, q2, q3, q4, q5, q6, q7, q8, q9, ↓reduceIte]


/-! ## The start's lanes -/

theorem ex_movqLoad (s : State) (d : XReg) (m : MemOp) (hin : InRegions (s.rd ++ s.wr) (s.ea m) 8) :
    ∃ s', exec (.vmovqLoad d m) s = some s' ∧
      VSet128 s s' d fun i => if i = 0 then s.mem.readW (s.ea m) 64 else 0 := by
  refine ⟨s.setV .l128 d ((0 : BitVec 64) ++ s.mem.readW (s.ea m) 64) 0,
    by simp only [reduceExec, State.load64, hin, ite_true, Option.map_some], _, 0, rfl, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _

theorem vs128_xor_self (s : State) (d a : XReg) :
    VSet128 s ((VOp.vbin .vpxor .l128 d a a).exec s) d fun _ => 0 :=
  vs128_bin s _ d a a fun i hi => by
    simp only [reduceVBinOpSse, XBinOp.eval, BitVec.xor_self]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [qword]

theorem vs_ins2 (s : State) (d a b : XReg) :
    VSet s ((VOp.vinserti128 d a b 1).exec s) d fun k => if k < 2 then qw s a k else qw s b (k - 2) := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> rfl

theorem vs_or (s : State) (d a b : XReg) :
    VSet s ((VOp.vbin .vpor .l256 d a b).exec s) d fun k => qw s a k ||| qw s b k :=
  vs_bin s .vpor d a b fun x y i _ => by
    simp only [reduceVBinOpSse, XBinOp.eval]; exact VG.Proof.Poly1305.X86_64.Avx2.qword_or x y i

theorem vs_perm0 (s : State) (d a : XReg) :
    VSet s ((VOp.vpermq d a 0).exec s) d fun _ => qw s a 0 := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  have e := VG.Proof.Poly1305.X86_64.Avx2.qword256_perm (s.ymm a) 0 hk
  rw [VG.Proof.Poly1305.X86_64.Avx2.qword256_eq, show VG.Proof.Poly1305.X86_64.Avx2.sel4 (0 : BitVec 8).toNat k = 0 by
    simp [VG.Proof.Poly1305.X86_64.Avx2.sel4], qword256_ymm _ _ (by decide)] at e
  rw [← e]
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> rfl

/-- Word `i` of `m`, `x`, `0`, `st` in the quadwords of `ymm d`, through `xmm0`, `xmm8`, `xmm1`. -/
def wordCode (d : XReg) (am ax ast : MemOp) : List Instr :=
  [.vmovqLoad .xmm0 am, .vmovqLoad .xmm8 ax, vbin128 .vpunpcklqdq .xmm0 .xmm0 .xmm8,
    .vmovqLoad .xmm1 ast, vbin128 .vpxor .xmm8 .xmm8 .xmm8, vbin128 .vpunpcklqdq .xmm1 .xmm8 .xmm1,
    .vop (.vinserti128 d .xmm0 .xmm1 1)]

set_option linter.unusedSimpArgs false in
theorem word_ok (s : State) (d : XReg) {am ax ast : MemOp}
    (hm : InRegions (s.rd ++ s.wr) (s.ea am) 8) (hx : InRegions (s.rd ++ s.wr) (s.ea ax) 8)
    (ht : InRegions (s.rd ++ s.wr) (s.ea ast) 8) :
    WP isa (.block (wordCode d am ax ast)) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      qw s' d k = (if k = 0 then s.mem.readW (s.ea am) 64 else if k = 1 then s.mem.readW (s.ea ax) 64
        else if k = 2 then 0 else s.mem.readW (s.ea ast) 64) ∧
      ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ≠ .xmm8 → r ≠ d → qw s' r k = qw s r k := by
  unfold wordCode
  refine wp_ex (ex_movqLoad s .xmm0 am hm) fun t1 v1 => ?_
  refine wp_ex (ex_movqLoad t1 .xmm8 ax (by rw [v1.keep.rd, v1.keep.wr, ea_eq v1.keep.gpr]; exact hx))
    fun t2 v2 => ?_
  have k2 := v1.keep.trans v2.keep
  refine wp_vs128 (vs128_unpl t2 .xmm0 .xmm0 .xmm8) fun t3 v3 => ?_
  have k3 := k2.trans v3.keep
  refine wp_ex (ex_movqLoad t3 .xmm1 ast (by rw [k3.rd, k3.wr, ea_eq k3.gpr]; exact ht)) fun t4 v4 => ?_
  refine wp_vs128 (vs128_xor_self t4 .xmm8 .xmm8) fun t5 v5 => ?_
  refine wp_vs128 (vs128_unpl t5 .xmm1 .xmm8 .xmm1) fun t6 v6 => ?_
  refine wp_vs (vs_ins2 t6 d .xmm0 .xmm1) fun t7 v7 => ?_
  have k7 := k3.trans (v4.keep.trans (v5.keep.trans (v6.keep.trans v7.keep)))
  refine WP.block_nil ⟨k7, fun k hk => ?_⟩
  have m1 : t1.mem.readW (t1.ea ax) 64 = s.mem.readW (s.ea ax) 64 := by rw [v1.keep.mem, ea_eq v1.keep.gpr]
  have m3 : t3.mem.readW (t3.ea ast) 64 = s.mem.readW (s.ea ast) 64 := by rw [k3.mem, ea_eq k3.gpr]
  have z : (0 : Nat) < 4 := by decide
  have o : (1 : Nat) < 4 := by decide
  refine ⟨?_, fun r q0 q1 q8 qd => ?_⟩
  · rw [v7.qw_eq _ hk, ite_eq_left rfl]
    rcases cases4 hk with rfl | rfl | rfl | rfl
    · simp only [v6.qw_eq _ z, v5.qw_eq _ z, v4.qw_eq _ z, v3.qw_eq _ z, v2.qw_eq _ z, v1.qw_eq _ z,
        reduceCtorEq, Nat.reduceLT, ↓reduceIte]
    · simp only [v6.qw_eq _ o, v5.qw_eq _ o, v4.qw_eq _ o, v3.qw_eq _ o, v2.qw_eq _ z, v1.qw_eq _ z, m1,
        reduceCtorEq, Nat.reduceLT, ↓reduceIte, Nat.one_ne_zero]
    · simp only [v6.qw_eq _ z, v5.qw_eq _ z, v4.qw_eq _ z, reduceCtorEq, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceEqDiff]
    · simp only [v6.qw_eq _ o, v5.qw_eq _ z, v4.qw_eq _ z, m3, reduceCtorEq, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceEqDiff, Nat.one_ne_zero]
  · simp only [v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk, v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk,
      v1.qw_eq _ hk, q0, q1, q8, qd, ↓reduceIte]

/-- A limb's tail: `xmm0` to slot `o`, its lane 0 to every lane of slot `mo`. -/
def limbTail (o mo : Nat) : List Instr :=
  [vstore (fr o) .xmm0, .vop (.vpermq .xmm1 .xmm0 0), vstore (fr mo) .xmm1]

/-- What a limb of the start leaves: `L k` at slot `o`, `L 0` in every lane of slot `mo`. -/
def LimbPost (s : State) (o mo : Nat) (L : Nat → BitVec 64) (s' : State) : Prop :=
  MKeep s s' ∧ ∀ k, k < 4 → fq s' o k = L k ∧ fq s' mo k = L 0 ∧
    (∀ o', (o' + 32 ≤ o ∨ o + 32 ≤ o') → (o' + 32 ≤ mo ∨ mo + 32 ≤ o') → o' < 2 ^ 32 → fq s' o' k = fq s o' k) ∧
    ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → qw s' r k = qw s r k

theorem tail_ok (s : State) (hF : FrameOk s) {o mo : Nat} (ho : o + 32 ≤ FRAME) (hmo : mo + 32 ≤ FRAME)
    (hap : o + 32 ≤ mo) :
    WP isa (.block (limbTail o mo)) s fun s' => MKeep s s' ∧ ∀ k, k < 4 →
      fq s' o k = qw s .xmm0 k ∧ fq s' mo k = qw s .xmm0 0 ∧
      (∀ o', (o' + 32 ≤ o ∨ o + 32 ≤ o') → (o' + 32 ≤ mo ∨ mo + 32 ≤ o') → o' < 2 ^ 32 → fq s' o' k = fq s o' k) ∧
      ∀ r, r ≠ .xmm1 → qw s' r k = qw s r k := by
  unfold limbTail
  have ho' : o + 32 ≤ 1280 := ho
  have hmo' : mo + 32 ≤ 1280 := hmo
  refine VG.X86_64.Steps.WP.cons (ex_store hF ho .xmm0) ?_
  generalize ht1 : setMem s _ = t1
  have g1 : t1.gpr = s.gpr := by rw [← ht1]; rfl
  refine wp_vs (vs_perm0 t1 .xmm1 .xmm0) fun t2 v2 => ?_
  have hF2 : FrameOk t2 := hF.of (v2.keep.gpr.trans g1) (by rw [v2.keep.wr, ← ht1]; rfl)
  refine VG.X86_64.Steps.WP.cons (ex_store hF2 hmo .xmm1) (WP.block_nil ?_)
  have k2 : MKeep s t2 := by
    subst ht1
    exact ⟨v2.keep.gpr, v2.keep.rd, v2.keep.wr, v2.keep.kreg, v2.keep.mxcsr, v2.keep.cf, v2.keep.zf, v2.keep.sf,
      v2.keep.of, v2.keep.syms, v2.keep.unknowns⟩
  refine ⟨⟨k2.gpr, k2.rd, k2.wr, k2.kreg, k2.mxcsr, k2.cf, k2.zf, k2.sf, k2.of, k2.syms, k2.unknowns⟩,
    fun k hk => ?_⟩
  have hm2 : t2.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) (s.ymm .xmm0) := by
    rw [v2.keep.mem, ← ht1]; rfl
  have q1 : ∀ r j, qw t1 r j = qw s r j := fun r j => by rw [← ht1, qw_setMem]
  have z : (0 : Nat) < 4 := by decide
  simp only [fq, mem_setMem, gpr_setMem, k2.gpr, hm2, qw_setMem]
  refine ⟨?_, ?_, fun o' h1 h2 h3 => ?_, fun r hr => ?_⟩
  · rw [sl_write _ _ _ (by decide) (by omega) (by omega) (by omega), sl_write_self256,
      qword256_ymm _ _ hk]
  · rw [sl_write_self256, qword256_ymm _ _ hk, v2.qw_eq _ hk, ite_eq_left rfl, q1]
  · rw [sl_write _ _ _ (by decide) (by omega) (by omega) (by omega),
      sl_write _ _ _ (by decide) (by omega) (by omega) (by omega)]
  · rw [v2.qw_eq _ hk, ite_eq_right hr, q1]

/-- A limb's head leaves `L k` in `xmm0` and every register but `xmm0`, `xmm1`. -/
def HeadPost (s : State) (L : Nat → BitVec 64) (s' : State) : Prop :=
  VKeep s s' ∧ ∀ k, k < 4 → qw s' .xmm0 k = L k ∧ ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → qw s' r k = qw s r k

theorem limb_compose {head : List Instr} {s : State} (hF : FrameOk s) {o mo : Nat} (ho : o + 32 ≤ FRAME)
    (hmo : mo + 32 ≤ FRAME) (hap : o + 32 ≤ mo) {L : Nat → BitVec 64}
    (hh : WP isa (.block head) s (HeadPost s L)) :
    WP isa (.block (head ++ limbTail o mo)) s (LimbPost s o mo L) := by
  apply WP.block_append
  refine hh.mono fun s1 ⟨k1, h1⟩ => ?_
  refine (tail_ok s1 (hF.of k1.gpr k1.wr) ho hmo hap).mono fun s2 ⟨k2, h2⟩ => ⟨?_, fun k hk => ?_⟩
  · exact ⟨k2.gpr.trans k1.gpr, k2.rd.trans k1.rd, k2.wr.trans k1.wr, k2.kreg.trans k1.kreg,
      k2.mxcsr.trans k1.mxcsr, k2.cf.trans k1.cf, k2.zf.trans k1.zf, k2.sf.trans k1.sf, k2.of.trans k1.of,
      k2.syms.trans k1.syms, k2.unknowns.trans k1.unknowns⟩
  · obtain ⟨a, b, c, d⟩ := h2 k hk
    refine ⟨by rw [a, (h1 k hk).1], by rw [b, (h1 0 (by decide)).1], fun o' p q r => ?_, fun r q0 q1 => ?_⟩
    · rw [c o' p q r]; simp only [fq, k1.mem, k1.gpr]
    · rw [d r q1, (h1 k hk).2 r q0 q1]

theorem head0_ok (s : State) (A : XReg) :
    WP isa (.block [vbin .vpand .xmm0 A MASK]) s (HeadPost s fun k => qw s A k &&& qw s MASK k) := by
  refine wp_vs (vs_and s .xmm0 A MASK) fun t1 v1 => WP.block_nil ⟨v1.keep, fun k hk => ?_⟩
  refine ⟨by rw [v1.qw_eq _ hk, ite_eq_left rfl], fun r q0 _ => by rw [v1.qw_eq _ hk, ite_eq_right q0]⟩

theorem headS_ok (s : State) (A : XReg) {sh : BitVec 8} (hsh : sh.toNat < 64) :
    WP isa (.block [vshift .psrlq .xmm0 A sh, vbin .vpand .xmm0 .xmm0 MASK]) s
      (HeadPost s fun k => qw s A k >>> sh.toNat &&& qw s MASK k) := by
  refine wp_vs (vs_srlq s .xmm0 A hsh) fun t1 v1 => ?_
  refine wp_vs (vs_and t1 .xmm0 .xmm0 MASK) fun t2 v2 => WP.block_nil ⟨v1.keep.trans v2.keep, fun k hk => ?_⟩
  refine ⟨?_, fun r q0 _ => by rw [v2.qw_eq _ hk, ite_eq_right q0, v1.qw_eq _ hk, ite_eq_right q0]⟩
  rw [v2.qw_eq _ hk, ite_eq_left rfl, v1.qw_eq _ hk, ite_eq_left rfl, v1.qw_eq _ hk,
    ite_eq_right (by decide : MASK ≠ .xmm0)]

theorem headO_ok (s : State) (A : XReg) {B : XReg} (hB : B ≠ .xmm0) {sh sh' : BitVec 8}
    (hsh : sh.toNat < 64) (hsh' : sh'.toNat < 64) :
    WP isa (.block [vshift .psrlq .xmm0 A sh, vshift .psllq .xmm1 B sh', vbin .vpor .xmm0 .xmm0 .xmm1,
      vbin .vpand .xmm0 .xmm0 MASK]) s
      (HeadPost s fun k => (qw s A k >>> sh.toNat ||| qw s B k <<< sh'.toNat) &&& qw s MASK k) := by
  refine wp_vs (vs_srlq s .xmm0 A hsh) fun t1 v1 => ?_
  refine wp_vs (vs_sllq t1 .xmm1 B hsh') fun t2 v2 => ?_
  refine wp_vs (vs_or t2 .xmm0 .xmm0 .xmm1) fun t3 v3 => ?_
  refine wp_vs (vs_and t3 .xmm0 .xmm0 MASK) fun t4 v4 =>
    WP.block_nil ⟨v1.keep.trans (v2.keep.trans (v3.keep.trans v4.keep)), fun k hk => ?_⟩
  have m0 : MASK ≠ .xmm0 := by decide
  have m1 : MASK ≠ .xmm1 := by decide
  refine ⟨?_, fun r q0 q1 => ?_⟩
  · simp only [v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, ↓reduceIte, m0, m1, hB,
      reduceCtorEq]
  · simp only [v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, q0, q1, ↓reduceIte]

theorem LimbPost.congr {s s' : State} {o mo : Nat} {L L' : Nat → BitVec 64} (h : LimbPost s o mo L s')
    (e : ∀ k, k < 4 → L k = L' k) : LimbPost s o mo L' s' := by
  obtain ⟨hk, h⟩ := h
  refine ⟨hk, fun k hk4 => ?_⟩
  obtain ⟨a, b, c, d⟩ := h k hk4
  exact ⟨by rw [a, e k hk4], by rw [b, e 0 (by decide)], c, d⟩

set_option linter.unusedSimpArgs false in
/-- Limb `j` of the start: `limbOf` of the words in `ymm2 … ymm7`, lane by lane, at the frame's `XV + 32 j`,
and lane 0's (the modulus's) in every lane at `MV + 32 j`. -/
theorem limbLanes_ok (s : State) (hF : FrameOk s) (hM : ∀ k, k < 4 → qw s MASK k = 0x3fffffff) {j : Nat}
    (hj : j < 13) :
    WP isa (.block (limbLanes j)) s
      (LimbPost s (XV + 32 * j) (MV + 32 * j) fun k => limbOf (fun i => qw s (vr (2 + i)) k) j) := by
  match j, hj with
  | 0, _ =>
    rw [show limbLanes 0 = [vbin .vpand .xmm0 .xmm2 MASK] ++ limbTail (XV + 32 * 0) (MV + 32 * 0) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (head0_ok s .xmm2)).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 1, _ =>
    rw [show limbLanes 1 = [vshift .psrlq .xmm0 .xmm2 30, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 1) (MV + 32 * 1) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headS_ok s .xmm2 (sh := 30) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 2, _ =>
    rw [show limbLanes 2 = [vshift .psrlq .xmm0 .xmm2 60, vshift .psllq .xmm1 .xmm3 4, vbin .vpor .xmm0 .xmm0 .xmm1, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 2) (MV + 32 * 2) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headO_ok s .xmm2 (B := .xmm3) (by decide) (sh := 60) (sh' := 4) (by decide) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 3, _ =>
    rw [show limbLanes 3 = [vshift .psrlq .xmm0 .xmm3 26, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 3) (MV + 32 * 3) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headS_ok s .xmm3 (sh := 26) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 4, _ =>
    rw [show limbLanes 4 = [vshift .psrlq .xmm0 .xmm3 56, vshift .psllq .xmm1 .xmm4 8, vbin .vpor .xmm0 .xmm0 .xmm1, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 4) (MV + 32 * 4) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headO_ok s .xmm3 (B := .xmm4) (by decide) (sh := 56) (sh' := 8) (by decide) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 5, _ =>
    rw [show limbLanes 5 = [vshift .psrlq .xmm0 .xmm4 22, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 5) (MV + 32 * 5) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headS_ok s .xmm4 (sh := 22) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 6, _ =>
    rw [show limbLanes 6 = [vshift .psrlq .xmm0 .xmm4 52, vshift .psllq .xmm1 .xmm5 12, vbin .vpor .xmm0 .xmm0 .xmm1, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 6) (MV + 32 * 6) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headO_ok s .xmm4 (B := .xmm5) (by decide) (sh := 52) (sh' := 12) (by decide) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 7, _ =>
    rw [show limbLanes 7 = [vshift .psrlq .xmm0 .xmm5 18, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 7) (MV + 32 * 7) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headS_ok s .xmm5 (sh := 18) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 8, _ =>
    rw [show limbLanes 8 = [vshift .psrlq .xmm0 .xmm5 48, vshift .psllq .xmm1 .xmm6 16, vbin .vpor .xmm0 .xmm0 .xmm1, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 8) (MV + 32 * 8) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headO_ok s .xmm5 (B := .xmm6) (by decide) (sh := 48) (sh' := 16) (by decide) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 9, _ =>
    rw [show limbLanes 9 = [vshift .psrlq .xmm0 .xmm6 14, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 9) (MV + 32 * 9) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headS_ok s .xmm6 (sh := 14) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 10, _ =>
    rw [show limbLanes 10 = [vshift .psrlq .xmm0 .xmm6 44, vshift .psllq .xmm1 .xmm7 20, vbin .vpor .xmm0 .xmm0 .xmm1, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 10) (MV + 32 * 10) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headO_ok s .xmm6 (B := .xmm7) (by decide) (sh := 44) (sh' := 20) (by decide) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 11, _ =>
    rw [show limbLanes 11 = [vshift .psrlq .xmm0 .xmm7 10, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 11) (MV + 32 * 11) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headS_ok s .xmm7 (sh := 10) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]
  | 12, _ =>
    rw [show limbLanes 12 = [vshift .psrlq .xmm0 .xmm7 40, vbin .vpand .xmm0 .xmm0 MASK] ++ limbTail (XV + 32 * 12) (MV + 32 * 12) by decide]
    refine (limb_compose hF (by decide) (by decide) (by decide) (headS_ok s .xmm7 (sh := 40) (by decide))).mono fun s' h => LimbPost.congr h ?_
    intro k hk
    simp only [limbOf, hM k hk, vr, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, and_true, and_false, true_and, false_and, BitVec.toNat_ofNat, BitVec.reduceToNat]

/-- Word `i` of lane `k`: of `m`, `x`, zero and `st`, at `rdi`. -/
def startW (C : Cfg) (s : State) (i k : Nat) : BitVec 64 :=
  if k = 0 then s.mem.readW (s.ea (wsm C (C.mo + 8 * i))) 64 else if k = 1 then s.mem.readW (s.ea (wsm C (C.x + 8 * i))) 64
  else if k = 2 then 0 else s.mem.readW (s.ea (wsm C (C.st + 8 * i))) 64

theorem vr_ne : ∀ i, i < 6 → vr (2 + i) ≠ .xmm0 ∧ vr (2 + i) ≠ .xmm1 ∧ vr (2 + i) ≠ .xmm8 ∧ vr (2 + i) ≠ MASK ∧
    ∀ i', i' < 6 → i' ≠ i → vr (2 + i') ≠ vr (2 + i) := by decide

/-- The words of the start, `ymm(2 + i)` for `i < n`. -/
theorem words_ok (C : Cfg) (s : State)
    (hrd : ∀ i, i < 6 → InRegions (s.rd ++ s.wr) (s.ea (wsm C (C.mo + 8 * i))) 8 ∧
      InRegions (s.rd ++ s.wr) (s.ea (wsm C (C.x + 8 * i))) 8 ∧ InRegions (s.rd ++ s.wr) (s.ea (wsm C (C.st + 8 * i))) 8) :
    ∀ n, n ≤ 6 → WP isa (.block ((List.range n).flatMap (wordLanes C))) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      (∀ i, i < n → qw s' (vr (2 + i)) k = startW C s i k) ∧
      ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ≠ .xmm8 → (∀ i, i < n → r ≠ vr (2 + i)) → qw s' r k = qw s r k
  | 0, _ => WP.block_nil ⟨VKeep.refl s, fun _ _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply WP.block_append
    refine (words_ok C s hrd n (by omega)).mono fun s1 ⟨k1, h1⟩ => ?_
    obtain ⟨am, ax, ast⟩ := hrd n (by omega)
    have e : wordLanes C n = wordCode (vr (2 + n)) (wsm C (C.mo + 8 * n)) (wsm C (C.x + 8 * n)) (wsm C (C.st + 8 * n)) :=
      rfl
    rw [e]
    have re : ∀ m : MemOp, s1.mem.readW (s1.ea m) 64 = s.mem.readW (s.ea m) 64 := fun m => by
      rw [k1.mem, ea_eq k1.gpr]
    have ri : ∀ m : MemOp, InRegions (s.rd ++ s.wr) (s.ea m) 8 → InRegions (s1.rd ++ s1.wr) (s1.ea m) 8 :=
      fun m h => by rw [k1.rd, k1.wr, ea_eq k1.gpr]; exact h
    refine (word_ok s1 (vr (2 + n)) (ri _ am) (ri _ ax) (ri _ ast)).mono fun s2 ⟨k2, h2⟩ =>
      ⟨k1.trans k2, fun k hk => ⟨fun i hi => ?_, fun r a b c d => ?_⟩⟩
    · obtain ⟨vn0, vn1, vn8, -, vd⟩ := vr_ne n (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · obtain ⟨vi0, vi1, vi8, -, -⟩ := vr_ne i (by omega)
        rw [(h2 k hk).2 _ vi0 vi1 vi8 (vd i (by omega) (by omega)), (h1 k hk).1 i h]
      · rw [(h2 k hk).1, re, re, re]; rfl
    · rw [(h2 k hk).2 r a b c (d n (by omega)), (h1 k hk).2 r a b c fun i hi => d i (by omega)]

theorem vr2_ne (i : Nat) : vr (2 + i) ≠ .xmm0 ∧ vr (2 + i) ≠ .xmm1 := by
  unfold vr; split <;> first | exact ⟨by decide, by decide⟩ | omega

/-- The limbs of the start, `j < n`. -/
theorem limbs_ok (s : State) (hF : FrameOk s) (hM : ∀ k, k < 4 → qw s MASK k = 0x3fffffff) :
    ∀ n, n ≤ 13 → WP isa (.block ((List.range n).flatMap limbLanes)) s fun s' => MKeep s s' ∧ ∀ k, k < 4 →
      (∀ j, j < n → fq s' (XV + 32 * j) k = limbOf (fun i => qw s (vr (2 + i)) k) j ∧
        fq s' (MV + 32 * j) k = limbOf (fun i => qw s (vr (2 + i)) 0) j) ∧
      (∀ o, (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → (o + 32 ≤ MV ∨ MV + 32 * 13 ≤ o) → o < 2 ^ 32 → fq s' o k = fq s o k) ∧
      ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → qw s' r k = qw s r k
  | 0, _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply WP.block_append
    refine (limbs_ok s hF hM n (by omega)).mono fun s1 ⟨k1, h1⟩ => ?_
    have hM1 : ∀ k, k < 4 → qw s1 MASK k = 0x3fffffff := fun k hk => by
      rw [(h1 k hk).2.2 _ (by decide) (by decide)]; exact hM k hk
    have hv : ∀ k, k < 4 → (fun i => qw s1 (vr (2 + i)) k) = fun i => qw s (vr (2 + i)) k := fun k hk =>
      funext fun i => (h1 k hk).2.2 _ (vr2_ne i).1 (vr2_ne i).2
    refine (limbLanes_ok s1 (hF.of k1.gpr k1.wr) hM1 (j := n) (by omega)).mono fun s2 ⟨k2, h2⟩ => ⟨?_, fun k hk => ?_⟩
    · exact ⟨k2.gpr.trans k1.gpr, k2.rd.trans k1.rd, k2.wr.trans k1.wr, k2.kreg.trans k1.kreg,
        k2.mxcsr.trans k1.mxcsr, k2.cf.trans k1.cf, k2.zf.trans k1.zf, k2.sf.trans k1.sf, k2.of.trans k1.of,
        k2.syms.trans k1.syms, k2.unknowns.trans k1.unknowns⟩
    obtain ⟨a, b, c, d⟩ := h2 k hk
    obtain ⟨a1, c1, d1⟩ := h1 k hk
    refine ⟨fun j hj => ?_, fun o p q r => ?_, fun r q0 q1 => by rw [d r q0 q1, d1 r q0 q1]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · rw [c _ (.inl (by simp only [XV]; omega)) (.inl (by simp only [XV, MV]; omega)) (by simp only [XV]; omega),
          c _ (.inr (by simp only [XV, MV]; omega)) (.inl (by simp only [MV]; omega)) (by simp only [MV]; omega)]
        exact a1 j h
      · rw [a, b]; dsimp only; rw [hv k hk, hv 0 (by decide)]; exact ⟨rfl, rfl⟩
    · rw [c o (by simp only [XV] at p ⊢; omega) (by simp only [MV] at q ⊢; omega) r]; exact c1 o p q r

theorem limbOf_congr {f g : Nat → BitVec 64} (h : ∀ i, i < 6 → f i = g i) {j : Nat} (hj : j < 13) :
    limbOf f j = limbOf g j := by
  unfold limbOf
  have h1 := h (30 * j / 64) (by omega)
  dsimp only
  split
  · rw [h1]
  · split
    · rename_i hc; rw [h1, h (30 * j / 64 + 1) hc.1]
    · rw [h1]

/-- The start's lanes: limb `j` of word `i` of each lane at the frame, and the modulus's in every lane. -/
theorem startLanes_ok (C : Cfg) (s : State) (hF : FrameOk s) (hM : ∀ k, k < 4 → qw s MASK k = 0x3fffffff)
    (hrd : ∀ i, i < 6 → InRegions (s.rd ++ s.wr) (s.ea (wsm C (C.mo + 8 * i))) 8 ∧
      InRegions (s.rd ++ s.wr) (s.ea (wsm C (C.x + 8 * i))) 8 ∧ InRegions (s.rd ++ s.wr) (s.ea (wsm C (C.st + 8 * i))) 8) :
    WP isa (.block ((List.range 6).flatMap (wordLanes C) ++ (List.range 13).flatMap limbLanes)) s fun s' =>
      MKeep s s' ∧ ∀ k, k < 4 →
        (∀ j, j < 13 → fq s' (XV + 32 * j) k = limbOf (fun i => startW C s i k) j ∧
          fq s' (MV + 32 * j) k = limbOf (fun i => startW C s i 0) j) ∧
        (∀ o, (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → (o + 32 ≤ MV ∨ MV + 32 * 13 ≤ o) → o < 2 ^ 32 →
          fq s' o k = fq s o k) ∧
        ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ≠ .xmm8 → (∀ i, i < 6 → r ≠ vr (2 + i)) → qw s' r k = qw s r k := by
  apply WP.block_append
  refine (words_ok C s hrd 6 (le_refl _)).mono fun s1 ⟨k1, h1⟩ => ?_
  have hM1 : ∀ k, k < 4 → qw s1 MASK k = 0x3fffffff := fun k hk => by
    rw [(h1 k hk).2 _ (by decide) (by decide) (by decide) (fun i hi => ((vr_ne i hi).2.2.2.1).symm)]
    exact hM k hk
  refine (limbs_ok s1 (hF.of k1.gpr k1.wr) hM1 13 (le_refl _)).mono fun s2 ⟨k2, h2⟩ => ⟨?_, fun k hk => ?_⟩
  · exact ⟨k2.gpr.trans k1.gpr, k2.rd.trans k1.rd, k2.wr.trans k1.wr, k2.kreg.trans k1.kreg,
      k2.mxcsr.trans k1.mxcsr, k2.cf.trans k1.cf, k2.zf.trans k1.zf, k2.sf.trans k1.sf, k2.of.trans k1.of,
      k2.syms.trans k1.syms, k2.unknowns.trans k1.unknowns⟩
  obtain ⟨a, c, d⟩ := h2 k hk
  refine ⟨fun j hj => ?_, fun o p q r => ?_, fun r q0 q1 q8 qv => ?_⟩
  · rw [(a j hj).1, (a j hj).2, limbOf_congr (fun i hi => (h1 k hk).1 i hi) hj,
      limbOf_congr (fun i hi => (h1 0 (by decide)).1 i hi) hj]
    exact ⟨rfl, rfl⟩
  · rw [c o p q r]; simp only [fq, k1.mem, k1.gpr]
  · rw [d r q0 q1, (h1 k hk).2 r q0 q1 q8 qv]

theorem vs_bcq (s : State) (d a : XReg) :
    VSet s ((VOp.vpbroadcastq .l256 d a).exec s) d fun _ => qw s a 0 := by
  refine ⟨_, _, rfl, fun k hk => ?_⟩
  rcases cases4 hk with rfl | rfl | rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _
  · exact qword_app0 _ _
  · exact qword_app1 _ _

/-- `bcast r d de` stores `r` to every lane of slot `d`, or (if `de`) to lanes 2 and 3 and zero to 0 and 1. -/
theorem bcast_ok (s : State) (hF : FrameOk s) (r : Reg) {d : Nat} (hd : d + 32 ≤ FRAME) (de : Bool) :
    WP isa (.block (bcast r d de)) s fun s' => MKeep s s' ∧ ∀ k, k < 4 →
      fq s' d k = (if de ∧ k < 2 then 0 else s.gpr r) ∧
      (∀ o, (o + 32 ≤ d ∨ d + 32 ≤ o) → o < 2 ^ 32 → fq s' o k = fq s o k) ∧
      ∀ x, x ≠ .xmm0 → x ≠ .xmm1 → qw s' x k = qw s x k := by
  have tail : ∀ t : State, VKeep s t → (∀ k, k < 4 → qw t .xmm0 k = (if de ∧ k < 2 then 0 else s.gpr r)) →
      (∀ x k, k < 4 → x ≠ .xmm0 → x ≠ .xmm1 → qw t x k = qw s x k) →
      WP isa (.block [vstore (fr d) .xmm0]) t fun s' => MKeep s s' ∧ ∀ k, k < 4 →
        fq s' d k = (if de ∧ k < 2 then 0 else s.gpr r) ∧
        (∀ o, (o + 32 ≤ d ∨ d + 32 ≤ o) → o < 2 ^ 32 → fq s' o k = fq s o k) ∧
        ∀ x, x ≠ .xmm0 → x ≠ .xmm1 → qw s' x k = qw s x k := by
    intro t kt ht hx
    have hd' : d + 32 ≤ 1280 := hd
    refine VG.X86_64.Steps.WP.cons (ex_store (hF.of kt.gpr kt.wr) hd .xmm0) (WP.block_nil ⟨?_, fun k hk => ?_⟩)
    · exact ⟨kt.gpr, kt.rd, kt.wr, kt.kreg, kt.mxcsr, kt.cf, kt.zf, kt.sf, kt.of, kt.syms, kt.unknowns⟩
    · simp only [fq, mem_setMem, gpr_setMem, kt.gpr, kt.mem, qw_setMem]
      refine ⟨by rw [sl_write_self256, qword256_ymm _ _ hk, ht k hk], fun o p q => ?_, fun x a b => hx x k hk a b⟩
      rw [sl_write _ _ _ (by decide) (by omega) (by omega) (by omega)]
  have z : (0 : Nat) < 4 := by decide
  cases de
  · rw [show bcast r d false = [.vop (.vmovq .xmm0 r), .vop (.vpbroadcastq .l256 .xmm0 .xmm0), vstore (fr d) .xmm0]
      from rfl]
    refine wp_vs128 (vs128_movq s .xmm0 r) fun t1 v1 => ?_
    refine wp_vs (vs_bcq t1 .xmm0 .xmm0) fun t2 v2 => ?_
    refine tail t2 (v1.keep.trans v2.keep) (fun k hk => ?_) (fun x k hk a b => ?_)
    · simp only [v2.qw_eq _ hk, v1.qw_eq _ z, ↓reduceIte, Nat.reduceLT, Bool.false_eq_true, false_and]
    · simp only [v2.qw_eq _ hk, v1.qw_eq _ hk, a, ↓reduceIte]
  · rw [show bcast r d true = [.vop (.vmovq .xmm0 r), .vop (.vpbroadcastq .l256 .xmm0 .xmm0),
      vbin128 .vpxor .xmm1 .xmm1 .xmm1, .vop (.vinserti128 .xmm0 .xmm1 .xmm0 1), vstore (fr d) .xmm0] from rfl]
    refine wp_vs128 (vs128_movq s .xmm0 r) fun t1 v1 => ?_
    refine wp_vs (vs_bcq t1 .xmm0 .xmm0) fun t2 v2 => ?_
    refine wp_vs128 (vs128_xor_self t2 .xmm1 .xmm1) fun t3 v3 => ?_
    refine wp_vs (vs_ins2 t3 .xmm0 .xmm1 .xmm0) fun t4 v4 => ?_
    refine tail t4 (v1.keep.trans (v2.keep.trans (v3.keep.trans v4.keep))) (fun k hk => ?_) (fun x k hk a b => ?_)
    · rw [v4.qw_eq _ hk, ite_eq_left rfl]
      rcases cases4 hk with rfl | rfl | rfl | rfl
      · simp only [v3.qw_eq _ z, ↓reduceIte, Nat.reduceLT, and_self]
      · simp only [v3.qw_eq _ (by decide : (1 : Nat) < 4), ↓reduceIte, Nat.reduceLT, and_self]
      · simp only [v3.qw_eq _ z, v2.qw_eq _ z, v1.qw_eq _ z, ↓reduceIte, Nat.reduceLT, Nat.reduceSub, reduceCtorEq,
          and_false]
      · simp only [v3.qw_eq _ (by decide : (1 : Nat) < 4), v2.qw_eq _ (by decide : (1 : Nat) < 4), v1.qw_eq _ z,
          ↓reduceIte, Nat.reduceLT, Nat.reduceSub, reduceCtorEq, and_false]
    · simp only [v4.qw_eq _ hk, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, a, b, ↓reduceIte]

/-! ## The first group's matrix's columns -/

theorem ex_store128 {s : State} (h : FrameOk s) {o : Nat} (hk : o + 16 ≤ FRAME) (r : XReg) :
    exec (.vmovdquStore .l128 (fr o) r) s =
      some (setMem s (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) (s.xmm r))) := by
  have hw := fr_wr h hk
  rw [ea_fr] at hw
  simp only [reduceExec, State.store128, ea_fr, hw, ite_true]
  rfl

theorem vs128_shuf4e (s : State) (d a : XReg) :
    VSet128 s ((VOp.vpshufd .l128 d a 0x4e).exec s) d fun i => qw s a (1 - i) :=
  ⟨_, shufDwords (s.lane a 1) 0x4e, rfl, fun i hi => by rw [qword_shuf4e _ hi, qw_lo a (by omega)]⟩

theorem sl_write128 (m : Mem) (sp : Addr) (o : Nat) (v : BitVec 128) {i : Nat} (hi : i < 2) :
    sl (m.writeW (sp + BitVec.ofNat 64 o) v) sp (o + 8 * i) 64 = qword v i := by
  rw [← qword_sl128 _ _ _ hi]
  unfold sl
  rw [Mem.readW_writeW_self _ _ 16 v (by decide)]

theorem qword_xmm (s : State) (r : XReg) {i : Nat} (hi : i < 2) : qword (s.xmm r) i = qw s r i :=
  qw_lo r hi

set_option linter.unusedSimpArgs false in
/-- A column of the first group's matrix: `[a, b]` to slot `d` and `[b, a]` to slot `ds`. -/
theorem col_ok (s : State) (hF : FrameOk s) {a b d ds : Nat} (ha : a + 8 ≤ FRAME) (hb : b + 8 ≤ FRAME)
    (hd : d + 16 ≤ FRAME) (hds : ds + 16 ≤ FRAME) (hap : d + 16 ≤ ds) (hra : a + 8 ≤ d ∨ ds + 16 ≤ a)
    (hrb : b + 8 ≤ d ∨ ds + 16 ≤ b) :
    WP isa (.block [.vmovqLoad XX (fr a), .vmovqLoad YY (fr b), vbin128 .vpunpcklqdq XX XX YY,
      .vmovdquStore .l128 (fr d) XX, .vop (.vpshufd .l128 XX XX 0x4e), .vmovdquStore .l128 (fr ds) XX]) s
      fun s' => MKeep s s' ∧
        (∀ i, i < 2 → sl s'.mem (s'.gpr .rdi) (d + 8 * i) 64 =
          sl s.mem (s.gpr .rdi) (if i = 0 then a else b) 64 ∧
          sl s'.mem (s'.gpr .rdi) (ds + 8 * i) 64 = sl s.mem (s.gpr .rdi) (if i = 0 then b else a) 64) ∧
        (∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ d ∨ d + 16 ≤ o) → (o + n / 8 ≤ ds ∨ ds + 16 ≤ o) →
          sl s'.mem (s'.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) ∧
        ∀ r k, k < 4 → r ≠ XX → r ≠ YY → qw s' r k = qw s r k := by
  have ha' : a + 8 ≤ 1280 := ha
  have hb' : b + 8 ≤ 1280 := hb
  have hd' : d + 16 ≤ 1280 := hd
  have hds' : ds + 16 ≤ 1280 := hds
  refine wp_ex (ex_movqLoad s XX _ (fr_rw hF ha)) fun t1 v1 => ?_
  refine wp_ex (ex_movqLoad t1 YY _ (by rw [v1.keep.rd, v1.keep.wr, ea_eq v1.keep.gpr]; exact fr_rw hF hb))
    fun t2 v2 => ?_
  refine wp_vs128 (vs128_unpl t2 XX XX YY) fun t3 v3 => ?_
  have k3 := v1.keep.trans (v2.keep.trans v3.keep)
  refine VG.X86_64.Steps.WP.cons (ex_store128 (hF.of k3.gpr k3.wr) hd XX) ?_
  generalize ht4 : setMem t3 _ = t4
  have g4 : t4.gpr = s.gpr := by rw [← ht4, gpr_setMem, k3.gpr]
  refine wp_vs128 (vs128_shuf4e t4 XX XX) fun t5 v5 => ?_
  have hF5 : FrameOk t5 := hF.of (v5.keep.gpr.trans g4) (by rw [v5.keep.wr, ← ht4]; exact k3.wr)
  refine VG.X86_64.Steps.WP.cons (ex_store128 hF5 hds XX) (WP.block_nil ?_)
  have k5 : MKeep s t5 := by
    subst ht4
    exact ⟨v5.keep.gpr.trans k3.gpr, v5.keep.rd.trans k3.rd, v5.keep.wr.trans k3.wr, v5.keep.kreg.trans k3.kreg,
      v5.keep.mxcsr.trans k3.mxcsr, v5.keep.cf.trans k3.cf, v5.keep.zf.trans k3.zf, v5.keep.sf.trans k3.sf,
      v5.keep.of.trans k3.of, v5.keep.syms.trans k3.syms, v5.keep.unknowns.trans k3.unknowns⟩
  have hm5 : t5.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 d) (t3.xmm XX) := by
    rw [v5.keep.mem, ← ht4, mem_setMem, k3.mem, k3.gpr]
  have q4 : ∀ r k, qw t4 r k = qw t3 r k := fun r k => by rw [← ht4, qw_setMem]
  have z : (0 : Nat) < 4 := by decide
  have o1 : (1 : Nat) < 4 := by decide
  have rda : t1.mem.readW (t1.ea (fr b)) 64 = sl s.mem (s.gpr .rdi) b 64 := by
    rw [v1.keep.mem, ea_eq v1.keep.gpr, ea_fr]; rfl
  have rd0 : s.mem.readW (s.ea (fr a)) 64 = sl s.mem (s.gpr .rdi) a 64 := by rw [ea_fr]; rfl
  refine ⟨⟨k5.gpr, k5.rd, k5.wr, k5.kreg, k5.mxcsr, k5.cf, k5.zf, k5.sf, k5.of, k5.syms, k5.unknowns⟩,
    fun i hi => ?_, fun o n hn hl ho ho' => ?_, fun r k hk q1 q2 => ?_⟩
  · simp only [mem_setMem, gpr_setMem, k5.gpr, hm5]
    rw [sl_write128 _ _ _ _ hi, sl_write _ _ _ (by decide) (by omega) (by omega) (by omega),
      sl_write128 _ _ _ _ hi, qword_xmm _ _ hi, qword_xmm _ _ hi, v5.qw_eq _ (by omega), q4]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [v3.qw_eq _ z, v3.qw_eq _ o1, v2.qw_eq _ z, v2.qw_eq _ o1, v1.qw_eq _ z, rda, rd0, ↓reduceIte,
        Nat.reduceLT, Nat.sub_zero, Nat.reduceSub, reduceCtorEq, XX, YY, Nat.one_ne_zero, and_self]
    · simp only [v3.qw_eq _ z, v3.qw_eq _ o1, v2.qw_eq _ z, v2.qw_eq _ o1, v1.qw_eq _ z, rda, rd0, ↓reduceIte,
        Nat.reduceLT, Nat.sub_self, Nat.reduceSub, reduceCtorEq, XX, YY, Nat.one_ne_zero, and_self]
  · simp only [mem_setMem, gpr_setMem, k5.gpr, hm5]
    rw [sl_write _ _ _ hn (by omega) (by omega) (by omega), sl_write _ _ _ hn (by omega) (by omega) (by omega)]
  · simp only [qw_setMem, v5.qw_eq _ hk, q4, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, q1, q2, ↓reduceIte]

/-! ## The update's result -/

/-- After the update, the limbs at the frame are the lane's limbs out (`LIn.out`): words `0 … 11`,
and the top read by its low 32 bits. -/
theorem upd_out (U : UIn) {s : State} (hP : Prog U 14 s) {k : Nat} (hk : k < 4) {L : LIn}
    (hO : (U.W k).Of L) (hs : L.Small) :
    (∀ j, j < 12 → fq s (XV + 32 * j) k = wd (L.out j)) ∧
      lo32 (fq s (XV + 32 * 12) k) = BitVec.ofInt 32 (L.out 12) := by
  have hf := LIn.fits_of hs
  obtain ⟨-, -, -, -, -, pl, pt⟩ := hP k hk
  exact ⟨fun j hj => by rw [pl j (by omega) hj, LW.out_eq hO hf hj], by rw [pt rfl, LW.top_eq hO hf]⟩

/-- In the lanes of `d` and `e`, where the code's `-1/m mod 2^30` is `inv`, the limbs out are
`(n X + n' Y + t M) / 2^60`. -/
theorem de_value (U : UIn) {k : Nat} {L : LIn} (hO : (U.W k).Of L) (hs : L.Small) {inv : Int}
    (hi : 0 ≤ inv ∧ inv < 2 ^ 30) (hm : inv * L.m 0 % 2 ^ 30 = 2 ^ 30 - 1) (hinv : U.inv k = wd inv)
    (hmde : U.mde k = wd (2 ^ 30 - 1)) :
    (2 ^ 30) ^ 2 * val L.out =
      (L.lo + 2 ^ 30 * L.hi) * val L.x + (L.lo' + 2 ^ 30 * L.hi') * val L.y + (L.t₀ + 2 ^ 30 * L.t₁) * val L.m := by
  have hf := LIn.fits_of hs
  have hT0 : (U.W k).T0 = mulU ((U.W k).pp 0 + wd (2 ^ 62)) (wd inv) &&& wd (2 ^ 30 - 1) := by
    show U.t0 k = _
    rw [UIn.t0, W_pp0, W_pp0', hinv, hmde]
  have hT1 : (U.W k).T1 = mulU ((U.W k).sum 0 >>> 30 + ((U.W k).pp 1 + (U.W k).nxt 0)) (wd inv) &&&
      wd (2 ^ 30 - 1) := by
    show U.t1 k = _
    rw [t1_eq, hinv, hmde]
  obtain ⟨c0, c1⟩ := cols_div hO hf hi hm hT0 hT1
  exact L.value c0 c1

end VG.Proof.Weierstrass.X86_64.Inv30
