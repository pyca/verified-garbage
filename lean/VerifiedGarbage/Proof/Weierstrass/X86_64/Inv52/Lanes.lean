module

public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym
public import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
public import VerifiedGarbage.Proof.Framework.X86_64.Steps

/-!
# The P-384 IFMA inversion on x86-64: vector instructions lane by lane

The update of the lanes runs `EVEX.256` instructions only, each writing one
register (`setVy`). `VSet s s' d f` says that `s'` is `s` with quadword `k`
of register `d` set to `f k`; each instruction of the update gives one
(`vs_*`), and a register's quadwords are read through it (`VSet.qv_eq`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy qword256_madd qword256_lanes qword_lane256 gpr_setVy)
open VG.Proof.Poly1305.X86_64.Avx2 (qword_paddq qword_and qword256_perm sel4 qword256_cat)
open VG.Proof.X25519.X86_64.Ifma (mad52 qword_psubq qword_xor)
open VG.Proof.P256.X86_64.Ifma (qword_sraq)

/-- `s'` is `s` with quadword `k` of `d` set to `f k`. -/
def VSet (s s' : State) (d : VReg) (f : Nat → BitVec 64) : Prop :=
  ∃ v : BitVec 256, s' = s.setVy d v ∧ ∀ k, k < 4 → qword256 v k = f k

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

theorem VKeep.setVy (s : State) (d : VReg) (v : BitVec 256) : VKeep s (s.setVy d v) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace VSet

variable {s s' : State} {d : VReg} {f : Nat → BitVec 64}

theorem qv_eq (h : VSet s s' d f) (r : VReg) {k : Nat} (hk : k < 4) :
    qv s' r k = if r = d then f k else qv s r k := by
  obtain ⟨v, rfl, hv⟩ := h
  rw [qv_setVy, hv k hk]

theorem qv_hit (h : VSet s s' d f) {k : Nat} (hk : k < 4) : qv s' d k = f k := by
  rw [h.qv_eq d hk]; exact ite_eq_left_iff.mpr fun h => absurd rfl h

theorem qv_other (h : VSet s s' d f) {r : VReg} (hr : r ≠ d) {k : Nat} (hk : k < 4) : qv s' r k = qv s r k := by
  rw [h.qv_eq r hk]; exact ite_eq_right_iff.mpr fun h => absurd h hr

theorem keep (h : VSet s s' d f) : VKeep s s' := by
  obtain ⟨v, rfl, -⟩ := h
  exact VKeep.setVy s d v

end VSet

/-! ## Each instruction -/

theorem qword256_lanewise {g : BitVec 128 → BitVec 128 → BitVec 128} {op : BitVec 64 → BitVec 64 → BitVec 64}
    (hg : ∀ x y i, i < 2 → qword (g x y) i = op (qword x i) (qword y i)) (a b : BitVec 256) {k : Nat}
    (hk : k < 4) : qword256 (lanes256 g a b) k = op (qword256 a k) (qword256 b k) := by
  rw [qword256_lanes _ _ _ hk, hg _ _ _ (Nat.mod_lt _ (by decide)), qword_lane256, qword_lane256]

theorem vs_bin (s : State) (op : EBinOp) (d a b : VReg) {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hg : ∀ x y i, i < 2 → qword (op.sse.eval x y) i = f (qword x i) (qword y i)) :
    VSet s ((EOp.bin op d a b).exec s) d fun k => f (qv s a k) (qv s b k) :=
  ⟨_, rfl, fun _ hk => qword256_lanewise hg _ _ hk⟩

theorem vs_add (s : State) (d a b : VReg) :
    VSet s ((EOp.bin .vpaddq d a b).exec s) d fun k => qv s a k + qv s b k :=
  vs_bin s .vpaddq d a b fun x y _ hi => qword_paddq x y hi

theorem vs_sub (s : State) (d a b : VReg) :
    VSet s ((EOp.bin .vpsubq d a b).exec s) d fun k => qv s a k - qv s b k :=
  vs_bin s .vpsubq d a b fun x y _ hi => qword_psubq x y hi

theorem vs_and (s : State) (d a b : VReg) :
    VSet s ((EOp.bin .vpandq d a b).exec s) d fun k => qv s a k &&& qv s b k :=
  vs_bin s .vpandq d a b fun x y i _ => qword_and x y i

theorem vs_xor_self (s : State) (d a : VReg) :
    VSet s ((EOp.bin .vpxorq d a a).exec s) d fun _ => 0 := by
  obtain ⟨v, h1, h2⟩ := vs_bin s .vpxorq d a a (f := fun x y => x ^^^ y) fun x y i _ => qword_xor x y i
  exact ⟨v, h1, fun k hk => (h2 k hk).trans BitVec.xor_self⟩

theorem vs_perm (s : State) (d a : VReg) (o : BitVec 8) :
    VSet s ((EOp.vpermq d a o).exec s) d fun k => qv s a (sel4 o.toNat k) :=
  ⟨_, rfl, fun _ hk => qword256_perm _ _ hk⟩

theorem vs_sraq (s : State) (d a : VReg) {n : BitVec 8} (hn : n.toNat < 64) :
    VSet s ((EOp.vpsraq d a n).exec s) d fun k => (qv s a k).sshiftRight n.toNat :=
  ⟨_, rfl, fun _ hk => by
    rw [qword256_lanes _ _ _ hk, qword_sraq _ hn (Nat.mod_lt _ (by decide)), qword_lane256]; rfl⟩

theorem vs_srlq (s : State) (d a : VReg) {n : BitVec 8} (hn : n.toNat < 64) :
    VSet s ((EOp.shift .vpsrlq d a n).exec s) d fun k => qv s a k >>> n.toNat :=
  ⟨_, rfl, fun _ hk => by
    rw [qword256_lanes _ _ _ hk]
    simp only [ZShiftOp.sse]
    rw [VG.Proof.Poly1305.X86_64.Avx2.qword_psrlq _ hn (Nat.mod_lt _ (by decide)), qword_lane256]; rfl⟩

theorem vs_madd (s : State) (h : Bool) (d a b : VReg) :
    VSet s ((EOp.vpmadd52 h d a b).exec s) d fun k => mad52 h (qv s d k) (qv s a k) (qv s b k) :=
  ⟨_, rfl, fun _ hk => qword256_madd _ _ _ _ hk⟩

theorem vs_mov (s : State) (d a : VReg) : VSet s ((EOp.vmovdqa64 d a).exec s) d fun k => qv s a k :=
  ⟨_, rfl, fun _ _ => rfl⟩

theorem ex_eop (s : State) (o : EOp) : exec (.eop o) s = some (o.exec s) := rfl

/-- `vpsubq`/`vpaddq` with a write mask, merging. -/
theorem ex_kAddSub (s : State) (sub : Bool) (d : VReg) (k : KReg) (hk : k ≠ .k0) (a b : VReg) :
    ∃ s', exec (.kAddSub sub d k a b) s = some s' ∧
      VSet s s' d fun j => if (s.kreg k).getLsbD j then (if sub then qv s a j - qv s b j else qv s a j + qv s b j)
        else qv s d j := by
  refine ⟨s.setVy d (maskArithQ sub (s.kreg k) (s.vy d) (s.vy a) (s.vy b)), ?_, _, rfl, fun j hj => ?_⟩
  · cases k
    · exact absurd rfl hk
    all_goals rfl
  · rw [maskArithQ, qword256_cat _ _ _ _ hj]
    rcases VG.Proof.Poly1305.X86_64.Avx2.cases4 hj with rfl | rfl | rfl | rfl <;> rfl

theorem ex_evLoad (s : State) (d : VReg) (m : MemOp) (hin : InRegions (s.rd ++ s.wr) (s.ea m) 32) :
    ∃ s', exec (.evLoad d m) s = some s' ∧ VSet s s' d fun k => qword256 (s.mem.readW (s.ea m) 256) k := by
  refine ⟨_, ?_, _, rfl, fun _ _ => rfl⟩
  simp only [exec, State.load256, hin, ite_true, Option.map_some]

theorem ex_evMadd52Load (s : State) (h : Bool) (d a : VReg) (m : MemOp) (hin : InRegions (s.rd ++ s.wr) (s.ea m) 32) :
    ∃ s', exec (.evMadd52Load h d a m) s = some s' ∧
      VSet s s' d fun k => mad52 h (qv s d k) (qv s a k) (qword256 (s.mem.readW (s.ea m) 256) k) := by
  refine ⟨_, ?_, _, rfl, fun _ hk => qword256_madd _ _ _ _ hk⟩
  simp only [exec, State.load256, hin, ite_true, Option.map_some]

end VG.Proof.Weierstrass.X86_64.Inv52
