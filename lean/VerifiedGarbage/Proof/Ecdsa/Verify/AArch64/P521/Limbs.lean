module

public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Fallback
public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Verified
public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
public import VerifiedGarbage.Proof.Fe58.AArch64.P521Joint
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Limbs
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.PubNafTiming
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Wide8
public import VerifiedGarbage.Proof.P521.GTable9
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Checks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Checks
meta import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Limbs
public import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Framework.AArch64.TaintMono
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintMono
meta import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.JacAdd
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPrefix
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedTable
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-! # P-521 verification's `[u]G + [v]Q` in 58-bit limbs (AArch64)

Each part is proven correct and constant time for what is public in one go
(`Proof/Fe58/AArch64/Det.lean`'s `D`), from the state where the sum starts. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Limbs

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 (tbackL jmult GD)
open VG.Proof.Fe58.AArch64 (Crv M Area Wide Tall look Ar Fr T Kv Two Tbl Te Ent tR lpV wnum R55 wv ev Sm TS)
open VG.Impl.Ecdh.AArch64.P521Window (part table move)
open VG.Proof.Fe58.AArch64.Joint (Around partIn partIn_around partOut partOut_gpr part_ok part_inv part_ct D D_callVec fcD relD J0 Jo JR Gen Dig gA aK pj xyz AcPt)
open VG.Impl.Mont VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 hiding D
open VG.Impl.Ecdsa.Verify.AArch64 (U V RM')
open VG.Impl.Ecdsa.Verify.AArch64.P521Joint (DG AT WS gwords)
open VG.Impl.Ecdsa.Verify.AArch64.P521Limbs
open VG.Impl.Fe58.AArch64.Area (near enter leave at_)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdh.AArch64.Area VG.Proof.Ecdh.AArch64.P521.Window
open VG.Proof.Ecdsa.Verify.AArch64.P521.Fallback (Pm TG tv SZ aA tmv_tv tv_keep tv_move)
open VG.Proof.Ecdsa.Verify.AArch64.P521.Joint (gwords_length)
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Proof.Ecdh.AArch64

/-! ## What every part keeps -/

/-- The registers that the caller needs. -/
abbrev kept : List Reg := [.x0, .x26, .x27, .x28]

/-- A part, from `s` to `t`. It may write all that is past the constants. -/
structure Kp (base : Addr) (s t : State) : Prop where
  gpr : ∀ r ∈ kept, t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  syms : t.syms = s.syms
  mem : Unch base LW s.mem t.mem

theorem Kp.refl (base : Addr) (s : State) : Kp base s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
theorem Kp.trans {base : Addr} {s t u : State} (h : Kp base s t) (k : Kp base t u) : Kp base s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp, k.syms.trans h.syms,
    (h.mem.trans k.mem).mono fun _ hw => (List.mem_append.mp hw).elim id id⟩

/-- The return address moved. -/
theorem Kp.call (base : Addr) (s : State) (v : VReg) (x : BitVec 128) : Kp base s (s.callEntry.setV v x) :=
  ⟨fun r hr => State.callEntry_gpr s (by revert r; decide), rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
theorem Kp.ret (base : Addr) (s : State) (w : BitVec 64) : Kp base s (s.write .x .x30 w) :=
  ⟨fun r hr => RegUpd.gpr_write_of_ne s .x _ (by revert r; decide), rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩

/-- Ranges past the constants. -/
abbrev Past (W : List (Nat × Nat)) : Prop := ∀ w ∈ W, 928 ≤ w.1 ∧ w.1 + w.2 ≤ 5952

theorem unch_lw {base : Addr} {W : List (Nat × Nat)} {m m' : Mem} (u : Unch base W m m') (h : Past W) : Unch base LW m m' :=
  u.cover fun w hw => ⟨_, List.mem_singleton_self _, h w hw⟩

/-- A part that keeps the registers and what is not in `W`. -/
theorem wpK {base : Addr} {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s fun t => Q t ∧ (∀ r ∈ kept, t.gpr r = s.gpr r) ∧ Unch base LW s.mem t.mem) :
    WP isa c s fun t => Q t ∧ Kp base s t := by
  obtain ⟨l, t, he, hq, hg, hm⟩ := h
  exact ⟨l, t, he, hq, hg, (Exec.rdwr he).1, (Exec.rdwr he).2.1, (Exec.rdwr he).2.2, Exec.syms he, hm⟩

theorem wpP {base : Addr} {W : List (Nat × Nat)} (hW : Past W) {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s fun t => Part W base s t ∧ Q t) :
    WP isa c s fun t => Q t ∧ Kp base s t :=
  wpK (WP.mono h fun t ⟨p, q⟩ => ⟨q, fun r hr => p.gpr r (by revert r; decide), unch_lw p.mem hW⟩)

abbrev C : Curve := p521.C
abbrev cV : Cfg := p521Compact
abbrev KV := Impl.Ecdsa.Verify.AArch64.P521Joint.K

/-- What holds from the start to the end. -/
structure St (p : Pm) (s : State) : Prop where
  scr : Scr s p.base SZ
  sp : s.sp = p.S
  fx : ∃ g, Fixed cV p.base g s.mem
  g : TG p.base p.τ s

/-- What the sum starts from. -/
structure Go (p : Pm) (s : State) : Prop where
  st : St p s
  j : InvJ C (tv C 9 p.base s.mem (cV.sl PX)) (tv C 9 p.base s.mem (cV.sl PY)) 1 p.P
  u : wordsVal s.mem p.base (cV.sl U) 9 = p.u
  v : wordsVal s.mem p.base (cV.sl V) 9 = p.v

/-- The state `t`, from `x`. -/
structure At (p : Pm) (x t : State) : Prop where
  go : Go p x
  k : Kp p.base x t

section
variable {p : Pm} {x s t : State} {W : List (Nat × Nat)}

theorem St.keep (h : St p s) (k : Kp p.base s t) : St p t := by
  obtain ⟨g, F⟩ := h.fx
  exact ⟨⟨(k.gpr _ (by simp)).trans h.scr.x0, by rw [k.wr]; exact h.scr.wr, h.scr.nowrap, h.scr.enc⟩, k.sp.trans h.sp,
    ⟨g, F.unch (by decide) h.scr.nowrap (lw_fixed rfl) k.mem⟩, h.g.unch k.mem (by decide) ⟨k.rd, k.wr⟩ k.syms⟩

theorem At.now (h : At p x t) : St p t := h.go.st.keep h.k
theorem At.then (h : At p x s) (k : Kp p.base s t) : At p x t := ⟨h.go, h.k.trans k⟩
theorem At.pub (h : At p x t) : t.sp = p.S ∧ t.gpr .x0 = p.base := ⟨h.now.sp, h.now.scr.x0⟩

/-- `r` and the flag, where they wait. -/
structure Rf (p : Pm) (x t : State) : Prop where
  r : wordsVal t.mem p.base R' 9 = wordsVal x.mem p.base (cV.sl Impl.Ecdsa.AArch64.K) 9
  f : word t.mem p.base FLAG' = word x.mem p.base (cV.sl FLAG)

theorem Rf.unch (h : Rf p x s) (u : Unch p.base W s.mem t.mem) (hW : ∀ w ∈ W, 1000 ≤ w.1 ∧ w.1 + w.2 ≤ 2048 ∨ 2056 ≤ w.1) : Rf p x t :=
  ⟨(u.wordsVal (fun w hw => by have := hW w hw; rw [show R' = 928 from rfl]; omega) (by decide)).trans h.r,
    (u.word (fun w hw => by have := hW w hw; rw [show FLAG' = 2048 from rfl]; omega) (by decide)).trans h.f⟩

/-- Both scalars' digits. -/
def Dg (p : Pm) (t : State) : Prop := ∀ i < 1044, t.mem (off p.base (DG + i)) = FastNaf.pbyte p.u p.v i

theorem Dg.unch (h : Dg p s) (u : Unch p.base W s.mem t.mem) (hW : ∀ w ∈ W, 2048 ≤ w.1) : Dg p t := fun i hi =>
  (u.byte (fun w hw => by have := hW w hw; rw [show DG = 1000 from rfl]; omega) (by rw [show DG = 1000 from rfl]; omega)).trans (h i hi)

end

/-! ## The digits -/

theorem regs9 : PubNaf.Regs 9 := PubNaf.regs_ok9 9 (by decide) (by decide)

theorem clobs_kept : ∀ r ∈ kept, r ∉ Reg.x4 :: PubNaf.clobs 9 := by decide

/-- After the digits, which cover no more than `W`. -/
structure P1 (p : Pm) (x t : State) : Prop where
  a : At p x t
  d : ∀ i < 1154, t.mem (off p.base (DG + i)) = FastNaf.pbyte p.u p.v i
  m : Unch p.base [(DG, 1154)] x.mem t.mem

theorem dg_past : Past [(DG, 1154)] := by decide

theorem prep_D (p : Pm) : D prep (fun x s => At p x s ∧ s.mem = x.mem) (P1 p) := by
  have sv {x t : State} {i : Nat} (u : Unch p.base [(DG, 1154)] x.mem t.mem) (hi : i ∈ [U, V]) : wordsVal t.mem p.base (cV.sl i) 9 = wordsVal x.mem p.base (cV.sl i) 9 :=
    u.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact .inr ((by decide : ∀ i ∈ [U, V], DG + 1154 ≤ cV.sl i) i hi)) ((by decide : ∀ i ∈ [U, V], cV.sl i + 8 * 9 ≤ 2 ^ 64) i hi)
  refine D.seq (J := fun x t => (At p x t ∧ Unch p.base [(DG, 1154)] x.mem t.mem) ∧ ∀ i < 1154, t.mem (off p.base (DG + i)) = FastNaf.wbyte8 p.u i)
    (relD (PubNafWide.prep8_relCT (base := p.base) (size := SZ) KV regs9 (by decide) (by decide) (by decide) (by decide) prep8_checks) (fun x y s t hx hy => ?_) fun x s h => ?_)
    (relD (PubNafWide.prepP_relCT (base := p.base) (size := SZ) (u := p.u) KV regs9 (by decide) (by decide) (by decide) (by decide) prepP_checks) (fun x y s t hx hy => ?_) fun x s h => ?_)
  · refine ⟨hx.1.now.scr, hy.1.now.scr, hx.1.pub.1.trans hy.1.pub.1.symm, ?_⟩
    rw [hx.2, hy.2]
    exact hx.1.go.u.trans hy.1.go.u.symm
  · refine WP.mono (wpK (WP.mono (PubNafWide.prep8_ok KV regs9 h.1.now.scr (src := cV.sl U) (by decide) (by decide) (by decide) (by decide)) fun t ⟨d, k, o⟩ =>
      ⟨(⟨d.digits, o⟩ : _ ∧ _), fun r hr => k.gpr r fun h => clobs_kept r hr (List.mem_cons_of_mem _ h), unch_lw o.unch dg_past⟩)) fun t ⟨⟨d, o⟩, k⟩ => ⟨⟨h.1.then k, h.2 ▸ o.unch⟩, fun i hi => ?_⟩
    have e : wordsVal s.mem p.base (cV.sl U) 9 = p.u := by rw [h.2]; exact h.1.go.u
    rw [← e]; exact d i hi
  · exact ⟨hx.1.1.now.scr, hy.1.1.now.scr, hx.1.1.pub.1.trans hy.1.1.pub.1.symm,
      ((sv hx.1.2 (by simp)).trans hx.1.1.go.v).trans ((sv hy.1.2 (by simp)).trans hy.1.1.go.v).symm, hx.2, hy.2⟩
  · refine WP.mono (wpK (WP.mono (PubNafWide.prepP_ok KV regs9 h.1.1.now.scr (src := cV.sl V) (by decide) (by decide) (by decide) (by decide) h.2) fun t ⟨d, k, o⟩ =>
      ⟨(⟨d.digits, o⟩ : _ ∧ _), fun r hr => k.gpr r (clobs_kept r hr), unch_lw o.unch dg_past⟩)) fun t ⟨⟨d, o⟩, k⟩ => ⟨h.1.1.then k, fun i hi => ?_, (h.1.2.trans o.unch).mono fun _ hw => (List.mem_append.mp hw).elim id id⟩
    have e : wordsVal s.mem p.base (cV.sl V) 9 = p.v := (sv h.1.2 (by simp)).trans h.1.1.go.v
    rw [← e]
    exact (d i hi).trans (ite_eq_left (show i / 2 < 577 by omega))

/-- Before the table. -/
structure P2 (p : Pm) (x t : State) : Prop where
  a : At p x t
  d : Dg p t
  r : Rf p x t
  j : InvJ C (tv C 9 p.base t.mem (cV.sl PX)) (tv C 9 p.base t.mem (cV.sl PY)) 1 p.P

theorem keep_ct : FieldCT (.block (copy 9 R' (cV.sl Impl.Ecdsa.AArch64.K) ++ copy 1 FLAG' (cV.sl FLAG))) := by reg_ct [.x0]

theorem keep_D (p : Pm) : D (.block (copy 9 R' (cV.sl Impl.Ecdsa.AArch64.K) ++ copy 1 FLAG' (cV.sl FLAG))) (P1 p) (P2 p) := by
  refine fcD keep_ct (fun x s h => h.a.pub) fun x s h => ?_
  have e1 : R' = 928 := rfl
  have e2 : FLAG' = 2048 := rfl
  have e3 : cV.sl Impl.Ecdsa.AArch64.K = 2296 := rfl
  have e4 : cV.sl FLAG = 3232 := rfl
  have e5 : cV.sl PX = 2800 := rfl
  have e6 : cV.sl PY = 3160 := rfl
  have e7 : DG = 1000 := rfl
  refine WP.mono (wpK (Q := fun t => ∃ s1 : State, wordsVal s1.mem p.base R' 9 = wordsVal s.mem p.base (cV.sl Impl.Ecdsa.AArch64.K) 9 ∧ wordsVal t.mem p.base FLAG' 1 = wordsVal s1.mem p.base (cV.sl FLAG) 1 ∧
      Unch p.base [(R', 8 * 9)] s.mem s1.mem ∧ Unch p.base [(FLAG', 8 * 1)] s1.mem t.mem) (WP.block_append_iff.2 (WP.mono (cp_lw h.a.now.scr (by decide) 9 R' (cV.sl Impl.Ecdsa.AArch64.K) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun s1 ⟨v1, k1, u1⟩ =>
    WP.mono (cp_lw (k1.scr h.a.now.scr) (by decide) 1 FLAG' (cV.sl FLAG) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun t ⟨v2, k2, u2⟩ =>
    ⟨⟨s1, v1, v2, u1, u2⟩, fun r hr => (k1.trans k2).gpr r (by revert r; decide), (k1.trans k2).mem⟩))) fun t ⟨⟨s1, v1, v2, u1, u2⟩, k⟩ => ?_
  have m := (h.m.trans u1).trans u2
  have hm : ∀ w ∈ [(DG, 1154)] ++ [(R', 8 * 9)] ++ [(FLAG', 8 * 1)], w.1 + w.2 ≤ 2154 := by decide
  have xy {i : Nat} (hi : 2154 ≤ cV.sl i ∧ cV.sl i + 72 ≤ 5952) : tv C 9 p.base t.mem (cV.sl i) = tv C 9 p.base x.mem (cV.sl i) :=
    tv_keep (m.wordsVal (fun w hw => .inr (Nat.le_trans (hm w hw) hi.1)) (by omega))
  refine ⟨h.a.then k, fun i hi => ?_, ⟨?_, ?_⟩, ?_⟩
  · refine ((u1.trans u2).byte (fun w hw => ?_) (by omega)).trans (h.d i (by omega))
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega
  · refine ((u2.wordsVal (fun w hw => ?_) (by omega)).trans v1).trans (h.m.wordsVal (fun w hw => ?_) (by omega))
    · rw [List.mem_singleton.mp hw]; dsimp only; omega
    · rw [List.mem_singleton.mp hw]; dsimp only; omega
  · refine (BitVec.eq_of_toNat_eq (v2 : (word t.mem p.base FLAG').toNat = (word _ p.base (cV.sl FLAG)).toNat)).trans ((h.m.trans u1).word (fun w hw => ?_) (by omega))
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega
  · rw [xy (by omega), xy (by omega)]; exact h.a.go.j

/-! ## The table -/

/-- The area's bytes. -/
abbrev AW : List (Nat × Nat) := [(AT, 3840)]

/-- The inversion's function on `PT`. -/
theorem ptPow_ok {c : Cfg} (hc : BaseCfgOk c) (hI : c.inverse ≠ none) {s : State} {base : Addr} (hs : Scr s base (size c)) (hM : ModOkA c.MP' (size c) c.C.p s.mem base)
    (hB : wordsVal s.mem base (c.sl PT) c.n < c.C.p) :
    WP isa (c.invShared c.MP' c.C.p (c.sl PT)) s fun s' => KeepRegs (powClob c.n) s s' ∧ Unch base (chainWc c) s.mem s'.mem ∧ wordsVal s'.mem base (c.sl ACC) c.n < c.C.p ∧
      toM c.C.p (2 ^ (64 * c.n)) (wordsVal s'.mem base (c.sl ACC) c.n) = toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base (c.sl PT) c.n) ^ (c.C.p - 2) := by
  have := hc.p_ge
  obtain ⟨-, hv, -, hf, -⟩ := hc.inv_fn hI
  have h := hc.inv_p
  exact invShared_ok hc hI hc.sound_p ⟨h.B1, h.B16, h.C, h.Cpos, h.Cn, h.bound⟩ (by omega)
    (unitMod_pow_two hc.p_odd _) rfl (jm := MP) rfl (by decide) (by decide) (by decide) (by decide) hv hf hs (modOkA_inv hc hM (.inl rfl) rfl rfl) hB

/-- What the inversion borrows is back after it. -/
theorem lent_back {base : Addr} {t0 t1 t2 t3 t4 t5 t6 t7 : Mem} (m1 : Moved base 2336 3544 (32 * 1) t0 t1) (m2 : Moved base 2368 4024 (32 * 1) t1 t2) (m3 : Moved base 2400 4632 (32 * 4) t2 t3)
    (k4 : ∀ y, y < 5952 → (y < 2152 ∨ 2224 ≤ y) → (y < 4024 ∨ 4760 ≤ y) → (y < 3304 ∨ 3576 ≤ y) → t4 (off base y) = t3 (off base y))
    (m5 : Moved base 3544 2336 (32 * 1) t4 t5) (m6 : Moved base 4024 2368 (32 * 1) t5 t6) (m7 : Moved base 4632 2400 (32 * 4) t6 t7) {y : Nat} (h1 : 3552 ≤ y ∧ y < 4056 ∨ 4632 ≤ y ∧ y < 5784) :
    t7 (off base y) = t0 (off base y) := by
  by_cases c1 : y < 3576
  · rw [m7.keep (by omega) (by omega), m6.keep (by omega) (by omega), m5.at (by omega) (by omega), k4 _ (by omega) (by omega) (by omega) (by omega),
      m3.keep (by omega) (by omega), m2.keep (by omega) (by omega), m1.at (by omega) (by omega)]
    exact congrArg (fun z => t0 (off base z)) (by omega)
  by_cases c2 : 4024 ≤ y ∧ y < 4056
  · rw [m7.keep (by omega) (by omega), m6.at (by omega) (by omega), m5.keep (by omega) (by omega), k4 _ (by omega) (by omega) (by omega) (by omega),
      m3.keep (by omega) (by omega), m2.at (by omega) (by omega), m1.keep (by omega) (by omega)]
    exact congrArg (fun z => t0 (off base z)) (by omega)
  by_cases c3 : 4632 ≤ y ∧ y < 4760
  · rw [m7.at (by omega) (by omega), m6.keep (by omega) (by omega), m5.keep (by omega) (by omega), k4 _ (by omega) (by omega) (by omega) (by omega),
      m3.at (by omega) (by omega), m2.keep (by omega) (by omega), m1.keep (by omega) (by omega)]
    exact congrArg (fun z => t0 (off base z)) (by omega)
  rw [m7.keep (by omega) (by omega), m6.keep (by omega) (by omega)]
  by_cases c4 : 3544 ≤ y ∧ y < 3576
  · omega
  rw [m5.keep (by omega) (by omega), k4 _ (by omega) (by omega) (by omega) (by omega),
      m3.keep (by omega) (by omega), m2.keep (by omega) (by omega), m1.keep (by omega) (by omega)]

/-- `invert`: the inverse, with the table's sums kept. -/
theorem invertV_ok (hc : BaseCfgOk cV) {base : Addr} {g : Reg → BitVec 64} : InvertOk cV base g AW (aA base) 8 PT invert := by
  intro s hs F l
  have hch : ∀ w ∈ chainWc cV, (2152 ≤ w.1 ∧ w.1 + w.2 ≤ 2224) ∨ (4024 ≤ w.1 ∧ w.1 + w.2 ≤ 4760) ∨ (3304 ≤ w.1 ∧ w.1 + w.2 ≤ 3576) := by decide +kernel
  have hz : SZ = 5952 := rfl
  have hz' : size cV = 5952 := rfl
  have eZ : cV.sl PT = 2224 := rfl
  have eA : cV.sl ACC = 2152 := rfl
  have hAT : AT = 2112 := rfl
  have pt {d a n : Nat} {s t : State} (o : MoveOk base d a n s t) (h : 2112 ≤ d ∧ d + n ≤ 5952) : Part AW base s t :=
    Part.of o.gpr (by decide) o.rd o.wr o.sp o.mem.unch fun w hw => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hw]; dsimp only; omega⟩
  simp only [invert, lent, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine WP.seq (WP.block_append_iff.2 (WP.mono (move_ok (d := 2336) (a := 3544) (k := 1) hs (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s1 o1 => WP.block_append_iff.2 ?_))
  have q1 := pt o1 (by decide)
  refine WP.mono (move_ok (d := 2368) (a := 4024) (k := 1) (q1.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s2 o2 => ?_
  have q2 := q1.trans (pt o2 (by decide))
  refine WP.mono (move_ok (d := 2400) (a := 4632) (k := 4) (q2.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s3 o3 => ?_
  have q3 := q2.trans (pt o3 (by decide))
  have z3 : wordsVal s3.mem base (cV.sl PT) cV.n = wordsVal s.mem base (cV.sl PT) cV.n := by
    refine ((o1.mem.unch.trans o2.mem.unch).trans o3.mem.unch).wordsVal (fun w hw => ?_) (by decide)
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl <;> decide
  have F3 := F.unch hc.n10 hs.nowrap (show FixedOk cV AW by unfold FixedOk; decide) q3.mem
  have hI : cV.inverse ≠ none := Option.isSome_iff_ne_none.mp rfl
  have M3 := modP_of hc F3.mp
  have l3 : wordsVal s3.mem base (cV.sl PT) cV.n < cV.C.p := by rw [z3]; exact l
  refine WP.seq (WP.mono (ptPow_ok hc hI (q3.scr hs) M3 l3) fun s4 ⟨K, U, _, v⟩ => ?_)
  have q4 := q3.trans (Part.of (W' := AW) K.gpr (by decide) K.rd K.wr K.sp U fun w hw => ⟨_, List.mem_singleton_self _, by have := hch w hw; dsimp only; omega⟩)
  refine WP.block_append_iff.2 (WP.mono (move_ok (d := 3544) (a := 2336) (k := 1) (q4.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s5 o5 => WP.block_append_iff.2 ?_)
  have q5 := q4.trans (pt o5 (by decide))
  refine WP.mono (move_ok (d := 4024) (a := 2368) (k := 1) (q5.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s6 o6 => ?_
  have q6 := q5.trans (pt o6 (by decide))
  refine WP.mono (move_ok (d := 4632) (a := 2400) (k := 4) (q6.scr hs) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)) fun s7 o7 => ⟨q6.trans (pt o7 (by decide)), ?_, fun n h j hj => ?_⟩
  · have a7 : wordsVal s7.mem base (cV.sl ACC) cV.n = wordsVal s4.mem base (cV.sl ACC) cV.n := by
      refine ((o5.mem.unch.trans o6.mem.unch).trans o7.mem.unch).wordsVal (fun w hw => ?_) (by decide)
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with (rfl | rfl) | rfl <;> decide
    rw [z3] at v
    rw [← a7] at v
    exact v
  · have key {y : Nat} (h : 3552 ≤ y ∧ y < 4056 ∨ 4632 ≤ y ∧ y < 5784) : s7.mem (off base y) = s.mem (off base y) :=
      lent_back o1.mem o2.mem o3.mem (fun y hy h1 h2 h3 => U _ fun w hw => by rw [ofs_off0 base (by omega)]; have := hch w hw; omega) o5.mem o6.mem o7.mem h
    have hj' : 9 * n + j < 480 := by omega
    show (look (aA base) s7).w (9 * n + j) = (look (aA base) s).w (9 * n + j)
    rw [look_wA (A := aA base) base s7 rfl hj', look_wA (A := aA base) base s rfl hj']
    refine Mem.readW_congr fun i hi => ?_
    rw [off_add]
    exact key (by omega)

/-- The first half of the table, and the inverse that the second half takes. -/
def Hf (p : Pm) (t : State) : Prop := ∃ w f, w * f = 1 ∧ wv C (look (aA p.base) t) 16 = w * R55 C ∧ Half 8 p.P f (look (aA p.base) t)

theorem Hf.same {p : Pm} {s t : State} (h : Hf p s) (e : t.mem = s.mem) : Hf p t := by
  obtain ⟨w, f, hi, hw, hf⟩ := h
  have k (i : Nat) : (look (aA p.base) t).w i = (look (aA p.base) s).w i := by simp only [look, e]
  have g (n : Nat) : Sm (look (aA p.base) t) n (look (aA p.base) s) n := fun i _ => k _
  exact ⟨w, f, hi, (g 16).wv.trans hw, hf.sm (by decide) fun n _ => g n⟩

/-- After the table's first half. -/
structure P3 (p : Pm) (x t : State) : Prop where
  a : At p x t
  d : Dg p t
  r : Rf p x t
  h : Hf p t

abbrev tableV : Prog isa := table cV 8 WS AT invert ZI

materialize_code tableV

theorem area_fixed : FixedOk cV AW := by unfold FixedOk; decide

theorem table_ct : FieldCT tableV := by reg_ct [.x0]

theorem table_D (hc : BaseCfgOk cV) (H : Crv C) (p : Pm) (hP : onCurve C p.P = true) (h0 : p.P ≠ .infinity) : D tableV (P2 p) (P3 p) := by
  refine fcD table_ct (fun x s h => h.a.pub) fun x s h => ?_
  obtain ⟨g, F⟩ := h.a.now.fx
  have j : InvJ cV.C (tmv cV.C cV.n p.base s (cV.sl PX)) (tmv cV.C cV.n p.base s (cV.sl PY)) 1 p.P := by rw [tmv_tv, tmv_tv]; exact h.j
  have d : AT ≤ cV.sl PT ∧ cV.sl PT + 72 ≤ AT + 3840 := by decide
  have h5 : 9 * (35 + 2 * 8) ≤ 480 ∧ WS + 2 < 480 := by decide
  refine WP.mono (wpP (W := AW) (Q := fun t => Unch p.base AW s.mem t.mem ∧ Hf p t) (by decide) (WP.mono (tableA_ok hc rfl (by decide +kernel) H h.a.now.scr (A := aA p.base) rfl (by decide) (by decide) (show 2112 + 8 * 480 ≤ 5952 by decide) (List.mem_singleton_self _) area_fixed
    (z := PT) (by decide) ⟨_, List.mem_singleton_self _, d.1, d.2⟩ (by decide) (by decide) (by decide) h5.1 h5.2 (by decide) (invertV_ok hc) F hP h0 j) fun t ⟨q, f⟩ => ⟨q, q.mem, f⟩))
    fun t ⟨⟨u, f⟩, k⟩ => ?_
  exact ⟨h.a.then k, h.d.unch u (by decide), h.r.unch u (by decide), f⟩

/-- The digits and the table's first half, as a function. -/
theorem tablePrep_v25 : (instrs (Code.seq prep (.seq (.block (copy 9 R' (cV.sl Impl.Ecdsa.AArch64.K) ++ copy 1 FLAG' (cV.sl FLAG))) tableV))).all (fun i => !vclobbers i .v25) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem tablePrep_D (hc : BaseCfgOk cV) (H : Crv C) (p : Pm) (hP : onCurve C p.P = true) (h0 : p.P ≠ .infinity) :
    D tablePrep (fun x s => At p x s ∧ s.mem = x.mem) (P3 p) :=
  D_callVec tablePrep_v25 ((prep_D p).seq ((keep_D p).seq (table_D hc H p hP h0))) (fun _ _ ⟨a, e⟩ => ⟨a.then (.call ..), e⟩)
    fun _ _ _ h => ⟨h.a.then (.ret ..), h.d, ⟨h.r.r, h.r.f⟩, h.h.same rfl⟩

/-! ## The multiplication -/

theorem dig_at (base : Addr) (i : Nat) : base + BitVec.ofNat 64 AT - BitVec.ofNat 64 GD + BitVec.ofNat 64 (i + 2) = off base (DG + i) := by
  have e : BitVec.ofNat 64 GD + BitVec.ofNat 64 DG = BitVec.ofNat 64 AT + BitVec.ofNat 64 2 := by decide
  rw [off, BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 GD = x, BitVec.ofNat 64 DG = y, BitVec.ofNat 64 AT = a, BitVec.ofNat 64 i = z, BitVec.ofNat 64 2 = w at *
  grind

theorem wnum_wv {m : Mem} {T : Addr} (i : Nat) {o : Nat} {f : Nat → Nat} (hf : ∀ k < 9, f k = (word m (T + BitVec.ofNat 64 (144 * i)) (o + 8 * k)).toNat) : wnum f = wordsVal m (T + BitVec.ofNat 64 (144 * i)) o 9 := by
  rw [VG.Proof.Fe58.AArch64.wnum_congr hf]
  simp only [wnum, VG.Proof.Fe58.AArch64.sumN, wordsVal, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  omega

theorem gen_of (H : Crv C) {base τ : Addr} {s : State} (h : TG base τ s) : Gen (aA base) τ (G C) s := by
  refine ⟨h.sym, h.rd, fun i hi k hk c hc => ?_, fun i hi => ⟨_, _, h.pt i hi, ?_, ?_⟩⟩
  · have := h.out i hi k hk c hc
    show 8 * 480 ≤ ofs (base + BitVec.ofNat 64 AT) (gA τ i k + BitVec.ofNat 64 c)
    rw [show SZ = 5952 from rfl] at this
    rw [show AT = 2112 from rfl]
    simp only [ofs] at this ⊢
    rw [sub_sub]
    generalize gA τ i k + BitVec.ofNat 64 c - base = y at *
    bv_omega
  · rw [wnum_wv i (o := 0) fun k _ => by rw [Nat.zero_add]; rfl]; exact wv_toM H _
  · rw [wnum_wv i (o := 72) fun k _ => by rw [show 72 + 8 * k = 8 * (9 + k) by omega]; rfl]; exact wv_toM H _

/-- On the area, entered from `y`. -/
structure Nr (p : Pm) (x y t : State) : Prop where
  k : At p x y
  d : Dg p y
  r : Rf p x y
  f : Fr (aA p.base) y t
  e : t.syms = y.syms
  v : SvA (aA p.base) WS y.gpr (look (aA p.base) t)

/-- The sum, as the loop leaves it. -/
abbrev Sum (p : Pm) : Fe C × Fe C × Fe C := pj (aK (G C) p.P p.u p.v 0)

/-- After the multiplication. -/
structure P4 (p : Pm) (x t : State) : Prop where
  a : At p x t
  d : Dg p t
  r : Rf p x t
  te : Te (look (aA p.base) t) 7
  tb : ∀ i < 8, Ent p.P (look (aA p.base) t) i
  x : Two C (look (aA p.base) t) 16 (Sum p).1
  y : Two C (look (aA p.base) t) 18 (Sum p).2.1
  z : Two C (look (aA p.base) t) 20 (Sum p).2.2

theorem te_sm {m m' : M} (h : Te m 7) (k : ∀ i, 315 ≤ i → i < 459 → m'.w i = m.w i) : Te m' 7 := fun n h1 h2 =>
  Sm.lt (m := m) (fun i hi => k _ (by omega) (by omega)) (h n h1 h2)
theorem ent_sm {P : Point C} {m m' : M} (h : ∀ i < 8, Ent P m i) (k : ∀ i, 315 ≤ i → i < 459 → m'.w i = m.w i) : ∀ i < 8, Ent P m' i := fun i hi => by
  unfold Ent
  rw [Sm.ev (m := m) (m' := m') (n := 35 + 2 * i) (o := 35 + 2 * i) fun j hj => k _ (by omega) (by omega), Sm.ev (m := m) (m' := m') (n := 36 + 2 * i) (o := 36 + 2 * i) fun j hj => k _ (by omega) (by omega)]
  exact h i hi
theorem two_sm {m m' : M} {n : Nat} {x : Fe C} (h : Two C m n x) (k : ∀ i, 9 * n ≤ i → i < 9 * n + 18 → m'.w i = m.w i) : Two C m' n x :=
  h.sm (fun i hi => k _ (by omega) (by omega)) fun i hi => k _ (by omega) (by omega)

theorem enter_ct : FieldCT (.block (enter WS AT)) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)
theorem tback_ct : FieldCT (tbackL 8) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)
theorem leave_ct : FieldCT (.block (leave WS AT)) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem ws_lt (base : Addr) : WS + 1 < (aA base).n := (by decide : WS + 1 < 480)
theorem ar_aA {base : Addr} {s : State} (h : Scr s base SZ) : Ar (aA base) s := ar_atA (A := aA base) rfl h (show 2112 + 8 * 480 ≤ 5952 by decide)
theorem fr_aA {base : Addr} {s t : State} (f : Fr (aA base) s t) : Unch base AW s.mem t.mem := fr_memA (o := AT) (by decide) (A := aA base) rfl f

theorem near_D (H : Crv C) (p : Pm) : D (near (.seq (tbackL 8) jmult) WS AT) (P3 p) (P4 p) := by
  refine D.seq (J := fun x t => ∃ y, Nr p x y t ∧ Hf p t) (fcD (a := p.base) (S := p.S) enter_ct (fun x s h => h.a.pub) fun x s h => ?_)
    (D.seq (D.seq (J := fun x t => ∃ y, Nr p x y t ∧ Tbl (aA p.base) 8 p.P (look (aA p.base) t))
    (fcD (a := (aA p.base).base) (S := p.S) tback_ct (fun x s ⟨y, h, _⟩ => ⟨?_, h.v.x0⟩) fun x s ⟨y, n, h⟩ => ?_)
      ((VG.Proof.Fe58.AArch64.Joint.jmult_D (b := aA p.base) (τ := p.τ) (S := p.S) (G := G C) (Q := p.P) (u := p.u) (v := p.v) H (by decide +kernel)).ix fun x s ⟨y, n, h⟩ => ?_))
    (fcD (a := (aA p.base).base) (S := p.S) leave_ct (fun x t ⟨s, ⟨y, n, h⟩, ⟨j, f⟩, e⟩ => ⟨?_, ?_⟩) fun x t ⟨s, ⟨y, n, h⟩, ⟨j, f⟩, e⟩ => ?_))
  · refine WP.mono_syms (enterA_ok (aA p.base) WS (ws_lt _) (o := AT) (by decide) (m := look (aA p.base) s) (congrArg (· + BitVec.ofNat 64 AT) h.a.now.scr.x0) s (ar_aA h.a.now.scr) rfl)
      fun t ⟨⟨v, w, _⟩, f⟩ e => ⟨s, ⟨h.a, h.d, h.r, f, e, v⟩, ?_⟩
    obtain ⟨w', f', hi, hw, hf⟩ := h.h
    have g (n : Nat) (hn : n < 51) : Sm (look (aA p.base) t) n (look (aA p.base) s) n := fun i hi => w _ (by rw [show WS = 459 from rfl]; omega)
    exact ⟨w', f', hi, (g 16 (by decide)).wv.trans hw, hf.sm (by decide) fun n h => g n (by omega)⟩
  · exact h.f.sp.trans h.k.now.sp
  · obtain ⟨w, f, hi, hw, hf⟩ := h
    refine WP.mono_syms (VG.Proof.Fe58.AArch64.tbackL_ok H (show 2 ≤ 8 ∧ 8 ≤ 16 by decide) (show 9 * (35 + 2 * 8) ≤ 480 by decide) n.v.x0 (w := w) hw hi hf.c hf.tb hf.e s ((ar_aA n.k.now.scr).of n.f) rfl)
      fun t ⟨⟨q, l, k⟩, g⟩ e => ⟨y, ⟨n.k, n.d, n.r, n.f.trans g, e.trans n.e, SvA.kv n.v (V := lpV) (B := 459) (by decide) l ?_⟩, q⟩
    exact (Kv.refl tR lpV (fun j => j < 459) _).trans k (by decide) (by decide) fun i h => by simp only [VG.Proof.Fe58.AArch64.tW] at h; omega
  · have a := n.k.now
    have u := fr_aA n.f
    refine ⟨rfl, ⟨(ar_aA a.scr).of n.f, n.f.sp.trans a.sp, fun i hi => ?_, gen_of H (a.g.unch u (by decide) ⟨n.f.rd, n.f.wr⟩ n.e)⟩, h⟩
    rw [show (aA p.base).base = p.base + BitVec.ofNat 64 AT from rfl, dig_at]
    have hd : DG = 1000 := rfl
    exact ⟨⟨_, List.mem_append_right _ (n.f.wr ▸ a.scr.wr), a.scr.contains (show DG + i + 1 ≤ 5952 by omega) (by decide)⟩, (n.d.unch u (by decide)) i hi⟩
  · exact (n.f.trans f).sp.trans n.k.now.sp
  · exact (j.fr.g _ (by decide)).trans n.v.x0
  · have a := n.k.now
    refine WP.mono_syms (leaveA_ok (aA p.base) WS (ws_lt _) (o := AT) (by decide) (n.v.kv (B := 315) (by decide) j.l1 j.fr) t (((ar_aA a.scr).of n.f).of f) rfl) fun z ⟨⟨x0, r, _, w, _⟩, g⟩ e' => ?_
    have q := (n.f.trans f).trans g
    have u := fr_aA q
    have k (i : Nat) (h : 315 ≤ i) : (look (aA p.base) z).w i = (look (aA p.base) s).w i := (congrFun w i).trans (j.fr.w i (by omega))
    refine ⟨n.k.then ⟨fun r' hr => ?_, q.rd, q.wr, q.sp, e'.trans (e.trans n.e), unch_lw u (by decide)⟩, n.d.unch u (by decide), n.r.unch u (by decide), te_sm h.tb fun i h _ => k i h, ent_sm h.e fun i h _ => k i h,
      two_sm j.x fun i _ _ => congrFun w i, two_sm j.y fun i _ _ => congrFun w i, two_sm j.z fun i _ _ => congrFun w i⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr
    · rw [a.scr.x0]
      have x0 : z.gpr .x0 + BitVec.ofNat 64 AT = p.base + BitVec.ofNat 64 AT := x0
      exact (BitVec.add_left_inj _).mp x0
    · exact r r' (List.mem_cons_of_mem _ (by simpa using hr))

/-! ## The sum's coordinates -/

/-- A coordinate, reduced. -/
theorem two_tv (H : Crv C) {base : Addr} {s : State} (hs : Scr s base SZ) {n i : Nat} (hn : 9 * n + 18 ≤ 480) (hi : i < 45 ∧ i ≠ TMP) {x : Fe C} (h : Two C (look (aA base) s) n x) :
    WP isa (.block (Impl.Mont.AArch64.P521.add (cV.sl i) (at_ n AT) (at_ (n + 1) AT))) s fun t =>
      (wordsVal t.mem base (cV.sl i) 9 < C.p ∧ tv C 9 base t.mem (cV.sl i) = x) ∧ Part [(cV.sl i, 72)] base s t :=
  WP.mono (two_okL (W := [(cV.sl i, 72)]) (c := cV) rfl H Fallback.prime_p hs (o := AT) (A := aA base) rfl (by decide) (show 2112 + 8 * 480 ≤ 5952 by decide) hn hi h (List.mem_singleton_self _)) fun t ⟨a, b, _⟩ => ⟨⟨a.1, (tmv_tv cV.C cV.n base t (cV.sl i)).symm.trans a.2⟩, b⟩

theorem look_past {base : Addr} {W : List (Nat × Nat)} {s t : State} (u : Unch base W s.mem t.mem) (i : Nat) (hi : i < 480) (hW : ∀ w ∈ W, w.1 + w.2 ≤ AT + 8 * i) : (look (aA base) t).w i = (look (aA base) s).w i :=
  look_keepA (A := aA base) (o := AT) rfl u hi fun w hw => .inr (hW w hw)

/-- With the sum's `Z`. -/
structure P5 (p : Pm) (x t : State) : Prop where
  a : At p x t
  d : Dg p t
  r : Rf p x t
  te : Te (look (aA p.base) t) 7
  tb : ∀ i < 8, Ent p.P (look (aA p.base) t) i
  x : Two C (look (aA p.base) t) 16 (Sum p).1
  y : Two C (look (aA p.base) t) 18 (Sum p).2.1
  l : wordsVal t.mem p.base ZI 9 < C.p
  z : tv C 9 p.base t.mem ZI = (Sum p).2.2
  m : t.gpr .x2 = mask (wordsVal t.mem p.base ZI 9 = 0)

theorem sumZ_ct : FieldCT (.block sumZ) := by reg_ct [.x0]

theorem sumZ_D (H : Crv C) (p : Pm) : D (.block sumZ) (P4 p) (P5 p) := by
  refine fcD sumZ_ct (fun x s h => h.a.pub) fun x s h => ?_
  refine WP.mono (wpP (base := p.base) (W := [(ZI, 72)]) (Q := fun t => Unch p.base [(ZI, 72)] s.mem t.mem ∧ (wordsVal t.mem p.base ZI 9 < C.p ∧ tv C 9 p.base t.mem ZI = (Sum p).2.2) ∧ t.gpr .x2 = mask (wordsVal t.mem p.base ZI 9 = 0)) (by decide) (WP.block_append_iff.2 (WP.mono (two_tv H h.a.now.scr (n := 20) (i := PT) (by decide) (by decide) h.z) fun t1 ⟨v1, p1⟩ =>
    WP.mono (zeroMask_ok (p1.scr h.a.now.scr) (a := ZI) (n := 9) (by decide) (by decide) (by decide)) fun t ⟨z, k⟩ => ?_))) fun t ⟨⟨u, q⟩, k⟩ => ?_
  · have p2 : Part [(ZI, 72)] p.base s t := Part.of (fun r hr => (k.gpr r fun h => hr ((by decide : ∀ r ∈ [Reg.x1, .x2, .x5, .x7, .x16], r ∈ tcombClob 9) r h)).trans (p1.gpr r hr)) (fun _ h => h) (k.rd.trans p1.rd) (k.wr.trans p1.wr) (k.sp.trans p1.sp) (k.mem ▸ p1.mem) fun w hw => ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    refine ⟨p2, p2.mem, ?_, ?_⟩
    · rw [k.mem]; exact v1
    · rw [k.mem]; exact z
  · have w (i : Nat) (h1 : 144 ≤ i) (h2 : i < 480) : (look (aA p.base) t).w i = (look (aA p.base) s).w i := look_past u i h2 fun w hw => by
      rw [List.mem_singleton.mp hw, show ZI = 2224 from rfl, show AT = 2112 from rfl]; dsimp only; omega
    exact ⟨h.a.then k, h.d.unch u (by decide), h.r.unch u (by decide), te_sm h.te fun i h1 h2 => w i (by omega) (by omega), ent_sm h.tb fun i h1 h2 => w i (by omega) (by omega),
      two_sm h.x fun i h1 h2 => w i (by omega) (by omega), two_sm h.y fun i h1 h2 => w i (by omega) (by omega), q.1.1, q.1.2, q.2⟩

/-- The sum in its slots. -/
structure P6 (p : Pm) (x t : State) : Prop where
  a : At p x t
  r : Rf p x t
  xl : wordsVal t.mem p.base (cV.sl RX) 9 < C.p
  zl : wordsVal t.mem p.base (cV.sl RZ) 9 < C.p
  rep : Rep C (tv C 9 p.base t.mem (cV.sl RX)) (tv C 9 p.base t.mem (cV.sl RY)) (tv C 9 p.base t.mem (cV.sl RZ)) (add (mul p.u (G C)) (mul p.v p.P))

theorem zero_mul' {C : Curve} (x : Fe C) : 0 * x = 0 := by grind

theorem toM_z {C : Curve} (H : Crv C) {v n : Nat} (h : v < C.p) (hn : n = 9) : v = 0 ↔ toM C.p (2 ^ (64 * n)) v = 0 := by
  subst hn
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0]; exact zero_mul' _
  · have e := wv_toM H v
    rw [h0, zero_mul'] at e
    exact (Nat.mod_eq_of_lt h).symm.trans (congrArg Fin.val e)

theorem ac_rep {C : Curve} (H : Crv C) {a : VG.Proof.Fe58.AArch64.Joint.Ac C} {A : Point C} (h : AcPt a A) (hz : (pj a).2.2 ≠ 0) :
    Rep C (pj a).1 (pj a).2.1 (pj a).2.2 A := by
  match a, h with
  | (_, none), _ => exact absurd (by show (6 : Fe C) * (0 * 0 * 0) = 0; grind) hz
  | (s, some (X, Y, Z)), h =>
    have hz : (6 : Fe C) * (Z * Z * Z) ≠ 0 := hz
    have hZ : Z ≠ 0 := fun h => hz (by rw [h]; grind)
    exact ((h.resolve_left hZ).rep_of_ne hZ).of_cross H.law hz (by show 6 * (X * Z) * (Z * Z * Z) = X * Z * (6 * (Z * Z * Z)); grind)
      (by show 6 * (bif s then Y else -Y) * (Z * Z * Z) = (bif s then Y else -Y) * (6 * (Z * Z * Z)); grind)

theorem sum_ct : FieldCT (.block sum) := by reg_ct [.x0]

theorem sum_D (hc : CfgOk p521) (H : Crv C) (p : Pm) (hP : onCurve C p.P = true) (hP0 : p.P ≠ .infinity) (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) (hz : (Sum p).2.2 ≠ 0) : D (.block sum) (P5 p) (P6 p) := by
  refine fcD sum_ct (fun x s h => h.a.pub) fun x s h => ?_
  have e1 : cV.sl RX = 1072 := rfl
  have e2 : cV.sl RY = 1144 := rfl
  have e3 : cV.sl RZ = 1216 := rfl
  have e4 : ZI = 2224 := rfl
  have e5 : AT = 2112 := rfl
  have sub {W : List (Nat × Nat)} {s t : State} (q : Part W p.base s t) (h : ∀ w ∈ W, 1072 ≤ w.1 ∧ w.1 + w.2 ≤ 1288) : Part [(1072, 216)] p.base s t :=
    Part.of q.gpr (fun _ h => h) q.rd q.wr q.sp q.mem fun w hw => ⟨_, List.mem_singleton_self _, by have := h w hw; dsimp only; omega⟩
  refine WP.mono (wpP (base := p.base) (W := [(1072, 216)]) (Q := fun t => Unch p.base [(1072, 216)] s.mem t.mem ∧ (wordsVal t.mem p.base (cV.sl RX) 9 < C.p ∧ tv C 9 p.base t.mem (cV.sl RX) = (Sum p).1) ∧
      tv C 9 p.base t.mem (cV.sl RY) = (Sum p).2.1 ∧ wordsVal t.mem p.base (cV.sl RZ) 9 = wordsVal s.mem p.base ZI 9) (by decide) ?_) fun t ⟨⟨u, x', y', z'⟩, k⟩ => ?_
  · rw [sum, List.append_assoc]
    refine WP.block_append_iff.2 (WP.mono (two_tv H h.a.now.scr (n := 16) (i := RX) (by decide) (by decide) h.x) fun t1 ⟨v1, p1⟩ => ?_)
    have y1 := two_sm h.y fun i h1 h2 => look_past p1.mem i (by omega) fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega
    refine WP.block_append_iff.2 (WP.mono (two_tv H (p1.scr h.a.now.scr) (n := 18) (i := RY) (by decide) (by decide) y1) fun t2 ⟨v2, p2⟩ => ?_)
    refine WP.mono (cp_lw (p2.scr (p1.scr h.a.now.scr)) (by decide) 9 (cV.sl RZ) ZI (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun t ⟨v3, q3, u3⟩ => ?_
    have p3 : Part [(cV.sl RZ, 72)] p.base t2 t := ⟨q3.gpr, q3.rd, q3.wr, q3.sp, u3⟩
    have p123 := ((sub p1 (by decide)).trans (sub p2 (by decide))).trans (sub p3 (by decide))
    have a1 : wordsVal t.mem p.base (cV.sl RX) 9 = wordsVal t1.mem p.base (cV.sl RX) 9 := (p2.mem.trans u3).wordsVal (fun w hw => .inl (by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega)) (by omega)
    have a2 : wordsVal t.mem p.base (cV.sl RY) 9 = wordsVal t2.mem p.base (cV.sl RY) 9 := u3.wordsVal (fun w hw => .inl (by rw [List.mem_singleton.mp hw]; dsimp only; omega)) (by omega)
    have a3 : wordsVal t2.mem p.base ZI 9 = wordsVal s.mem p.base ZI 9 := (p1.mem.trans p2.mem).wordsVal (fun w hw => .inr (by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega)) (by omega)
    have b1 := (tv_keep (C := C) a1).trans v1.2
    have b2 := (tv_keep (C := C) a2).trans v2.2
    exact ⟨p123, p123.mem, ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq a1) v1.1, b1⟩, b2, v3.trans a3⟩
  · refine ⟨h.a.then k, h.r.unch u (by decide), x'.1, by rw [z']; exact h.l, ?_⟩
    rw [x'.2, y', tv_move z', h.z]
    have j := VG.Proof.Fe58.AArch64.Joint.aK_pt H (by decide +kernel) hc.onG hP (by intro h; cases h) hP0 hu hv 522 (Nat.le_refl _)
    rw [jointPoint_zero _ _ _ _ 8] at j
    exact ac_rep H j hz

/-! ## The fallback -/

theorem points_v21 : (instrs Impl.Ecdsa.Verify.AArch64.P521Joint.points).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem res_past : Past (Fallback.FW ++ Fallback.RW) := by decide +kernel
theorem res_rf : ∀ w ∈ Fallback.FW ++ Fallback.RW, 1000 ≤ w.1 ∧ w.1 + w.2 ≤ 2048 ∨ 2056 ≤ w.1 := by decide +kernel

theorem slow_D (hc : CfgOk p521) (H : Crv C) (p : Pm) (hP : onCurve C p.P = true) (hP0 : p.P ≠ .infinity) (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) : D slow (P5 p) (P6 p) := by
  have q := (Fallback.points_D hc fallback_checks H (mont_lt hc _) hP hP0 (by intro h; cases h) hu hv).ix (I' := P5 p) fun x s h => ⟨rfl, h.a.now.scr, h.a.now.sp, h.a.now.fx, h.d, h.te, h.tb, h.a.now.g⟩
  refine D_callVec points_v21 (F := P6 p) ⟨fun x s h => ?_, q.ct⟩ (fun x s h => ?_) fun x t w h => ?_
  · obtain ⟨l, t, he, f⟩ := (Fallback.points_D hc fallback_checks H (mont_lt hc _) hP hP0 (by intro h; cases h) hu hv).ok s s ⟨rfl, h.a.now.scr, h.a.now.sp, h.a.now.fx, h.d, h.te, h.tb, h.a.now.g⟩
    have k : Kp p.base s t := ⟨fun r hr => ?_, (Exec.rdwr he).1, (Exec.rdwr he).2.1, (Exec.rdwr he).2.2, Exec.syms he, unch_lw f.mem res_past⟩
    · exact ⟨l, t, he, h.a.then k, h.r.unch f.mem res_rf, f.lt RX (by simp), f.lt RZ (by simp), f.rep⟩
    · rw [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact f.x0.trans h.a.now.scr.x0.symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact f.un.1
        · exact f.un.2.1
        · exact f.un.2.2
  · exact ⟨h.a.then (.call ..), h.d, ⟨h.r.r, h.r.f⟩, te_sm h.te fun _ _ _ => rfl, ent_sm h.tb fun _ _ _ => rfl, two_sm h.x fun _ _ _ => rfl, two_sm h.y fun _ _ _ => rfl, h.l, h.z, (State.callEntry_gpr s (by decide)).trans h.m⟩
  · exact ⟨h.a.then (.ret ..), ⟨h.r.r, h.r.f⟩, h.xl, h.zl, h.rep⟩

/-! ## The whole sum -/

/-- The sum. -/
structure Fi (p : Pm) (s t : State) : Prop where
  scr : Scr t p.base SZ
  un : ∀ r ∈ untouched, t.gpr r = s.gpr r
  mem : Unch p.base LW s.mem t.mem
  x : wordsVal t.mem p.base (cV.sl RX) 9 < C.p
  z : wordsVal t.mem p.base (cV.sl RZ) 9 < C.p
  rep : Rep C (tv C 9 p.base t.mem (cV.sl RX)) (tv C 9 p.base t.mem (cV.sl RY)) (tv C 9 p.base t.mem (cV.sl RZ)) (add (mul p.u (G C)) (mul p.v p.P))
  k : wordsVal t.mem p.base (cV.sl Impl.Ecdsa.AArch64.K) 9 = wordsVal s.mem p.base (cV.sl Impl.Ecdsa.AArch64.K) 9
  f : word t.mem p.base (cV.sl FLAG) = word s.mem p.base (cV.sl FLAG)

theorem back_ct : FieldCT (.block (copy 9 (cV.sl Impl.Ecdsa.AArch64.K) R' ++ copy 1 (cV.sl FLAG) FLAG')) := by reg_ct [.x0]

theorem back_D (p : Pm) : D (.block (copy 9 (cV.sl Impl.Ecdsa.AArch64.K) R' ++ copy 1 (cV.sl FLAG) FLAG')) (P6 p) (Fi p) := by
  refine fcD back_ct (fun x s h => h.a.pub) fun x s h => ?_
  have e1 : R' = 928 := rfl
  have e2 : FLAG' = 2048 := rfl
  have e3 : cV.sl Impl.Ecdsa.AArch64.K = 2296 := rfl
  have e4 : cV.sl FLAG = 3232 := rfl
  have e5 : cV.sl RX = 1072 := rfl
  have e6 : cV.sl RY = 1144 := rfl
  have e7 : cV.sl RZ = 1216 := rfl
  refine WP.block_append_iff.2 (WP.mono (cp_lw h.a.now.scr (by decide) 9 (cV.sl Impl.Ecdsa.AArch64.K) R' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun s1 ⟨v1, k1, u1⟩ =>
    WP.mono (cp_lw (k1.scr h.a.now.scr) (by decide) 1 (cV.sl FLAG) FLAG' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun t ⟨v2, k2, u2⟩ => ?_)
  have q := k1.trans k2
  have w (x : Nat) (hx : x + 72 ≤ 2296) : wordsVal t.mem p.base x 9 = wordsVal s.mem p.base x 9 := (u1.trans u2).wordsVal (fun w hw => .inl (by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega)) (by omega)
  refine ⟨q.scr h.a.now.scr, fun r hr => (q.gpr r (by revert r; decide)).trans (h.a.k.gpr r (List.mem_cons_of_mem _ hr)), (h.a.k.mem.trans q.mem).mono fun _ hw => (List.mem_append.mp hw).elim id id, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w _ (by omega)]; exact h.xl
  · rw [w _ (by omega)]; exact h.zl
  · rw [tv_keep (w _ (by omega)), tv_keep (w (cV.sl RY) (by omega)), tv_keep (w (cV.sl RZ) (by omega))]; exact h.rep
  · exact ((u2.wordsVal (fun w hw => .inl (by rw [List.mem_singleton.mp hw]; dsimp only; omega)) (by omega)).trans v1).trans h.r.r
  · refine (BitVec.eq_of_toNat_eq (v2 : (word t.mem p.base (cV.sl FLAG)).toNat = (word s1.mem p.base FLAG').toNat)).trans ((u1.word (fun w hw => .inl ?_) (by omega)).trans h.r.f)
    rw [List.mem_singleton.mp hw]; dsimp only; omega

theorem points_D (hc : CfgOk p521) (hq : BaseCfgOk cV) (H : Crv C) (p : Pm) (hP : onCurve C p.P = true) (hP0 : p.P ≠ .infinity) (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) :
    D points (fun x s => s = x ∧ Go p x) (Fi p) := by
  refine ((tablePrep_D hq H p hP hP0).mono (fun x s ⟨e, h⟩ => ⟨⟨h, e ▸ Kp.refl _ _⟩, congrArg State.mem e⟩) fun _ _ h => h).seq ((near_D H p).seq ((sumZ_D H p).seq
    (D.seq (D.ite (b := decide ((Sum p).2.2 = 0)) (fun x t h => ?_) ?_) (back_D p))))
  · refine (VG.Proof.Fe58.AArch64.Joint.eval_nz .x2 t).trans ?_
    rw [h.m]
    have e := (toM_z H h.l rfl).trans (by rw [show toM C.p (2 ^ (64 * 9)) (wordsVal t.mem p.base ZI 9) = _ from h.z])
    rw [mask]
    by_cases hz : wordsVal t.mem p.base ZI 9 = 0
    · rw [ite_eq_left hz, decide_eq_true (e.mp hz)]; rfl
    · rw [ite_eq_right hz, decide_eq_false fun h => hz (e.mpr h)]; rfl
  · by_cases hz : (Sum p).2.2 = 0
    · rw [decide_eq_true hz]; exact slow_D hc H p hP hP0 hu hv
    · rw [decide_eq_false hz]; exact sum_D hc H p hP hP0 hu hv hz

/-! ## The verification -/

theorem n_lt : C.n < 2 ^ 521 := by decide +kernel

/-- What the sum starts from, after the verifier's first part. -/
def pmOf (τ base : Addr) (P : Point C) (s : State) : Pm := ⟨base, τ, s.sp, P, wordsVal s.mem base (cV.sl U) 9, wordsVal s.mem base (cV.sl V) 9⟩

theorem tg_of (hc : CfgOk p521) (hC : Law C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {base τ : Addr} {s : State} (ht : TblMem s τ gwords)
    (ho : ∀ i < gwords.length, ∀ b < 8, SZ ≤ ofs base (τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) (hy : s.syms "VG_P521_GTAB" = τ) : TG base τ s := by
  rw [gwords_length] at ho
  have q (i : Nat) (hi : i < 64) := Joint.gwords_entry hc hC hT ht (i + 1) (by omega) (by omega)
  refine ⟨hy, fun i hi k hk => ?_, fun i hi k hk c hc => ?_, fun i hi => (q i hi).1, fun i hi => ?_⟩
  · obtain ⟨r, hr, hc⟩ := ht.rd
    rw [gwords_length] at hc
    rw [gA, Offset.add_add]
    exact ⟨r, hr, Region.contains_off hc (by omega)⟩
  · have := ho (18 * i + k) (by omega) c hc
    rw [show 8 * (18 * i + k) = 144 * i + 8 * k by omega, ← Offset.add_add] at this
    exact this
  · have := (q i hi).2
    rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] at this
    exact this

theorem sum_ok (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) (hq : BaseCfgOk cV) {s₀ s : State} {base : Addr} {g : Reg → BitVec 64} (hm : Mid cV s₀ base g s)
    (ht : TblPreW (size cV) gwords s₀ (s₀.syms "VG_P521_GTAB") base) {P : Point C} (hP : onCurve C P = true)
    (hr : Rep C (tmv C cV.n base s (cV.sl PX)) (tmv C cV.n base s (cV.sl PY)) (tmv C cV.n base s (cV.sl ONEP)) P) :
    Go (pmOf (s₀.syms "VG_P521_GTAB") base P s) s ∧ D points (fun x t => t = x ∧ Go (pmOf (s₀.syms "VG_P521_GTAB") base P s) x) (Fi (pmOf (s₀.syms "VG_P521_GTAB") base P s)) ∧
      WP isa points s (Fi (pmOf (s₀.syms "VG_P521_GTAB") base P s) s) := by
  rw [show tmv C cV.n base s (cV.sl ONEP) = 1 from onep_tmv hq hm.fixed] at hr
  have h0 : P ≠ .infinity := fun e => H.law.one_ne_zero (hr.z_eq_zero_iff.mpr e)
  have j := InvJ.of_rep01 hr (.inl rfl)
  rw [tmv_tv, tmv_tv] at j
  obtain ⟨t, o⟩ := tbl_of ht hm.rd hm.unch
  have w : Go (pmOf (s₀.syms "VG_P521_GTAB") base P s) s := ⟨⟨hm.scr, rfl, ⟨g, hm.fixed⟩, tg_of hc H.law hT t o (congrFun hm.syms _)⟩, j, rfl, rfl⟩
  have d := points_D hc hq H (pmOf (s₀.syms "VG_P521_GTAB") base P s) hP h0 (Nat.lt_trans hm.u_lt n_lt) (Nat.lt_trans hm.v_lt n_lt)
  exact ⟨w, d, d.ok s s ⟨rfl, w⟩⟩

theorem lw_le : ∀ w ∈ [(0, size cV)] ++ LW, w.1 + w.2 ≤ size cV := by decide

/-- The sum keeps what the final check reads. -/
theorem final_of (hq : BaseCfgOk cV) {s₀ s t : State} {base : Addr} {g : Reg → BitVec 64} {p : Pm} (h : Mid cV s₀ base g s) (hp : p.base = base) (f : Fi p s t) (hr : t.rd = s.rd) (hw : t.wr = s.wr) :
    FinalState cV s₀ base g t := by
  subst hp
  have a : cV.C.n < cV.C.p ∧ cV.C.p ≤ 2 * cV.C.n := by decide +kernel
  exact ⟨f.scr, hw.trans h.wr, hr.trans h.rd, h.fixed.unch hq.n10 h.scr.nowrap (lw_fixed rfl) f.mem, f.f.trans h.flag, fun h => absurd a h, fun h => absurd a h, f.z, unch_whole (h.unch.trans f.mem) lw_le,
    f.k.trans h.k, f.x⟩

/-! The code before the sum and after it runs as a function (`P521Window.part`), from a state with the same arguments. -/

materialize_code before
materialize_code tailV := Impl.Ecdsa.Verify.AArch64.Cfg.tail cV

theorem before_v21 : (instrs before).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem tail_v21 : (instrs (Impl.Ecdsa.Verify.AArch64.Cfg.tail cV)).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

section
variable {c : Cfg} {s t : State} {ts : String} {ws : List (BitVec 64)}

theorem around_vpre (a : Around s t) (h : VPreT c ts ws s) : VPreT c ts ws t := by
  have e0 := a.gpr .x0 (by decide) (by decide)
  have e1 := a.gpr .x1 (by decide) (by decide)
  have e2 := a.gpr .x2 (by decide) (by decide)
  have e3 := a.gpr .x3 (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, g1, g2, g3, g4⟩ := h
  constructor
  all_goals first
    | constructor <;> simpa only [a.rd, a.mem, a.syms, e3]
    | simpa only [a.rd, a.wr, a.mem, a.syms, e0, e1, e2, e3]

theorem around_pub {s' t' : State} (a : Around s t) (b : Around s' t') (h : JacPublicT c ts s s') : JacPublicT c ts t t' := by
  have ha {r : Reg} (hr : r ∈ [Reg.x0, .x1, .x2, .x3]) : t.gpr r = s.gpr r := a.gpr r (by revert r; decide) (by revert r; decide)
  have hb {r : Reg} (hr : r ∈ [Reg.x0, .x1, .x2, .x3]) : t'.gpr r = s'.gpr r := b.gpr r (by revert r; decide) (by revert r; decide)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨a.sp.trans (h1.1.trans b.sp.symm), fun r hr => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hr' := Taint.mem_ofRegs.mp hr
    rw [ha hr', hb hr']; exact h1.2 r hr
  · rw [a.syms, b.syms]; exact h2
  · rw [a.mem, b.mem, ha (by decide), hb (by decide)]; exact h3
  · rw [a.mem, b.mem, ha (by decide), hb (by decide)]; exact h4
  · rw [a.mem, b.mem, ha (by decide), hb (by decide)]; exact h5

/-- What is known before the sum, of the arguments of the function's caller. -/
theorem around_mid (a : Around s t) {base : Addr} {g : Reg → BitVec 64} {u : State} (h : Mid c t base g u) : Mid c s base g (partOut u) := by
  have e0 := a.gpr .x0 (by decide) (by decide)
  have e1 := a.gpr .x1 (by decide) (by decide)
  have e2 := a.gpr .x2 (by decide) (by decide)
  have k : KeyOk c t ↔ KeyOk c s := by unfold KeyOk; simp only [keyX, keyY, a.mem, e0]
  have r : sigR c t = sigR c s := by simp only [sigR, a.mem, e2]
  have q : sigS c t = sigS c s := by simp only [sigS, a.mem, e2]
  have d : dig c t = dig c s := by simp only [dig, a.mem, e1]
  have x : keyX c t = keyX c s := by simp only [keyX, a.mem, e0]
  have y : keyY c t = keyY c s := by simp only [keyY, a.mem, e0]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  simp only [k, r, q, d, x, y, a.mem, a.wr, a.rd, a.syms] at *
  exact ⟨⟨(partOut_gpr u _).trans h1.x0, h1.wr, h1.nowrap, h1.enc⟩, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩

end

theorem before_ok (hc : BaseCfgOk cV) {s : State} (hp : VPreT cV "VG_P521_GTAB" gwords s) :
    WP isa (part "vg_p521_verify_scalars" before) s fun t =>
      ∃ g, (∀ r ∈ Cfg.saved.map Prod.fst, g r = s.gpr r) ∧ Mid cV s (s.gpr .x3) g t := by
  have a := partIn_around s
  refine part_ok before_v21 (WP.mono (jointPrefix_saved hc (around_vpre a hp)) fun u ⟨g, hg, hM⟩ => ⟨g, fun r hr => ?_, ?_⟩)
  · exact (hg r hr).trans (a.gpr r (by revert r; decide) (by revert r; decide))
  · rw [← a.gpr .x3 (by decide) (by decide)]; exact around_mid a hM

theorem last_ok (hc : BaseCfgOk cV) (hC : Law C) {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State} (h : FinalState cV s₀ base g s) :
    WP isa (part "vg_p521_verify_final" (Impl.Ecdsa.Verify.AArch64.Cfg.tail cV)) s (LastPost cV s₀ base g s) := by
  have a := partIn_around s
  have h' : FinalState cV s₀ base g (partIn s) :=
    { h with scr := ⟨(a.gpr _ (by decide) (by decide)).trans h.scr.x0, h.scr.wr, h.scr.nowrap, h.scr.enc⟩ }
  refine part_ok tail_v21 (WP.mono (tail_dispatch_ok hc hC h') fun u ⟨hs, xo, h1, h2, h3⟩ => ⟨fun r hr => ?_, xo, h1, h2, ?_⟩)
  · rw [partOut_gpr]; exact hs r hr
  · rw [partOut_gpr]; exact h3

theorem verify_ok (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) (hq : BaseCfgOk cV) {s : State} (hp : VPreT cV "VG_P521_GTAB" gwords s) :
    WP isa verify s fun t => (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost cV s t :=
  WP.seq (WP.mono (before_ok hq hp) fun _ ⟨_, hg, hM⟩ =>
    points_last_ok hq H.law points _ (fun {_} {base} {_} {_} hm ht {P} hP hr => by
      obtain ⟨l, t, he, f⟩ := (sum_ok hc H hT hq hm ht hP hr).2.2
      exact ⟨l, t, he, final_of hq hm rfl f (Exec.rdwr he).1 (Exec.rdwr he).2.1, by rw [tmv_tv, tmv_tv, tmv_tv]; exact f.rep⟩) (last_ok hq H.law) hp hg hM)

/-- Where the sum starts in two runs. -/
theorem points_relCT (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) (hq : BaseCfgOk cV) {s₀ t₀ : State} (hs : VPreT cV "VG_P521_GTAB" gwords s₀) (ht : VPreT cV "VG_P521_GTAB" gwords t₀) :
    RelCT isa (JointBoundaryT cV "VG_P521_GTAB" s₀ t₀) points (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  intro s t ts tt s' t' ⟨pub, ⟨gs, ms⟩, ⟨gt, mt⟩, sp⟩ es et
  have hb : s₀.gpr .x3 = t₀.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have tT : TblPreW (size cV) gwords t₀ (t₀.syms "VG_P521_GTAB") (s₀.gpr .x3) := by rw [hb]; exact ht.tbl
  let P := peerPt cV (s₀.mem (s₀.gpr .x0) = 4) (keyX cV s₀) (keyY cV s₀)
  have hP : onCurve C P = true := peerPt_onCurve hq _ _ _
  have rt : Rep C (tmv C cV.n (s₀.gpr .x3) t (cV.sl PX)) (tmv C cV.n (s₀.gpr .x3) t (cV.sl PY)) (tmv C cV.n (s₀.gpr .x3) t (cV.sl ONEP)) P := by
    change Rep _ _ _ _ (peerPt cV _ _ _)
    rw [pub.peerPoint]
    exact mt.peer_rep hq H.law
  obtain ⟨a, d, wa⟩ := sum_ok hc H hT hq ms hs.tbl hP (ms.peer_rep hq H.law)
  obtain ⟨b, _, wb⟩ := sum_ok hc H hT hq mt tT hP rt
  have e : pmOf (t₀.syms "VG_P521_GTAB") (s₀.gpr .x3) P t = pmOf (s₀.syms "VG_P521_GTAB") (s₀.gpr .x3) P s := by
    have eu : wordsVal t.mem (s₀.gpr .x3) (cV.sl U) 9 = wordsVal s.mem (s₀.gpr .x3) (cV.sl U) 9 := (mid_publicU mt).trans (pub.u.symm.trans (mid_publicU ms).symm)
    have ev : wordsVal t.mem (s₀.gpr .x3) (cV.sl V) 9 = wordsVal s.mem (s₀.gpr .x3) (cV.sl V) 9 := (mid_publicV mt).trans (pub.v.symm.trans (mid_publicV ms).symm)
    have et : s₀.syms "VG_P521_GTAB" = t₀.syms "VG_P521_GTAB" := pub.table
    simp only [pmOf, eu, ev, et, sp]
  rw [e] at b wb
  have q := d.ct _ _ _ _ _ _ ⟨⟨s, rfl, a⟩, t, rfl, b⟩ es et
  obtain ⟨_, _, xs, fs⟩ := wa
  obtain ⟨_, _, xt, ft⟩ := wb
  obtain ⟨_, rfl⟩ := Exec.det es xs
  obtain ⟨_, rfl⟩ := Exec.det et xt
  refine ⟨q.1, (Exec.sp es).trans (sp.trans (Exec.sp et).symm), fun r hr => ?_⟩
  rw [Taint.mem_ofRegs, List.mem_singleton] at hr
  rw [hr, fs.scr.x0, ft.scr.x0]

/-- What two runs of the verification start from. -/
def Pre2 (s t : State) : Prop :=
  VPreT cV "VG_P521_GTAB" gwords s ∧ VPreT cV "VG_P521_GTAB" gwords t ∧ JacPublicT cV "VG_P521_GTAB" s t

/-- And their sums. -/
def Mid2 (a b : State) : Prop :=
  ∃ s t, VPreT cV "VG_P521_GTAB" gwords s ∧ VPreT cV "VG_P521_GTAB" gwords t ∧ JointBoundaryT cV "VG_P521_GTAB" s t a b

theorem before_rel (hc : BaseCfgOk cV) : RelCT isa Pre2 (part "vg_p521_verify_scalars" before) Mid2 := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂
  obtain ⟨_, _, w₁, g₁, -, m₁⟩ := before_ok hc h₁
  obtain ⟨_, _, w₂, g₂, -, m₂⟩ := before_ok hc h₂
  have base : s₁.gpr .x3 = s₂.gpr .x3 := hp.ptrs.2 .x3 (by decide)
  have sp : s₁'.sp = s₂'.sp := (Exec.rdwr e₁).2.2.trans (hp.ptrs.1.trans (Exec.rdwr e₂).2.2.symm)
  obtain ⟨_, f₁, _⟩ := part_inv e₁
  obtain ⟨_, f₂, _⟩ := part_inv e₂
  obtain ⟨_, rfl⟩ := Exec.det e₁ w₁
  obtain ⟨_, rfl⟩ := Exec.det e₂ w₂
  exact ⟨before_ct _ _ _ _ _ _ trivial trivial (around_pub (partIn_around _) (partIn_around _) hp).ptrs f₁ f₂,
    s₁, s₂, h₁, h₂, hp, ⟨g₁, m₁⟩, ⟨g₂, by rw [base]; exact m₂⟩, sp⟩

theorem verify_ct (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) (hq : BaseCfgOk cV) :
    ConstantTime isa (VPreT cV "VG_P521_GTAB" gwords) (JacPublicT cV "VG_P521_GTAB") verify := by
  have q : RelCT isa Mid2 points (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := fun _ _ _ _ _ _ ⟨_, _, hs, ht, h⟩ =>
    points_relCT hc H hT hq hs ht _ _ _ _ _ _ h
  have l : RelCT isa (AArch64.Taint.Agree (Taint.ofRegs [.x0])) (part "vg_p521_verify_final" (Impl.Ecdsa.Verify.AArch64.Cfg.tail cV)) fun _ _ => True :=
    part_ct (A' := AArch64.Taint.Agree (Taint.ofRegs [.x0])) (B' := fun _ _ => True)
      (fun _ _ _ _ _ _ h e₁ e₂ => ⟨tail_ct _ _ _ _ _ _ trivial trivial h e₁ e₂, trivial⟩)
      (fun s t h => ⟨h.1, fun r hr => by
        have hr' := hr
        rw [Taint.mem_ofRegs, List.mem_singleton] at hr'
        subst hr'
        rw [(partIn_around s).gpr _ (by decide) (by decide), (partIn_around t).gpr _ (by decide) (by decide)]
        exact h.2 _ hr⟩) fun _ _ _ => trivial
  exact fun _ _ _ _ _ _ hs ht hp e₁ e₂ => (((before_rel hq).seq (q.seq l)) _ _ _ _ _ _ ⟨hs, ht, hp⟩ e₁ e₂).1

theorem around_keep : (CallsKeepN (part "vg_p521_verify_scalars" before) ∧ KeepsUntouched (part "vg_p521_verify_scalars" before)) ∧
    CallsKeepN (part "vg_p521_verify_final" (Impl.Ecdsa.Verify.AArch64.Cfg.tail cV)) ∧
    KeepsUntouched (part "vg_p521_verify_final" (Impl.Ecdsa.Verify.AArch64.Cfg.tail cV)) := by
  have h1 : abiK (part "vg_p521_verify_scalars" before) = true := by lit_decide
  have h2 : abiK (part "vg_p521_verify_final" (Impl.Ecdsa.Verify.AArch64.Cfg.tail cV)) = true := by lit_decide
  exact ⟨⟨abiK_callsKeep h1, abiK_untouched h1⟩, abiK_callsKeep h2, abiK_untouched h2⟩

/-- The registers that the verifier's first and last parts do not save. -/
theorem verify_untouched (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) (hq : BaseCfgOk cV) {s t : State} {l : List Leak} (hp : VPreT cV "VG_P521_GTAB" gwords s) (he : Exec isa verify s l t) :
    ∀ r ∈ untouched, t.gpr r = s.gpr r := by
  cases he with
  | seq ea he =>
    cases he with
    | seq eb et =>
      obtain ⟨_, _, wa, _, _, m⟩ := before_ok hq hp
      obtain ⟨_, rfl⟩ := Exec.det ea wa
      obtain ⟨_, _, wb, f⟩ := (sum_ok hc H hT hq m hp.tbl (peerPt_onCurve hq _ _ _) (m.peer_rep hq H.law)).2.2
      obtain ⟨_, rfl⟩ := Exec.det eb wb
      exact fun r hr => (untouched_keepN et around_keep.2.1 around_keep.2.2 r hr).trans ((f.un r hr).trans (untouched_keepN ea around_keep.1.1 around_keep.1.2 r hr))

end VG.Proof.Ecdsa.Verify.AArch64.P521.Limbs
