module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
public import VerifiedGarbage.Proof.Fe58.AArch64.P521Joint
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Limbs
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.PubNafTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointPoints
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedSource
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Wide9
public import VerifiedGarbage.Proof.P521.GTable9
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointPointsTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointChecks
import VerifiedGarbage.Proof.Ecdsa.Verify
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Checks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Checks
meta import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Limbs
public import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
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
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Wide
import VerifiedGarbage.Proof.Weierstrass.JacAdd
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPrefix
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedTable
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedBridge
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-! # P-521 verification's `[u]G + [v]Q` in 58-bit limbs (AArch64)

Each part is proven correct and constant time for what is public in one go
(`Proof/Fe58/AArch64/P521Joint.lean`'s `D`), from the state where the sum starts. -/

@[expose] public section


/-! ## The verifier with its scalars called -/

section

namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (U V)

variable {c : Cfg}

/-- `verify_of_joint`, its scalars a call (`front`) that establishes what `mid_ok` does. -/
theorem verify_of_front (hc : CfgOk c) {ts : String} {ws : List (BitVec 64)} (hC : Law c.C) (front points tail program : Prog isa)
    (heq : program =
      .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) (.seq (.seq (c.setupP (some D))
      (.seq (bits (c.sl K) (bitsAt c.n 0) (8*c.n)) (.block [])))
      (.seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) (.seq (.block (Impl.Ecdh.AArch64.Cfg.peer c))
      (.seq (Impl.Ecdh.AArch64.Cfg.validate c) (.seq front
      (.seq points tail)))))))
    (hfront : ∀ {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}, Front c s₀ base g s →
      WP isa front s fun t => Mid c s₀ base g t)
    (htail : ∀ {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}, FinalState c s₀ base g s →
      WP isa tail s fun s' =>
      (∀ r ∈ VG.Impl.Ecdsa.AArch64.Cfg.saved.map Prod.fst, s'.gpr r = g r) ∧ ∃ xo, xo < c.C.p ∧
        Fin.ofNat c.C.p xo = tmv c.C c.n base s (c.sl RX) * tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2) ∧
        (s'.gpr .x0).setWidth 32 = if (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧
          (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧ sv c base s RZ ≠ 0 ∧
          Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀) then 1 else 0)
    (hpoints : ∀ {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State},
      Mid c s₀ base g s → TblPreW ws s₀ (s₀.syms ts) base →
      ∀ {P : Point c.C},onCurve c.C P=true →
      Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
        (tmv c.C c.n base s (c.sl ONEP)) P →
      WP isa points s fun t => FinalState c s₀ base g t ∧
        Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
          (tmv c.C c.n base t (c.sl RZ))
          (add (mul (sv c base s U) (G c.C)) (mul (sv c base s V) P)))
    {s₀ : State} (hp : VPreT c ts ws s₀) :
    WP isa program s₀ fun s' =>
      (∀ r∈Cfg.saved.map Prod.fst,s'.gpr r=s₀.gpr r) ∧ VPost c s₀ s' := by
  have hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  rw [heq]
  refine front_ok hc hp.front fun g s₁ hg hF => WP.seq (WP.mono (hfront hF) fun s₂ hM => ?_)
  have F₂ := hM.fixed
  have h1 := onep_tmv hc F₂
  -- The point the window method multiplies.
  let P := peerPt c (s₀.mem (s₀.gpr .x0) = 4) (keyX c s₀) (keyY c s₀)
  have hPc : onCurve c.C P = true := peerPt_onCurve hc _ _ _
  have hQ : Rep c.C (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl PX)) (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl PY))
      (tmv c.C c.n (s₀.gpr .x3) s₂ (c.sl ONEP)) P := by
    rw [h1]
    exact peerPt_rep hC _ _ _ hM.px hM.py
  refine WP.seq (WP.mono (hpoints hM hp.tbl hPc hQ) fun s₃ ⟨hP,hR⟩ => ?_)
  refine WP.mono (htail hP) fun s' ⟨saved,xo,hxo,hx,ret⟩ =>
    ⟨fun r hr => (saved r hr).trans (hg r hr),?_⟩
  -- The arguments as the specification reads them.
  have hlen : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).length = 2 * c.C.len + 1 := by
    rw [length_bytesAt]; omega_using []
  have hb0 : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).head? = some (s₀.mem (s₀.gpr .x0)) := by
    rw [peer_bytes]; rfl
  have hxv : ofBytes (((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).drop 1).take c.C.len) =
      keyX c s₀ := by
    rw [peer_bytes, List.drop_one, List.tail_cons, List.take_left' (length_bytesAt _ _ _)]
  have hyv : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x0) (1 + 2 * c.C.len)).drop (c.C.len + 1)) =
      keyY c s₀ := by
    rw [peer_bytes, List.drop_succ_cons, List.drop_left' (length_bytesAt _ _ _)]
  have hP' : ∀ h : Ecdh.Valid c.C (s₀.mem (s₀.gpr .x0)) (keyX c s₀) (keyY c s₀),
      P = .affine ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ := fun h => by
    show peerPt c _ _ _ = _
    unfold peerPt; rw [dite_eq_left ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩]
  have h16 : 2 * c.C.len = c.C.len + c.C.len := by omega_using []
  have hr : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (2 * c.C.len)).take c.C.len) = sigR c s₀ := by
    rw [h16, bytesAt_add, List.take_left' (length_bytesAt _ _ _)]
  have hs : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (2 * c.C.len)).drop c.C.len) = sigS c s₀ := by
    rw [h16, bytesAt_add, List.drop_left' (length_bytesAt _ _ _)]
  have hspec := Proof.Ecdsa.verify_eq hC hlen hb0 hxv hyv hP' hr hs hM.u_lt hM.v_lt hM.u hM.v hR hxo hx
  -- The conditions.
  have hz := not_congr (toM_eq_zero_iff hpR hP.rz_lt)
  have hiff : (Ecdh.Valid c.C (s₀.mem (s₀.gpr .x0)) (keyX c s₀) (keyY c s₀) ∧
      (1 ≤ sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (1 ≤ sigS c s₀ ∧ sigS c s₀ < c.C.n) ∧
      tmv c.C c.n (s₀.gpr .x3) s₃ (c.sl RZ) ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)) ↔
      ((KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧
        sv c (s₀.gpr .x3) s₃ RZ ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)) := by
    constructor
    · rintro ⟨⟨h4, hx, hy, hcv⟩, hr, hs, hZ, he⟩
      exact ⟨⟨⟨⟨⟨h4, hx⟩, hy⟩, hcv⟩, hr, hs⟩, hz.mp hZ, he⟩
    · rintro ⟨⟨⟨⟨⟨h4, hx⟩, hy⟩, hcv⟩, hr, hs⟩, hZ, he⟩
      exact ⟨⟨h4, hx, hy, hcv⟩, hr, hs, hz.mpr hZ, he⟩
  unfold VPost
  rw [hashToInt_eq c, hspec, ret]
  by_cases h : (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) ∧
      sv c (s₀.gpr .x3) s₃ RZ ≠ 0 ∧ Fin.ofNat c.C.n xo = Fin.ofNat c.C.n (sigR c s₀)
  · rw [ite_eq_left (decide_eq_true (hiff.mpr h)), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp (of_decide_eq_true h'))), ite_eq_right h]

theorem front_cut {front points tail : Prog isa} {s s' : State} {t : List Leak}
    (he : Exec isa (.seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) <| .seq (Impl.Ecdh.AArch64.Cfg.prefixWith c (some D)) <|
      .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) <| .seq (.block (Impl.Ecdh.AArch64.Cfg.peer c)) <|
      .seq (Impl.Ecdh.AArch64.Cfg.validate c) <| .seq front <|
      .seq points tail) s t s') :
    ∃ a b tp tq tt, Exec isa (.seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.args c)) <| .seq (Impl.Ecdh.AArch64.Cfg.prefixWith c (some D)) <|
      .seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.loadS c)) <| .seq (.block (Impl.Ecdh.AArch64.Cfg.peer c)) <|
      .seq (Impl.Ecdh.AArch64.Cfg.validate c) front) s tp a ∧ Exec isa points a tq b ∧
      Exec isa tail b tt s' ∧ t = tp ++ tq ++ tt := by
  cases he with
  | seq e0 e => cases e with
    | seq e1 e => cases e with
      | seq e2 e => cases e with
        | seq e3 e => cases e with
          | seq e4 e => cases e with
            | seq e5 e => cases e with
              | seq ep et =>
                exact ⟨_, _, _, _, _, .seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 e5)))), ep, et,
                  by simp only [List.append_assoc]⟩

end VG.Proof.Ecdsa.Verify.AArch64

end

namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Limbs

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 (tfwd tbackL jmult QD GD)
open VG.Proof.Fe58.AArch64 (Crv M look Ar Fr T Kv Two Tbl tR lpV wnum R55 wv ev)
open VG.Proof.Fe58.AArch64.Joint (D fcD relD J0 Jo JR Gen Dig DigW gA aK xyz AcPt)
open VG.Impl.Mont VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 hiding D
open VG.Impl.Ecdsa.Verify.AArch64 (U V RM')
open VG.Impl.Ecdsa.Verify.AArch64.P521Limbs
open VG.Impl.Ecdh.AArch64.P521Window (table)
open VG.Impl.Fe58.AArch64.Area (near enter leave at_)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdh.AArch64.Area VG.Proof.Ecdh.AArch64.P521.Window
open VG.Proof.Ecdsa.Verify.AArch64.P521.Joint (FixedGenerator pointRanges gwords_length)
open VG.Impl.Ecdsa.Verify.AArch64.P521Joint (gwords)
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Proof.Ecdh.AArch64

/-! ## What every part keeps -/

/-- What the sum may write: the limbs' part, with the digits. -/
def limbW : List (Nat × Nat) := mulW p521 ++ [(3304, 577), (1072, 1154)]

/-- The registers that the caller needs. -/
abbrev kept : List Reg := [.x0, .x26, .x27, .x28]

/-- A part, from `s` to `t`. -/
structure Kp (base : Addr) (s t : State) : Prop where
  gpr : ∀ r ∈ kept, t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  syms : t.syms = s.syms
  mem : Unch base limbW s.mem t.mem

theorem Kp.refl (base : Addr) (s : State) : Kp base s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
theorem Kp.trans {base : Addr} {s t u : State} (h : Kp base s t) (k : Kp base t u) : Kp base s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp, k.syms.trans h.syms,
    (h.mem.trans k.mem).mono fun _ hw => (List.mem_append.mp hw).elim id id⟩

/-- A part that keeps the registers and what is outside `limbW`. -/
theorem wpK {base : Addr} {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s fun t => Q t ∧ (∀ r ∈ kept, t.gpr r = s.gpr r) ∧ Unch base limbW s.mem t.mem) :
    WP isa c s fun t => Q t ∧ Kp base s t := by
  obtain ⟨l, t, he, hq, hg, hm⟩ := h
  exact ⟨l, t, he, hq, hg, (Exec.rdwr he).1, (Exec.rdwr he).2.1, (Exec.rdwr he).2.2, Exec.syms he, hm⟩

theorem wpP {base : Addr} {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s fun t => Part (mulW p521) base s t ∧ Q t) : WP isa c s fun t => Q t ∧ Kp base s t :=
  wpK (WP.mono h fun t ⟨p, q⟩ => ⟨q, fun r hr => p.gpr r (by revert r; decide), p.mem.mono fun _ h => List.mem_append_left _ h⟩)

/-- What the sum multiplies, and where: all of it is public. -/
structure In where
  base : Addr
  τ : Addr
  sp : BitVec 64
  P : Point p521.C
  X : Fe p521.C
  Y : Fe p521.C
  u : Nat
  v : Nat

/-- The area of the limbs. -/
abbrev In.b (p : In) : Addr := p.base + 4096#64

/-- What the sum starts from. -/
structure St (p : In) (s : State) : Prop where
  w : NafWinState p521 p.base p.P p.v s
  x : tmv p521.C p521.n p.base s (p521.sl PX) = p.X
  y : tmv p521.C p521.n p.base s (p521.sl PY) = p.Y
  u : sv p521 p.base s U = p.u
  g : FixedGenerator p521.C p.base 8192 (G p521.C) p.τ s
  t : TblMem s p.τ gwords
  o : ∀ i < gwords.length, ∀ b < 8, size ≤ ofs p.base (p.τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)
  sp : s.sp = p.sp

theorem limbW_apart : ∀ i ∈ [PX, PY, ONEP, U, V, RM', K], ∀ w ∈ limbW, p521.sl i + 72 ≤ w.1 ∨ w.1 + w.2 ≤ p521.sl i := by decide +kernel

theorem limbW_fixed : FixedOk p521 limbW := by unfold FixedOk; decide +kernel

theorem limbW_le : ∀ w ∈ limbW, w.1 + w.2 ≤ 8192 := by decide +kernel

section
variable {p : In} {base : Addr} {s t : State}

theorem Kp.sv (h : Kp base s t) {i : Nat} (hi : i ∈ [PX, PY, ONEP, U, V, RM', K]) : sv p521 base t i = sv p521 base s i :=
  h.mem.wordsVal (limbW_apart i hi) (by revert i; decide)

theorem Kp.scr (h : Kp base s t) (hs : Scr s base size) : Scr t base size :=
  ⟨(h.gpr _ (by simp)).trans hs.x0, by rw [h.wr]; exact hs.wr, hs.nowrap, hs.enc⟩

theorem St.keep (hc : CfgOk p521) (h : St p s) (k : Kp p.base s t) : St p t := by
  have tv {i : Nat} (hi : i ∈ [PX, PY, ONEP, U, V, RM', K]) : tmv p521.C p521.n p.base t (p521.sl i) = tmv p521.C p521.n p.base s (p521.sl i) := by
    show toM _ _ (Ecdsa.AArch64.sv p521 p.base t i) = toM _ _ (Ecdsa.AArch64.sv p521 p.base s i)
    rw [k.sv hi]
  obtain ⟨g, F⟩ := h.w.fixed
  refine ⟨⟨k.scr h.w.scr, ⟨g, F.unch hc.n10 h.w.scr.nowrap limbW_fixed k.mem⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, h.g.unch k.mem limbW_le k.rd k.wr k.syms,
    h.t.unch (by rw [k.rd, k.wr]) fun i hi b hb => k.mem _ fun w hw => .inr (Nat.le_trans (limbW_le w hw) (h.o i hi b hb)), h.o, k.sp.trans h.sp⟩
  · rw [k.sv (by simp)]; exact h.w.px
  · rw [k.sv (by simp)]; exact h.w.py
  · rw [tv (by simp), tv (by simp), tv (by simp)]; exact h.w.rep
  · rw [k.sv (by simp)]; exact h.w.scalar
  · rw [tv (by simp)]; exact h.x
  · rw [tv (by simp)]; exact h.y
  · rw [k.sv (by simp)]; exact h.u

end

/-! ## The parts -/

abbrev C := p521.C

/-- The state `t`, from `x`. -/
structure At (p : In) (x t : State) : Prop where
  st : St p x
  k : Kp p.base x t

theorem At.now {p : In} {x t : State} (hc : CfgOk p521) (h : At p x t) : St p t := h.st.keep hc h.k
theorem At.then {p : In} {x s t : State} (h : At p x s) (k : Kp p.base s t) : At p x t := ⟨h.st, h.k.trans k⟩

/-- The first half of the table, and the inverse that the second half takes. -/
def Hf (p : In) (t : State) : Prop := ∃ w f, w * f = 1 ∧ wv C (look p.b t) 16 = w * R55 C ∧ Half 8 p.P f (look p.b t)

theorem table_ct : FieldCT (table p521) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem table_D (hc : CfgOk p521) (H : Crv C) (p : In) (hP : onCurve C p.P = true) :
    D (table p521) (fun x s => St p x ∧ Kp p.base x s) fun x t => At p x t ∧ Hf p t := by
  refine fcD (a := p.base) (S := p.sp) table_ct (fun x s ⟨h, k⟩ => ⟨k.sp.trans h.sp, (k.gpr _ (by simp)).trans h.w.scr.x0⟩) fun x s ⟨h, k⟩ => ?_
  have h' := h.keep hc k
  obtain ⟨g, F⟩ := h'.w.fixed
  have r := h'.w.rep
  rw [onep_tmv hc F] at r
  have h0 : p.P ≠ .infinity := fun e => H.law.one_ne_zero (r.z_eq_zero_iff.mpr e)
  exact WP.mono (wpP (table_ok hc rfl (by decide +kernel) (by decide +kernel) H h'.w.scr F hP h0 (InvJ.of_rep01 r (.inl rfl)))) fun t ⟨q, k'⟩ => ⟨⟨h, k.trans k'⟩, q⟩

theorem Hf.of {p : In} {s t : State} (h : Hf p s) (k : ∀ i < 495, (look p.b t).w i = (look p.b s).w i) : Hf p t := by
  obtain ⟨w, f, hi, hw, hf⟩ := h
  have g (n : Nat) (hn : n < 50) : VG.Proof.Fe58.AArch64.Sm (look p.b t) n (look p.b s) n := fun i hi => k _ (by omega)
  exact ⟨w, f, hi, (g 16 (by decide)).wv.trans hw, hf.sm (by decide) fun n _ h => g n h⟩

/-- Both scalars' digits. -/
structure Dg (p : In) (t : State) : Prop where
  g : ∀ j < 1154, t.mem (off p.base (1072 + j)) = FastNaf.wbyte p.u j
  q : ∀ j < 577, t.mem (off p.base (3304 + j)) = FastNaf.byte 5 p.v j

theorem prep_checks : PubNaf.PrepChecks Impl.Ecdsa.Verify.AArch64.P521Limbs.K (p521.sl V) where
  init := by reg_ct [.x0]
  step := by reg_ct (PubNaf.prepPublic 9)

theorem prep9_checks : PubNafWide.Prep9Checks Impl.Ecdsa.Verify.AArch64.P521Limbs.KG (p521.sl U) where
  init := by reg_ct [.x0]
  step := by reg_ct (PubNaf.prepPublic 9)

theorem regs9 : PubNaf.Regs 9 := PubNaf.regs_ok9 9 (by decide) (by decide)

theorem clobs_kept : ∀ r ∈ kept, r ∉ PubNaf.clobs 9 := by decide

theorem prep_D (hc : CfgOk p521) (p : In) : D prep (fun x t => At p x t ∧ Hf p t) fun x t => (At p x t ∧ Hf p t) ∧ Dg p t := by
  have out {s t : State} {d n : Nat} (o : Outside p.base d n s.mem t.mem) (hd : (d, n) ∈ [(3304, 577), (1072, 1154)]) (h : d + n ≤ 4096) : Unch p.base limbW s.mem t.mem ∧
      ∀ i < 495, (look p.b t).w i = (look p.b s).w i :=
    ⟨o.unch.mono fun w hw => by rw [List.mem_singleton.mp hw]; exact List.mem_append_right _ hd,
      fun i hi => look_keep o.unch (by omega) fun w hw => .inr (by rw [List.mem_singleton.mp hw]; omega)⟩
  refine D.seq (J := fun x t => (At p x t ∧ Hf p t) ∧ ∀ j < 1154, t.mem (off p.base (1072 + j)) = FastNaf.wbyte p.u j)
    (relD (PubNafWide.prep9_relCT (base := p.base) (size := size) Impl.Ecdsa.Verify.AArch64.P521Limbs.KG regs9 (by decide) (by decide) (by decide) (by decide) prep9_checks)
    (fun x y s t hx hy => ?_) fun x s h => ?_) (relD (PubNaf.prep_relCT (base := p.base) (size := size) Impl.Ecdsa.Verify.AArch64.P521Limbs.K regs9 (by decide) (by decide) (by decide) (by decide) prep_checks) (fun x y s t hx hy => ?_) fun x s h => ?_)
  · have a := hx.1.now hc
    have b := hy.1.now hc
    exact ⟨a.w.scr, b.w.scr, a.sp.trans b.sp.symm, a.u.trans b.u.symm⟩
  · have a := h.1.now hc
    refine WP.mono (wpK (WP.mono (PubNafWide.prep9_ok Impl.Ecdsa.Verify.AArch64.P521Limbs.KG regs9 a.w.scr (src := p521.sl U) (by decide) (by decide) (by decide) (by decide)) fun t ⟨d, k, o⟩ =>
      ⟨(⟨d.digits, o⟩ : _ ∧ _), fun r hr => k.gpr r (clobs_kept r hr), (out (d := 1072) o (by decide) (by decide)).1⟩)) fun t ⟨⟨d, o⟩, k⟩ => ⟨⟨h.1.then k, h.2.of (out (d := 1072) o (by decide) (by decide)).2⟩, fun j hj => ?_⟩
    rw [← a.u]; exact d j hj
  · have a := hx.1.1.now hc
    have b := hy.1.1.now hc
    exact ⟨a.w.scr, b.w.scr, a.sp.trans b.sp.symm, a.w.scalar.trans b.w.scalar.symm⟩
  · have a := h.1.1.now hc
    refine WP.mono (wpK (WP.mono (PubNaf.prep_ok Impl.Ecdsa.Verify.AArch64.P521Limbs.K regs9 a.w.scr (src := p521.sl V) (by decide) (by decide) (by decide) (by decide)) fun t ⟨d, k, o⟩ =>
      ⟨(⟨d, o⟩ : _ ∧ _), fun r hr => k.gpr r (clobs_kept r hr), (out (d := 3304) o (by decide) (by decide)).1⟩)) fun t ⟨⟨d, o⟩, k⟩ => ⟨⟨h.1.1.then k, h.1.2.of (out (d := 3304) o (by decide) (by decide)).2⟩, fun j hj => ?_, fun j hj => ?_⟩
    · refine (o.unch.byte (fun w hw => ?_) ?_).trans (h.2 j hj)
      · rw [List.mem_singleton.mp hw]
        exact .inl (show 1072 + j + 1 ≤ 3304 by omega)
      · have := a.w.scr.nowrap; omega
    · rw [← a.w.scalar]; exact d.digits j hj

theorem dig_at (base : Addr) {d n k : Nat} (j : Nat) (h : d + n = 4096 + k) : base + 4096#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 (j + k) = off base (n + j) := by
  have e : BitVec.ofNat 64 d + BitVec.ofNat 64 n = 4096#64 + BitVec.ofNat 64 k := by rw [← BitVec.ofNat_add, h, BitVec.ofNat_add]
  rw [off, BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 d = x, BitVec.ofNat 64 n = y, BitVec.ofNat 64 j = z, BitVec.ofNat 64 k = w at *
  grind

theorem dig_of {base : Addr} {y s : State} (hs : Scr y base size) (hw : s.wr = y.wr) {d n w k : Nat} (h : d + n = 4096 + 1) (hd : ∀ j < 577, s.mem (off base (n + j)) = FastNaf.byte w k j) : Dig (base + 4096#64) d w k s := by
  intro j hj
  rw [dig_at base j h]
  exact ⟨⟨_, List.mem_append_right _ (hw ▸ hs.wr), hs.contains (by simp only [size]; omega) (by decide)⟩, hd j (by omega)⟩

theorem digW_of {base : Addr} {y s : State} (hs : Scr y base size) (hw : s.wr = y.wr) {d n k : Nat} (h : d + n = 4096 + 2) (hd : ∀ j < 1154, s.mem (off base (n + j)) = FastNaf.wbyte k j) : DigW (base + 4096#64) d k s := by
  intro j hj
  rw [dig_at base j h]
  exact ⟨⟨_, List.mem_append_right _ (hw ▸ hs.wr), hs.contains (by simp only [size]; omega) (by decide)⟩, hd j (by omega)⟩

theorem wnum_wv {m : Mem} {T : Addr} (i : Nat) {o : Nat} {f : Nat → Nat} (hf : ∀ k < 9, f k = (word m (T + BitVec.ofNat 64 (144 * i)) (o + 8 * k)).toNat) : wnum f = wordsVal m (T + BitVec.ofNat 64 (144 * i)) o 9 := by
  rw [VG.Proof.Fe58.AArch64.wnum_congr hf]
  simp only [wnum, VG.Proof.Fe58.AArch64.sumN, wordsVal, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  omega

theorem gen_of (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {base τ : Addr} {s : State} (ht : TblMem s τ gwords)
    (ho : ∀ i < gwords.length, ∀ b < 8, size ≤ ofs base (τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) (hy : s.syms "VG_P521_GTAB" = τ) : Gen (base + 4096#64) τ (G C) s := by
  rw [gwords_length] at ho
  refine ⟨hy, fun i hi k hk => ?_, fun i hi k hk c hc => ?_, fun i hi => ?_⟩
  · obtain ⟨r, hr, hc⟩ := ht.rd
    rw [gwords_length] at hc
    rw [gA, Offset.add_add]
    exact ⟨r, hr, Region.contains_off hc (by omega)⟩
  · have := ho (18 * i + k) (by omega) c hc
    rw [show 8 * (18 * i + k) = 144 * i + 8 * k by omega, ← Offset.add_add] at this
    rw [gA]
    simp only [ofs, size] at this ⊢
    rw [sub_sub]
    generalize τ + BitVec.ofNat 64 (144 * i) + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 c - base = y at *
    bv_omega
  · obtain ⟨-, q⟩ := Joint.FixedGenerator.entry hc H.law hT ht (i + 1) (by omega) (by omega)
    rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega, Nat.add_sub_cancel] at q
    refine ⟨_, _, q, ?_, ?_⟩
    · rw [wnum_wv i (o := 0) fun k _ => by rw [Nat.zero_add]; rfl]; exact wv_toM H _
    · rw [wnum_wv i (o := 72) fun k _ => by rw [show 72 + 8 * k = 8 * (9 + k) by omega]; rfl]; exact wv_toM H _

/-- On the area, entered from `y`. -/
structure Nr (p : In) (x y t : State) : Prop where
  k : At p x y
  d : Dg p y
  f : Fr p.b y t
  e : t.syms = y.syms
  v : Sv p.b y.gpr (look p.b t)

/-- The sum, as the loop leaves it. -/
def Out (p : In) (t : State) : Prop :=
  let a := xyz (aK (G C) p.P p.u p.v 0)
  Two C (look p.b t) 16 (a.1 * a.2.2) ∧ Two C (look p.b t) 18 a.2.1 ∧ Two C (look p.b t) 20 (a.2.2 * a.2.2 * a.2.2)

theorem Two.of {m m' : M} {n : Nat} {x : Fe C} (h : Two C m n x) (hw : m'.w = m.w) : Two C m' n x :=
  h.sm (fun _ _ => congrFun hw _) fun _ _ => congrFun hw _

theorem enter_ct : FieldCT (.block enter) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)
theorem tback_ct : FieldCT (tbackL 8) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)
theorem leave_ct : FieldCT (.block leave) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem near_D (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa} (hD : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk C b dbl) (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa} (hA : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk C b madd) (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) (p : In) :
    D (near (.seq (tbackL 8) (jmult dbl madd))) (fun x t => (At p x t ∧ Hf p t) ∧ Dg p t) fun x t => At p x t ∧ Out p t := by
  refine D.seq (J := fun x t => ∃ y, Nr p x y t ∧ Hf p t) (fcD (a := p.base) (S := p.sp) enter_ct (fun x s h => ?_) fun x s h => ?_) (D.seq (D.seq (J := fun x t => ∃ y, Nr p x y t ∧ Tbl p.b 8 p.P (look p.b t))
    (fcD (a := p.b) (S := p.sp) tback_ct (fun x s ⟨y, h, _⟩ => ⟨?_, h.v.x0⟩) fun x s ⟨y, n, h⟩ => ?_) ((VG.Proof.Fe58.AArch64.Joint.jmult_D (b := p.b) (τ := p.τ) (S := p.sp) (G := G C) (Q := p.P) (u := p.u) (v := p.v) H (hD _) hdc (hA _) hac).ix fun x s ⟨y, n, h⟩ => ?_))
    (fcD (a := p.b) (S := p.sp) leave_ct (fun x t ⟨s, ⟨y, n, h⟩, ⟨j, f⟩, e⟩ => ⟨?_, ?_⟩) fun x t ⟨s, ⟨y, n, h⟩, ⟨j, f⟩, e⟩ => ?_))
  · have a := h.1.1.now hc
    exact ⟨a.sp, a.w.scr.x0⟩
  · have a := h.1.1.now hc
    exact WP.mono_syms (enter_ok (m := look p.b s) (congrArg (· + 4096#64) a.w.scr.x0) s (ar_at a.w.scr) rfl) fun t ⟨⟨v, w, _⟩, f⟩ e => ⟨s, ⟨h.1.1, h.2, f, e, v⟩, h.1.2.of w⟩
  · exact h.f.sp.trans (h.k.now hc).sp
  · have a := n.k.now hc
    obtain ⟨w, f, hi, hw, hf⟩ := h
    refine WP.mono_syms (VG.Proof.Fe58.AArch64.tbackL_ok H (show 2 ≤ 8 ∧ 8 ≤ 16 by decide) (show 9 * (26 + 3 * 8) ≤ 512 by decide) n.v.x0 (w := w) hw hi hf.c hf.tb hf.e s ((ar_at a.w.scr).of n.f) rfl) fun t ⟨⟨q, l, k⟩, g⟩ e => ⟨y, ⟨n.k, n.d, n.f.trans g, e.trans n.e, n.v.kv (V := lpV) l ?_⟩, q⟩
    exact (Kv.refl tR lpV (fun j => j < 450) _).trans k (by decide) (by decide) fun i h => by simp only [VG.Proof.Fe58.AArch64.tW] at h; omega
  · have a := n.k.now hc
    have u := fr_mem n.f
    have m {d : Nat} (h : d + 1 ≤ 4096) : s.mem (off p.base d) = y.mem (off p.base d) := u.byte (fun w hw => by rw [List.mem_singleton.mp hw]; exact .inl h) (by omega)
    refine ⟨rfl, ⟨(ar_at a.w.scr).of n.f, n.f.sp.trans a.sp, dig_of a.w.scr n.f.wr (n := 3304) (by decide) fun j hj => (m (by omega)).trans (n.d.q j hj),
      digW_of a.w.scr n.f.wr (n := 1072) (by decide) fun j hj => (m (by omega)).trans (n.d.g j hj),
      gen_of hc H hT (a.t.unch (by rw [n.f.rd, n.f.wr]) fun i hi b hb => u _ fun w hw => ?_) a.o (by rw [n.e]; exact a.g.symbol)⟩, h⟩
    rw [List.mem_singleton.mp hw]
    exact .inr (a.o i hi b hb)
  · exact (n.f.trans f).sp.trans (n.k.now hc).sp
  · exact (j.fr.g _ (by decide)).trans n.v.x0
  · have a := n.k.now hc
    refine WP.mono_syms (leave_ok (n.v.kv j.l1 j.fr) t (((ar_at a.w.scr).of n.f).of f) rfl) fun z ⟨⟨x0, r, _, w⟩, g⟩ e' => ⟨n.k.then ⟨fun r' hr => ?_, ?_, ?_, ?_, ?_, ?_⟩, Two.of j.x w, Two.of j.y w, Two.of j.z w⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr
      · rw [a.w.scr.x0]
        have x0 : z.gpr .x0 + 4096#64 = p.base + 4096#64 := x0
        exact (BitVec.add_left_inj _).mp x0
      · exact r r' (List.mem_cons_of_mem _ (by simpa using hr))
    · exact ((n.f.trans f).trans g).rd
    · exact ((n.f.trans f).trans g).wr
    · exact ((n.f.trans f).trans g).sp
    · exact e'.trans (e.trans n.e)
    · exact (fr_mem ((n.f.trans f).trans g)).mono fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..

/-- The sum in the caller's slots. -/
structure Su (p : In) (t : State) : Prop where
  xl : sv p521 p.base t RX < C.p
  zl : sv p521 p.base t RZ < C.p
  x : tmv C p521.n p.base t (p521.sl RX) = (xyz (aK (G C) p.P p.u p.v 0)).1 * (xyz (aK (G C) p.P p.u p.v 0)).2.2
  y : tmv C p521.n p.base t (p521.sl RY) = (xyz (aK (G C) p.P p.u p.v 0)).2.1
  z : tmv C p521.n p.base t (p521.sl RZ) = (xyz (aK (G C) p.P p.u p.v 0)).2.2 * (xyz (aK (G C) p.P p.u p.v 0)).2.2 * (xyz (aK (G C) p.P p.u p.v 0)).2.2

theorem sl_apart : ∀ i ∈ [RX, RY, RZ], p521.sl i + 72 ≤ 4096 ∧ ∀ j ∈ [RX, RY, RZ], i ≠ j → p521.sl j + 72 ≤ p521.sl i ∨ p521.sl i + 72 ≤ p521.sl j := by decide

theorem two_up {base : Addr} {s t : State} {n i : Nat} {x : Fe C} (h : Two C (look (base + 4096#64) s) n x) (hi : i ∈ [RX, RY, RZ]) (hn : n < 50) (u : Unch base (slW p521 [i]) s.mem t.mem) :
    Two C (look (base + 4096#64) t) n x := by
  have k (j : Nat) (hj : j < 512) : (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j := look_keep u hj fun w hw => .inr (by
    rw [List.mem_singleton.mp hw]
    exact Nat.le_trans (sl_apart i hi).1 (by omega))
  exact h.sm (fun j hj => k _ (by omega)) fun j hj => k _ (by omega)

theorem sv_up {base : Addr} {s t : State} {i j : Nat} (hi : i ∈ [RX, RY, RZ]) (hj : j ∈ [RX, RY, RZ]) (hij : i ≠ j) (u : Unch base (slW p521 [i]) s.mem t.mem) : sv p521 base t j = sv p521 base s j :=
  u.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact (sl_apart i hi).2 j hj hij) (by have := (sl_apart j hj).1; show p521.sl j + 72 ≤ _; omega)

theorem sum_ct : FieldCT (.block sum) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem sum_D (hc : CfgOk p521) (H : Crv C) (p : In) : D (.block sum) (fun x t => At p x t ∧ Out p t) fun x t => (At p x t ∧ Su p t) ∧ t.gpr .x2 = mask (sv p521 p.base t RZ = 0) := by
  refine fcD (a := p.base) (S := p.sp) sum_ct (fun x s ⟨h, _⟩ => ?_) fun x s ⟨h, o⟩ => ?_
  · have a := h.now hc
    exact ⟨a.sp, a.w.scr.x0⟩
  have a := h.now hc
  have hp : Impl.Mont.AArch64.P521.prime = C.p := by decide +kernel
  refine WP.mono (wpK (Q := fun t => Su p t ∧ t.gpr .x2 = mask (sv p521 p.base t RZ = 0)) ?_) fun t ⟨q, k⟩ => ⟨⟨h.then k, q.1⟩, q.2⟩
  rw [sum, List.append_assoc, List.append_assoc]
  refine WP.block_append_iff.2 (WP.mono (two_ok (W := mulW p521) (c := p521) rfl H hp a.w.scr (n := 16) (i := RX) (by decide) (by simp) o.1) fun t1 ⟨v1, p1, u1⟩ => ?_)
  refine WP.block_append_iff.2 (WP.mono (two_ok (W := mulW p521) (c := p521) rfl H hp (p1.scr a.w.scr) (n := 18) (i := RY) (by decide) (by simp) (two_up o.2.1 (by simp) (by decide) u1)) fun t2 ⟨v2, p2, u2⟩ => ?_)
  refine WP.block_append_iff.2 (WP.mono (two_ok (W := mulW p521) (c := p521) rfl H hp ((p1.trans p2).scr a.w.scr) (n := 20) (i := RZ) (by decide) (by simp) (two_up (two_up o.2.2 (by simp) (by decide) u1) (by simp) (by decide) u2)) fun t3 ⟨v3, p3, u3⟩ => ?_)
  have p' := (p1.trans p2).trans p3
  refine WP.mono (zeroMask_ok (p'.scr a.w.scr) (by decide) (by decide) (by decide)) fun t ⟨z, k⟩ => ?_
  have e1 : sv p521 p.base t3 RX = sv p521 p.base t1 RX := (sv_up (by simp) (by simp) (by decide) u3).trans (sv_up (by simp) (by simp) (by decide) u2)
  have e2 : sv p521 p.base t3 RY = sv p521 p.base t2 RY := sv_up (by simp) (by simp) (by decide) u3
  have m (i : Nat) : sv p521 p.base t i = sv p521 p.base t3 i := by rw [sv, sv, k.mem]
  have tm {t t' : State} {i : Nat} (e : sv p521 p.base t i = sv p521 p.base t' i) : tmv C p521.n p.base t (p521.sl i) = tmv C p521.n p.base t' (p521.sl i) := by
    show toM _ _ (sv p521 p.base t i) = toM _ _ (sv p521 p.base t' i)
    rw [e]
  refine ⟨⟨⟨?_, ?_, (tm ((m _).trans e1)).trans v1.2, (tm ((m _).trans e2)).trans v2.2, (tm (m _)).trans v3.2⟩, ?_⟩, fun r hr => ?_, ?_⟩
  · rw [m, e1]; exact v1.1
  · rw [m]; exact v3.1
  · rw [m]; exact z
  · exact (k.gpr r (by revert r; decide)).trans (p'.gpr r (by revert r; decide))
  · rw [k.mem]; exact p'.mem.mono fun _ h => List.mem_append_left _ h

/-- What the sum may write, with the fallback. -/
def sumW : List (Nat × Nat) := limbW ++ pointRanges

/-- The sum. -/
structure Fi (p : In) (s t : State) : Prop where
  scr : Scr t p.base size
  un : ∀ r ∈ untouched, t.gpr r = s.gpr r
  mem : Unch p.base sumW s.mem t.mem
  x : sv p521 p.base t RX < C.p
  z : sv p521 p.base t RZ < C.p
  rep : Rep C (tmv C p521.n p.base t (p521.sl RX)) (tmv C p521.n p.base t (p521.sl RY)) (tmv C p521.n p.base t (p521.sl RZ)) (add (mul p.u (G C)) (mul p.v p.P))

theorem points_keep : CallsKeepN Impl.Ecdsa.Verify.AArch64.P521Joint.points ∧ KeepsUntouched Impl.Ecdsa.Verify.AArch64.P521Joint.points := by
  have h : abiK Impl.Ecdsa.Verify.AArch64.P521Joint.points = true := by lit_decide
  exact ⟨abiK_callsKeep h, abiK_untouched h⟩

theorem slow_D (hc : CfgOk p521) (H : Crv C) (p : In) (hP : onCurve C p.P = true) (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) :
    D Impl.Ecdsa.Verify.AArch64.P521Joint.points (fun x t => At p x t) (Fi p) := by
  refine relD (Joint.jointMul_relCT hc H.law H.ord (by decide) Joint.prep7_checks Joint.prep5_checks window_checks Joint.mixed_checks (base := p.base) (T := p.τ) (u := p.u) (v := p.v) hP) (fun x y s t hx hy => ?_) fun x s h => ?_
  · have a := hx.now hc
    have b := hy.now hc
    exact ⟨⟨a.w, b.w, a.sp.trans b.sp.symm, a.x.trans b.x.symm, a.y.trans b.y.symm⟩, a.u, b.u, a.g, b.g, hu, hv⟩
  · have a := h.now hc
    obtain ⟨g, F⟩ := a.w.fixed
    obtain ⟨l, t, he, hs, hm, hx, hz, hr⟩ := Joint.points_ok hc H.law H.ord (by decide) a.w.scr F a.w.px a.w.py a.g (a.u ▸ hu) (a.w.scalar ▸ hv) hP a.w.rep
    rw [a.u, a.w.scalar] at hr
    exact ⟨l, t, he, hs, fun r hr => (untouched_keepN he points_keep.1 points_keep.2 r hr).trans (h.k.gpr r (List.mem_cons_of_mem _ hr)), h.k.mem.trans hm, hx, hz, hr⟩

/-- One instruction that leaks no address. -/
theorem execBlock_one {i : Instr} {s s' : State} (h : runBlock isa [i] s = some s') (ha : isa.addrs i s = []) :
    execBlock isa [i] s = some (s', []) := by
  rw [runBlock_cons] at h
  have ha' : VG.AArch64.addrs i s = [] := ha
  cases hx : VG.AArch64.exec i s with
  | none => rw [hx, runStep] at h; cases h
  | some y =>
    rw [hx, runStep_some, runBlock_nil, Option.some.injEq] at h
    subst h
    simp only [execBlock, hx, ha']; rfl

/-- Code as a function that keeps its link in `v`, which neither it nor what it calls writes. -/
theorem D_callVec {σ : Type} {name : String} {v : VReg} {c : Prog isa} {I F : σ → State → Prop}
    (hk : (instrs c).all (fun i => !vclobbers i v) = true) (h : D c I F)
    (hI : ∀ x s, I x s → I x (s.callEntry.setV v (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))))
    (hF : ∀ x t w, F x t → F x (t.write .x .x30 w)) :
    D (.call name (.seq (.block [.vop (.dup .d2 v .x30)]) (.seq c (.block [.umov .x .x30 v 0])))) I F := by
  have dup (s : State) : Exec isa (.block [.vop (.dup .d2 v .x30)]) s [] (s.setV v (ofVDwords (s.gpr .x30) (s.gpr .x30))) :=
    Exec.block_iff.mpr (execBlock_one (CallLink.run_dup s v .x30) rfl)
  have umov (s : State) : Exec isa (.block [.umov .x .x30 v 0]) s [] (s.write .x .x30 ((s.v v).extractLsb' 0 64)) :=
    Exec.block_iff.mpr (execBlock_one (CallLink.run_umov s .x30 v) rfl)
  have kv {s t s'} (e : Exec isa c s t s') : s'.v v = s.v v := Exec.vec (fun i hi => by simpa using List.all_eq_true.mp hk i hi) e
  refine ⟨fun x s hi => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂ => ?_⟩
  · obtain ⟨t, u, e, f⟩ := h.ok x _ (hI x s hi)
    have h30 : (u.write .x .x30 ((u.v v).extractLsb' 0 64)).gpr .x30 = s.callEntry.gpr .x30 := by
      rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, kv e, RegUpd.v_setV_self, CallLink.ofVDwords_low]
    have ret : isa.ret s.callEntry (u.write .x .x30 ((u.v v).extractLsb' 0 64)) = some (u.write .x .x30 ((u.v v).extractLsb' 0 64)) := by
      simp only [isa, VG.AArch64.ret, h30, ↓reduceIte]
    exact ⟨_, _, Exec.call (call_callEntry s) (Exec.seq (dup _) (Exec.seq e (umov _))) ret, hF x u _ f⟩
  · cases e₁ with
    | call c₁ b₁ _ =>
      cases e₂ with
      | call c₂ b₂ _ =>
        rw [call_callEntry, Option.some.injEq] at c₁ c₂
        subst c₁ c₂
        cases b₁ with
        | seq a₁ b₁ =>
          cases b₁ with
          | seq m₁ z₁ =>
            cases b₂ with
            | seq a₂ b₂ =>
              cases b₂ with
              | seq m₂ z₂ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp a₁).symm.trans (Exec.block_iff.mp (dup _))))
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp a₂).symm.trans (Exec.block_iff.mp (dup _))))
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp z₁).symm.trans (Exec.block_iff.mp (umov _))))
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp z₂).symm.trans (Exec.block_iff.mp (umov _))))
                obtain ⟨⟨x, hx⟩, y, hy⟩ := hp
                obtain ⟨ht, -⟩ := h.ct _ _ _ _ _ _ ⟨⟨x, hI x _ hx⟩, y, hI y _ hy⟩ m₁ m₂
                exact ⟨by rw [ht], trivial⟩

theorem points_v21 : (instrs Impl.Ecdsa.Verify.AArch64.P521Joint.points).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem slowF_D (hc : CfgOk p521) (H : Crv C) (p : In) (hP : onCurve C p.P = true) (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) :
    D slow (fun x t => At p x t) (Fi p) := by
  refine D_callVec points_v21 (slow_D hc H p hP hu hv) (fun x s h => h.then ?_) fun x t w f => ?_
  · exact ⟨fun r hr => by
      simp only [State.setV, State.callEntry]
      have : r ≠ .x30 ∧ r ≠ .x16 ∧ r ≠ .x17 := by revert r; decide
      simp only [this, ite_false], rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
  · exact ⟨⟨f.scr.x0, f.scr.wr, f.scr.nowrap, f.scr.enc⟩, fun r hr => by
      simp only [State.write, show r ≠ .x30 by revert r; decide, ite_false]; exact f.un r hr, f.mem, f.x, f.z, f.rep⟩

theorem zero_mul' {C : Curve} (x : Fe C) : 0 * x = 0 := by grind

theorem toM_z {C : Curve} (H : Crv C) {v n : Nat} (h : v < C.p) (hn : n = 9) : v = 0 ↔ toM C.p (2 ^ (64 * n)) v = 0 := by
  subst hn
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0]; exact zero_mul' _
  · have e := wv_toM H v
    rw [h0, zero_mul'] at e
    exact (Nat.mod_eq_of_lt h).symm.trans (congrArg Fin.val e)

theorem tmz (H : Crv C) {t : State} {base : Addr} {i : Nat} (h : sv p521 base t i < C.p) : sv p521 base t i = 0 ↔ tmv C p521.n base t (p521.sl i) = 0 := toM_z H h rfl

theorem ac_rep {C : Curve} {a : VG.Proof.Fe58.AArch64.Joint.Ac C} {A : Point C} (h : AcPt a A) (hz : (xyz a).2.2 * (xyz a).2.2 * (xyz a).2.2 ≠ 0) :
    Rep C ((xyz a).1 * (xyz a).2.2) (xyz a).2.1 ((xyz a).2.2 * (xyz a).2.2 * (xyz a).2.2) A := by
  match a, h with
  | none, _ => exact absurd (by show (0 : Fe C) * 0 * 0 = 0; grind) hz
  | some (X, Y, Z), h =>
    have hZ : Z ≠ 0 := fun h => hz (by show Z * Z * Z = 0; rw [h]; grind)
    exact (h.resolve_left hZ).rep_of_ne hZ

theorem tablePrep_v25 : (instrs (Code.seq (table p521) prep)).all (fun i => !vclobbers i .v25) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem tablePrep_D (hc : CfgOk p521) (H : Crv C) (p : In) (hP : onCurve C p.P = true) :
    D tablePrep (fun x s => St p x ∧ Kp p.base x s) fun x t => (At p x t ∧ Hf p t) ∧ Dg p t := by
  refine D_callVec tablePrep_v25 ((table_D hc H p hP).seq (prep_D hc p)) (fun x s ⟨h, k⟩ => ⟨h, k.trans ?_⟩) fun x t w ⟨⟨a, f⟩, d⟩ => ?_
  · exact ⟨fun r hr => by
      simp only [State.setV, State.callEntry]
      have : r ≠ .x30 ∧ r ≠ .x16 ∧ r ≠ .x17 := by revert r; decide
      simp only [this, ite_false], rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
  · refine ⟨⟨a.then ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩, f.of fun _ _ => rfl⟩, d.g, d.q⟩
    simp only [State.write, show r ≠ .x30 by revert r; decide, ite_false]

theorem points_D (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa} (hD : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk C b dbl) (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa} (hA : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk C b madd) (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) (p : In) (hP : onCurve C p.P = true) (hP0 : p.P ≠ .infinity) (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) :
    D (points dbl madd) (fun x s => s = x ∧ St p x) (Fi p) := by
  let a := xyz (aK (G C) p.P p.u p.v 0)
  refine ((tablePrep_D hc H p hP).mono (fun x s ⟨e, h⟩ => ⟨h, e ▸ Kp.refl _ _⟩) fun _ _ h => h).seq ((near_D hc H hT hD hdc hA hac p).seq ((sum_D hc H p).seq (D.ite (b := decide (a.2.2 * a.2.2 * a.2.2 = 0)) (fun x t h => ?_) ?_)))
  · refine (VG.Proof.Fe58.AArch64.Joint.eval_nz .x2 t).trans ?_
    rw [h.2]
    have e := (tmz H h.1.2.zl).trans (by rw [h.1.2.z])
    rw [mask]
    by_cases hz : sv p521 p.base t RZ = 0
    · rw [ite_eq_left hz, decide_eq_true (e.mp hz)]; rfl
    · rw [ite_eq_right hz, decide_eq_false fun h => hz (e.mpr h)]; rfl
  · by_cases hz : a.2.2 * a.2.2 * a.2.2 = 0
    · rw [decide_eq_true hz]
      exact (slowF_D hc H p hP hu hv).mono (fun x t h => h.1.1) fun _ _ h => h
    · rw [decide_eq_false hz]
      refine D.nil fun x t ⟨⟨k, q⟩, _⟩ => ?_
      have w := k.now hc
      refine ⟨w.w.scr, fun r hr => k.k.gpr r (List.mem_cons_of_mem _ hr), k.k.mem.mono fun _ h => List.mem_append_left _ h, q.xl, q.zl, ?_⟩
      rw [q.x, q.y, q.z]
      have j := VG.Proof.Fe58.AArch64.Joint.aK_pt H hc.onG hP (by intro h; cases h) hP0 hu hv 522 (Nat.le_refl _)
      rw [jointPoint_zero _ _ _ _ 9] at j
      exact ac_rep j hz

/-! ## The verification -/

/-- What the sum starts from, after the verifier's first part. -/
def inOf (τ base : Addr) (P : Point C) (s : State) : In :=
  ⟨base, τ, s.sp, P, tmv C p521.n base s (p521.sl PX), tmv C p521.n base s (p521.sl PY), sv p521 base s U, sv p521 base s V⟩

theorem sum_ok (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa} (hD : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk C b dbl) (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa} (hA : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk C b madd) (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) {s₀ s : State} {base : Addr} {g : Reg → BitVec 64} (hm : Mid p521 s₀ base g s)
    (ht : TblPreW gwords s₀ (s₀.syms "VG_P521_GTAB") base) {P : Point C} (hP : onCurve C P = true)
    (hr : Rep C (tmv C p521.n base s (p521.sl PX)) (tmv C p521.n base s (p521.sl PY)) (tmv C p521.n base s (p521.sl ONEP)) P) :
    St (inOf (s₀.syms "VG_P521_GTAB") base P s) s ∧ D (points dbl madd) (fun x t => t = x ∧ St (inOf (s₀.syms "VG_P521_GTAB") base P s) x) (Fi (inOf (s₀.syms "VG_P521_GTAB") base P s)) ∧ WP isa (points dbl madd) s (Fi (inOf (s₀.syms "VG_P521_GTAB") base P s) s) := by
  have h0 : P ≠ .infinity := by
    intro e
    have z := hr.z_eq_zero_iff.mpr e
    rw [onep_tmv hc hm.fixed] at z
    exact H.law.one_ne_zero z
  obtain ⟨t, o⟩ := tbl_of ht hm.rd hm.unch
  have g1 := FixedGenerator.of_table hc H.law hT t o (by rw [hm.syms])
  have w : St (inOf (s₀.syms "VG_P521_GTAB") base P s) s := ⟨⟨hm.scr, ⟨g, hm.fixed⟩, hm.px_lt, hm.py_lt, hr, rfl⟩, rfl, rfl, rfl, g1, t, o, rfl⟩
  have ul : sv p521 base s U < 2 ^ 521 := Nat.lt_trans hm.u_lt Joint.n_lt
  have vl : sv p521 base s V < 2 ^ 521 := Nat.lt_trans hm.v_lt Joint.n_lt
  have d := points_D hc H hT hD hdc hA hac (inOf (s₀.syms "VG_P521_GTAB") base P s) hP h0 ul vl
  exact ⟨w, d, d.ok s s ⟨rfl, w⟩⟩

theorem sumW_apart : ∀ i ∈ [RM', K], ∀ w ∈ sumW, p521.sl i + 72 ≤ w.1 ∨ w.1 + w.2 ≤ p521.sl i := by decide +kernel
theorem sumW_flag : ∀ w ∈ sumW, p521.sl FLAG + 8 ≤ w.1 ∨ w.1 + w.2 ≤ p521.sl FLAG := by decide +kernel
theorem sumW_fixed : FixedOk p521 sumW := by unfold FixedOk; decide +kernel
theorem sumW_le : ∀ w ∈ [(0, size)] ++ sumW, w.1 + w.2 ≤ size := by decide +kernel

/-- The sum keeps what the final check reads. -/
theorem final_of (hc : CfgOk p521) {s₀ s t : State} {base : Addr} {g : Reg → BitVec 64} {p : In} (h : Mid p521 s₀ base g s) (hp : p.base = base) (f : Fi p s t) (hr : t.rd = s.rd) (hw : t.wr = s.wr) :
    FinalState p521 s₀ base g t := by
  subst hp
  have same {i : Nat} (hi : i ∈ [RM', K]) : sv p521 p.base t i = sv p521 p.base s i := f.mem.wordsVal (sumW_apart i hi) (by revert i; decide)
  refine ⟨f.scr, hw.trans h.wr, hr.trans h.rd, h.fixed.unch hc.n10 h.scr.nowrap sumW_fixed f.mem, (f.mem.word sumW_flag (by decide)).trans h.flag, ?_, ?_, f.z, unch_whole (h.unch.trans f.mem) sumW_le,
    (same (by simp)).trans h.k, f.x⟩
  · rw [same (by simp)]; exact h.rm_lt
  · rw [same (by simp)]; exact h.rm

/-- A function whose link is in `v27`, which its body does not write, does what its body does from its entry, but
for `x30`, which it restores. -/
theorem link27_wp {n : String} {body : Prog isa} (hv : (instrs body).all (fun i => !vclobbers i .v27) = true)
    {s : State} {Q : State → Prop}
    (h : WP isa body (s.callEntry.setV .v27 (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))) fun v =>
      Q (v.write .x .x30 ((v.v .v27).extractLsb' 0 64))) :
    WP isa (.call n (.seq (.block [.vop (.dup .d2 .v27 .x30)]) (.seq body (.block [.umov .x .x30 .v27 0])))) s Q := by
  obtain ⟨t, v, e, hQ⟩ := h
  have dup : Exec isa (.block [.vop (.dup .d2 .v27 .x30)]) s.callEntry []
      (s.callEntry.setV .v27 (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))) :=
    Exec.block_iff.mpr (execBlock_one (CallLink.run_dup s.callEntry .v27 .x30) rfl)
  have umov : Exec isa (.block [.umov .x .x30 .v27 0]) v [] (v.write .x .x30 ((v.v .v27).extractLsb' 0 64)) :=
    Exec.block_iff.mpr (execBlock_one (CallLink.run_umov v .x30 .v27) rfl)
  have kv : v.v .v27 = (s.callEntry.setV .v27 (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))).v .v27 :=
    Exec.vec (fun i hi => by simpa using List.all_eq_true.mp hv i hi) e
  have h30 : (v.write .x .x30 ((v.v .v27).extractLsb' 0 64)).gpr .x30 = s.callEntry.gpr .x30 := by
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, kv, RegUpd.v_setV_self, CallLink.ofVDwords_low]
  have ret : isa.ret s.callEntry (v.write .x .x30 ((v.v .v27).extractLsb' 0 64)) =
      some (v.write .x .x30 ((v.v .v27).extractLsb' 0 64)) := by
    simp only [isa, VG.AArch64.ret, h30, ↓reduceIte]
  exact ⟨_, _, Exec.call (call_callEntry s) (Exec.seq dup (Exec.seq e umov)) ret, hQ⟩

/-! ## The scalars, which both variants call -/

theorem front_v27 : (instrs frontBody).all (fun i => !vclobbers i .v27) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

/-- `frontBody` as the function `front`: from the key's check, what `mid_ok` gives. -/
theorem front_wp (hc : CfgOk p521) {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}
    (hF : Front p521 s₀ base g s) : WP isa front s fun t => Mid p521 s₀ base g t := by
  have hFu : Front p521 s₀ base g (s.callEntry.setV .v27 (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))) :=
    { hF with scr := ⟨hF.scr.x0, hF.scr.wr, hF.scr.nowrap, hF.scr.enc⟩ }
  exact link27_wp front_v27 (WP.mono (mid_ok hc hFu (rest := .block []) fun _ hM => WP.block_nil hM)
    fun _ hM => { hM with scr := ⟨hM.scr.x0, hM.scr.wr, hM.scr.nowrap, hM.scr.enc⟩ })

theorem frontPrefix_ok (hc : CfgOk p521) {s₀ : State} (hp : VPreT p521 "VG_P521_GTAB" gwords s₀) :
    WP isa Joint.frontPrefix s₀ fun t => ∃ g, Mid p521 s₀ (s₀.gpr .x3) g t :=
  front_ok hc hp.front fun g _ _ hF => WP.mono (front_wp hc hF) fun _ h => ⟨g, h⟩

/-! ## The final arithmetic, which both variants call -/

theorem back_v27 : (instrs backBody).all (fun i => !vclobbers i .v27) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem tail_ok (hc : CfgOk p521) (hC : Law C) {s₀ : State} {base : Addr} {g : Reg → BitVec 64}
    {s : State} (hP : FinalState p521 s₀ base g s) :
    WP isa tail s fun s' =>
      (∀ r ∈ VG.Impl.Ecdsa.AArch64.Cfg.saved.map Prod.fst, s'.gpr r = g r) ∧ ∃ xo, xo < p521.C.p ∧
        Fin.ofNat p521.C.p xo = tmv p521.C p521.n base s (p521.sl RX) * tmv p521.C p521.n base s (p521.sl RZ) ^ (p521.C.p - 2) ∧
        (s'.gpr .x0).setWidth 32 = if (KeyOk p521 s₀ ∧ (0 < sigR p521 s₀ ∧ sigR p521 s₀ < p521.C.n) ∧
          (0 < sigS p521 s₀ ∧ sigS p521 s₀ < p521.C.n)) ∧ sv p521 base s RZ ≠ 0 ∧
          Fin.ofNat p521.C.n xo = Fin.ofNat p521.C.n (sigR p521 s₀) then 1 else 0 := by
  have hs := hP.scr
  refine projectiveFinalWith_ok hc.toBaseCfgOk hC (by decide +kernel) (Nat.le_of_lt hc.p_lt_2n) hP (link27_wp back_v27 ?_)
  exact WP.mono (projectiveArithmetic_ok hc.toBaseCfgOk (s := s.callEntry.setV .v27
      (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))) ⟨hs.x0, hs.wr, hs.nowrap, hs.enc⟩
      hP.fixed.mp hP.rx_lt hP.rz_lt)
    fun _ ⟨h, U, mn, wlt, xnlt, wv, xnv⟩ => ⟨⟨h.x0, h.wr, h.nowrap, h.enc⟩, U, mn, wlt, xnlt, wv, xnv⟩

theorem verify_cut {dbl madd : Prog isa} {s s' : State} {t : List Leak} (he : Exec isa (verify dbl madd) s t s') :
    ∃ a b tp tq tt, Exec isa Joint.frontPrefix s tp a ∧ Exec isa (points dbl madd) a tq b ∧
      Exec isa (tail) b tt s' ∧ t = tp ++ tq ++ tt :=
  front_cut (c := p521) (front := front) (tail := tail) he


theorem verify_ok (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa} (hD : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk C b dbl) (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa} (hA : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk C b madd) (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) {s : State} (hp : VPreT p521 "VG_P521_GTAB" gwords s) :
    WP isa (verify dbl madd) s fun t => (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p521 s t :=
  verify_of_front hc H.law front (points dbl madd) tail (verify dbl madd) rfl (fun hF => front_wp hc hF)
    (fun hP => tail_ok hc H.law hP) (fun {_} {base} {_} {_} hm ht {P} hP hr => by
    obtain ⟨l, t, he, f⟩ := (sum_ok hc H hT hD hdc hA hac hm ht hP hr).2.2
    exact ⟨l, t, he, final_of hc hm rfl f (Exec.rdwr he).1 (Exec.rdwr he).2.1, f.rep⟩) hp

/-- Where the sum starts in two runs. -/
theorem points_relCT (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa} (hD : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk C b dbl) (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa} (hA : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk C b madd) (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) {s₀ t₀ : State} (hs : VPreT p521 "VG_P521_GTAB" gwords s₀) (ht : VPreT p521 "VG_P521_GTAB" gwords t₀) :
    RelCT isa (JointBoundaryT p521 "VG_P521_GTAB" s₀ t₀) (points dbl madd) (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  intro s t ts tt s' t' ⟨pub, ⟨gs, ms⟩, ⟨gt, mt⟩, sp⟩ es et
  have hb : s₀.gpr .x3 = t₀.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have tT : TblPreW gwords t₀ (t₀.syms "VG_P521_GTAB") (s₀.gpr .x3) := by rw [hb]; exact ht.tbl
  have peer := mid_peer_public pub ms mt
  let P := peerPt p521 (s₀.mem (s₀.gpr .x0) = 4) (keyX p521 s₀) (keyY p521 s₀)
  have hP : onCurve C P = true := peerPt_onCurve hc _ _ _
  have rt : Rep C (tmv C p521.n (s₀.gpr .x3) t (p521.sl PX)) (tmv C p521.n (s₀.gpr .x3) t (p521.sl PY)) (tmv C p521.n (s₀.gpr .x3) t (p521.sl ONEP)) P := by
    change Rep _ _ _ _ (peerPt p521 _ _ _)
    rw [pub.peerPoint]
    exact mt.peer_rep hc H.law
  obtain ⟨a, d, wa⟩ := sum_ok hc H hT hD hdc hA hac ms hs.tbl hP (ms.peer_rep hc H.law)
  obtain ⟨b, _, wb⟩ := sum_ok hc H hT hD hdc hA hac mt tT hP rt
  have e : inOf (t₀.syms "VG_P521_GTAB") (s₀.gpr .x3) P t = inOf (s₀.syms "VG_P521_GTAB") (s₀.gpr .x3) P s := by
    simp only [inOf, In.mk.injEq, true_and]
    exact ⟨pub.table.symm, sp.symm, peer.1.symm, peer.2.symm, (mid_publicU mt).trans (pub.u.symm.trans (mid_publicU ms).symm), (mid_publicV mt).trans (pub.v.symm.trans (mid_publicV ms).symm)⟩
  rw [e] at b wb
  have q := d.ct _ _ _ _ _ _ ⟨⟨s, rfl, a⟩, t, rfl, b⟩ es et
  obtain ⟨_, _, xs, fs⟩ := wa
  obtain ⟨_, _, xt, ft⟩ := wb
  obtain ⟨_, rfl⟩ := Exec.det es xs
  obtain ⟨_, rfl⟩ := Exec.det et xt
  refine ⟨q.1, (Exec.sp es).trans (sp.trans (Exec.sp et).symm), fun r hr => ?_⟩
  rw [Taint.mem_ofRegs, List.mem_singleton] at hr
  rw [hr, fs.scr.x0, ft.scr.x0]

theorem verify_ct (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa} (hD : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk C b dbl) (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa} (hA : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk C b madd) (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) :
    ConstantTime isa (VPreT p521 "VG_P521_GTAB" gwords) (JacPublicT p521 "VG_P521_GTAB") (verify dbl madd) :=
by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  obtain ⟨a₁, b₁, tp₁, tq₁, tt₁, ep₁, eq₁, et₁, h₁⟩ := verify_cut e₁
  obtain ⟨a₂, b₂, tp₂, tq₂, tt₂, ep₂, eq₂, et₂, h₂⟩ := verify_cut e₂
  have ht := Joint.frontPrefix_ct _ _ _ _ _ _ trivial trivial pub.ptrs ep₁ ep₂
  obtain ⟨_, _, wp₁, m₁⟩ := frontPrefix_ok hc pre₁
  obtain ⟨_, _, wp₂, m₂⟩ := frontPrefix_ok hc pre₂
  obtain ⟨_, rfl⟩ := Exec.det ep₁ wp₁
  obtain ⟨_, rfl⟩ := Exec.det ep₂ wp₂
  have base : s₁.gpr .x3 = s₂.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have sp : a₁.sp = a₂.sp := (Exec.rdwr ep₁).2.2.trans (pub.ptrs.1.trans (Exec.rdwr ep₂).2.2.symm)
  obtain ⟨hq, tailpub⟩ := points_relCT hc H hT hD hdc hA hac pre₁ pre₂ _ _ _ _ _ _ ⟨pub, m₁, by rw [base]; exact m₂, sp⟩ eq₁ eq₂
  rw [h₁, h₂, ht, hq, Joint.tail_ct _ _ _ _ _ _ trivial trivial tailpub et₁ et₂]

theorem around_keep : (CallsKeepN Joint.frontPrefix ∧ KeepsUntouched Joint.frontPrefix) ∧ CallsKeepN (tail) ∧ KeepsUntouched (tail) := by
  have h1 : abiK Joint.frontPrefix = true := by lit_decide
  have h2 : abiK (tail) = true := by lit_decide
  exact ⟨⟨abiK_callsKeep h1, abiK_untouched h1⟩, abiK_callsKeep h2, abiK_untouched h2⟩

/-- The registers that the verifier's first and last parts do not save. -/
theorem verify_untouched (hc : CfgOk p521) (H : Crv C) (hT : CombOkW C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa} (hD : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk C b dbl) (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa} (hA : ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk C b madd) (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) {s t : State} {l : List Leak} (hp : VPreT p521 "VG_P521_GTAB" gwords s) (he : Exec isa (verify dbl madd) s l t) :
    ∀ r ∈ untouched, t.gpr r = s.gpr r := by
  obtain ⟨a, b, _, _, _, ea, eb, et, _⟩ := verify_cut he
  obtain ⟨_, _, wa, _, m⟩ := frontPrefix_ok hc hp
  obtain ⟨_, rfl⟩ := Exec.det ea wa
  obtain ⟨_, _, wb, f⟩ := (sum_ok hc H hT hD hdc hA hac m hp.tbl (peerPt_onCurve hc _ _ _) (m.peer_rep hc H.law)).2.2
  obtain ⟨_, rfl⟩ := Exec.det eb wb
  exact fun r hr => (untouched_keepN et around_keep.2.1 around_keep.2.2 r hr).trans ((f.un r hr).trans (untouched_keepN ea around_keep.1.1 around_keep.1.2 r hr))

end VG.Proof.Ecdsa.Verify.AArch64.P521.Limbs
