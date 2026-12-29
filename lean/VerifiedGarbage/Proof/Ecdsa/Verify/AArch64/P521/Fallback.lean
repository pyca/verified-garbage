module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Joint
public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
public import VerifiedGarbage.Proof.Fe58.AArch64.P521Joint
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.JointFinish
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.DigitTiming
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Table
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JointLoad
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.DigitCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Digit
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Ecdh.AArch64.Window
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.WindowTiming
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.AddC
import VerifiedGarbage.Proof.Weierstrass.JacMul
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowQuad
public import VerifiedGarbage.Impl.Weierstrass.AArch64.P521Point
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
meta import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Joint
meta import VerifiedGarbage.Impl.Weierstrass.AArch64.Joint
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-! # P-521 verification's sum by complete additions (AArch64)

Each part is proven correct and constant time for what is public in one go (`Proof/Fe58/AArch64/Det.lean`'s `D`): both runs
hold the same numbers in the slots that the code reads. -/

@[expose] public section

/-! ## P-521's doubling in a window's loop -/

namespace VG.Proof.Weierstrass.AArch64.P521

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont
open VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Spec.Weierstrass

/-- The window's memory, as a program on its slots changes it. -/
theorem unch_of_keep {K : WinCfg} {base : Addr} {W : List Nat} {s t : State} (h : ProgKeep K.M base W s t)
    (hW : ∀ x ∈ W, x ∈ winOther K) : Unch base (loopW K) s.mem t.mem :=
  h.unch.mono fun w hw => by
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | rfl
    · exact Or.inl ⟨y, hW y hy, rfl⟩
    · exact Or.inr rfl

/-- The slots `0 … 8` that an in-place doubling of `p` writes; another is `a`'s. -/
def inσ (S : RcbSlots) (p : Pt) (i : Nat) : Nat := (rcbW S p).getD i S.a

/-- The doubling in place on the slots `0 … 8`, the coordinates `6, 7, 8`. -/
def inN : List FOp := Impl.Weierstrass.AArch64.P521.doubleOps ⟨9, 9, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩ ⟨6, 7, 8⟩

theorem inN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps inN e 6, runOps inN e 7, runOps inN e 8) = dblJF (e 6) (e 7) (e 8) := by
  simp only [inN, Impl.Weierstrass.AArch64.P521.doubleOps, Impl.Weierstrass.AArch64.P521.doubleSteps,
    List.flatMap_cons, List.flatMap_nil,
    Impl.Weierstrass.AArch64.P521.Step.ops, List.replicate, Nat.reduceSub,
    List.cons_append, List.nil_append, runOps_cons, runOps_nil, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq,
    Nat.reduceEqDiff, ite_true, ite_false]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The doubling's field operations by `linProg`, the link in lane `l` of `v`, meet the doubling's specification. -/
theorem doubleLin_spec {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {V : List Nat} (hV : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ V)
    (F : Option WinCfg.LinFns) (v : VReg) (l : Nat) (hl : l < 2)
    (hf : ∀ G, F = some G → (progs ((Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R).map (WinCfg.opLin G K.M))).allInstrs
      (fun i => !vclobbers i v) = true) :
    DblSpec K C base size (WinCfg.linProg F K.M (Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R) v l) K.R K.R V := by
  intro E s hI
  obtain ⟨-, aDR, -⟩ := hL.rcbApart_winJ
  have hn : (rcbW K.S K.R).Nodup := aDR.nodup
  have ha : K.S.a ∉ rcbW K.S K.R := aDR.apart _ (List.mem_cons_self ..)
  have hinj : ∀ op ∈ inN, ∀ y, inσ K.S K.R y = inσ K.S K.R op.out → y = op.out := fun op hop y hy =>
    getD_append_inj (W := rcbW K.S K.R) (R := []) (d := K.S.a) hn (by simp) ha
      ((by decide : ∀ op ∈ inN, op.out < 9) op hop) y (by simpa [inσ] using hy)
  have he : Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R = inN.map (FOp.rename (inσ K.S K.R)) := rfl
  have hmem : ∀ op ∈ inN, ∀ i ∈ op.out :: op.ins, i < 9 := by decide
  have hw : ∀ i, i < 9 → inσ K.S K.R i ∈ rcbW K.S K.R := fun i hi => by
    have h := getD_append_left (W := rcbW K.S K.R) (R := []) (d := K.S.a) (show i < (rcbW K.S K.R).length from hi)
    rw [List.append_nil] at h
    unfold inσ
    rw [h]
    exact List.getElem_mem _
  have hoth : ∀ x ∈ rcbW K.S K.R, x ∈ winOther K := (winJ_sl (o := K.R) (p := K.R) (q := K.R)
    (pt_other (K := K) (p := K.R) (.inl rfl)) (fun x h => List.mem_append_right _ (pt_other (K := K) (p := K.R) (.inl rfl) x h))
    (fun x h => List.mem_append_right _ (pt_other (K := K) (p := K.R) (.inl rfl) x h))).2.1
  have hops : ∀ op ∈ Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R, ∀ x ∈ op.out :: op.ins, x ∈ rcbW K.S K.R :=
    fun op hop x hx => by
      rw [he] at hop
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hop
      have hx' : x ∈ (o.out :: o.ins).map (inσ K.S K.R) := by cases o <;> exact hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
      exact hw i (hmem o ho i hi)
  refine WP.mono (linProg_ok hL.lay hA.al hp _ hf hI
    (fun op hop x hx => winOther_mem (hoth x (hops op hop x hx)))
    (fun op hop => hA.low fun x hx => List.mem_append_right _ (hoth x (hops op hop x hx)))
    (readsOk_mono (show readsOk (Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R) [K.R.x, K.R.y, K.R.z] = true by
      simp [Impl.Weierstrass.AArch64.P521.doubleOps, Impl.Weierstrass.AArch64.P521.doubleSteps,
        Impl.Weierstrass.AArch64.P521.Step.ops, readsOk, FOp.ins, FOp.out, List.replicate]) hV) hl) fun t ⟨k, I⟩ => ?_
  refine ⟨⟨fun r hr => k.gpr r fun h => hr (List.mem_append_left _ h), k.rd, k.wr, k.sp⟩,
    unch_of_keep (k.mono fun w hw' => ?_) hoth, _, I.sub fun x hx => ?_, ?_⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw'
    exact hops op hop _ (List.mem_cons_self ..)
  · rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (hV x hx)
    · exact Or.inl hx
  · rw [dblJChoiceN_run]
    have key := runOps_rename (inσ K.S K.R) inN E hinj
    rw [he]
    refine Eq.trans ?_ (inN_run fun y => E (inσ K.S K.R y))
    exact congr (congrArg Prod.mk (congrFun key 6)) (congr (congrArg Prod.mk (congrFun key 7)) (congrFun key 8))

/-- A doubling called with its link saved meets the doubling's specification. -/
theorem callDouble_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat}
    {body : Prog isa} {p o : Pt} {V : List Nat} (name : String) (hn : K.M.n = 9)
    (hb : DblSpec K C base size body p o V)
    (hv : ∀ i ∈ instrs body, vclobbers i .v31 = false) :
    DblSpec K C base size (VG.Impl.Weierstrass.AArch64.P521.callDouble name body) p o V := by
  intro E s hi
  refine PubNaf.callLink_ok (v := .v31) hn name hv (fun a ka am => ?_) fun t z k zm ⟨U, E', i, out⟩ =>
    ⟨zm ▸ U, E', i.of_mem (i.scr.of_keepRegs k (by decide)) zm, out⟩
  exact WP.mono (hb E a (hi.of_mem (hi.scr.of_keepRegs ka (by decide)) am)) fun t ⟨k, U, r⟩ => ⟨k, am ▸ U, r⟩

end VG.Proof.Weierstrass.AArch64.P521

namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Fallback

open VG VG.AArch64
open VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 hiding D
open VG.Impl.Ecdsa.Verify.AArch64
open VG.Impl.Ecdsa.Verify.AArch64.P521Joint (DG AT WS)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass.AArch64.PubNaf VG.Proof.Ecdsa.AArch64
open VG.Proof.Fe58.AArch64 (Tall Area look Ar Fr Crv)
open VG.Proof.Fe58.AArch64.Joint
open VG.Proof.Ecdh.AArch64.Area (look_keepA look_wA ar_atA fr_memA nearA_okR)
open VG.Spec.Weierstrass

abbrev K : WinCfg := P521Joint.K
abbrev C : Curve := p521.C
abbrev SZ : Nat := size p521Compact

/-- The area. -/
def aA (base : Addr) : Tall := { base := base + BitVec.ofNat 64 AT, n := 480, le := by decide, hi := by decide, wide := (by decide : 328 ≤ 480), tall := (by decide : 464 ≤ 480) }

/-! ## The layout -/

theorem slots_apart : ∀ x ∈ winSlots K, ∀ y ∈ winSlots K, x ≠ y → x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by decide +kernel

theorem win_lay : WinLay K SZ where
  lay := ⟨by decide +kernel, fun x y hx hy h => slots_apart x hx y hy h, by decide +kernel, by decide +kernel⟩
  ro := by decide +kernel
  nodup := by decide +kernel
  tbl := by decide +kernel
  n0 := by decide
  J := by decide
  bits := by decide +kernel
  bits_w := by decide +kernel

theorem win_al (hc : CfgOk p521) : WinA K where
  sl := by decide +kernel
  mod := VG.Proof.Ecdsa.AArch64.MP'_A p521
  bits4 := by decide
  call f m' h := ⟨((VG.Proof.Ecdh.AArch64.winAQ hc).call f m' h).1, by decide +kernel⟩

/-! ## The states -/

/-- What the sum multiplies, and where: all of it is public. -/
structure Pm where
  base : Addr
  τ : Addr
  S : BitVec 64
  P : Point C
  u : Nat
  v : Nat

/-- What the code writes. -/
def FW : List (Nat × Nat) := [(AT, 2520), (5784, 168)]

/-- What a slot stands for. -/
def tv (C : Curve) (n : Nat) (base : Addr) (m : Mem) (x : Nat) : Fe C := toM C.p (2 ^ (64 * n)) (wordsVal m base x n)

/-- The table of the generator's odd multiples, as words outside the working space. -/
structure TG (base T : Addr) (s : State) : Prop where
  sym : s.syms "VG_P521_GTAB" = T
  rd : ∀ i < 128, ∀ k < 18, InRegions (s.rd ++ s.wr) (gA T i k) 8
  out : ∀ i < 128, ∀ k < 18, ∀ c < 8, SZ ≤ ofs base (gA T i k + BitVec.ofNat 64 c)
  lt : ∀ i < 128, wordsVal s.mem (T + BitVec.ofNat 64 (144 * i)) 0 9 < C.p ∧ wordsVal s.mem (T + BitVec.ofNat 64 (144 * i)) 72 9 < C.p
  pt : ∀ i < 128, InvJ C (tv C 9 (T + BitVec.ofNat 64 (144 * i)) s.mem 0) (tv C 9 (T + BitVec.ofNat 64 (144 * i)) s.mem 72) 1 (mul (2 * i + 1) (G C))

/-- What it starts from. -/
structure Or (p : Pm) (o : State) : Prop where
  scr : Scr o p.base SZ
  sp : o.sp = p.S
  fx : ∃ g, Fixed p521Compact p.base g o.mem
  dg : ∀ i < 1044, o.mem (off p.base (DG + i)) = FastNaf.pbyte p.u p.v i
  te : VG.Proof.Fe58.AArch64.Te (look (aA p.base) o) 7
  tb : ∀ i < 8, VG.Proof.Fe58.AArch64.Ent p.P (look (aA p.base) o) i
  g : TG p.base p.τ o

/-- Slots and what they hold. -/
abbrev Sl := List (Nat × Fe C)

theorem tmv_tv (C : Curve) (n : Nat) (base : Addr) (s : State) (x : Nat) : tmv C n base s x = tv C n base s.mem x := rfl

def Hold (base : Addr) (W : Sl) (m : Mem) : Prop :=
  ∀ w ∈ W, w.1 ∈ winSlots K ∧ wordsVal m base w.1 K.M.n < C.p ∧ tv C K.M.n base m w.1 = w.2

theorem Hold.unch {base : Addr} {W : Sl} {m m' : Mem} (h : Hold base W m) {R : List (Nat × Nat)} (u : Unch base R m m')
    (a : ∀ x ∈ W.map Prod.fst, ∀ r ∈ R, x + 8 * K.M.n ≤ r.1 ∨ r.1 + r.2 ≤ x) : Hold base W m' := fun w hw => by
  have hs := h w hw
  have := win_lay.lay.le _ hs.1
  rw [tv, u.wordsVal (a _ (List.mem_map_of_mem hw)) (Nat.le_trans this (by decide))]
  exact hs

theorem Hold.app {base : Addr} {W V : Sl} {m : Mem} (h : Hold base W m) (k : Hold base V m) : Hold base (W ++ V) m :=
  fun w hw => (List.mem_append.mp hw).elim (h w) (k w)

theorem Hold.inv {base : Addr} {W : Sl} {s : State} (h : Hold base W s.mem) (hs : Scr s base SZ) (hM : ModOkA K.M SZ C.p s.mem base)
    {V : List Nat} (hV : ∀ x ∈ V, x ∈ W.map Prod.fst) : Inv K.M base SZ C.p (· ∈ winSlots K) V (tmv C K.M.n base s) s :=
  ⟨hs, hM, fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hV x hx); exact (h w hw).1,
    fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hV x hx); exact (h w hw).2.1, fun _ _ => rfl⟩

/-- The constants. -/
def cG (c : Cfg) : List (Nat × Fe c.C) :=
  [(c.sl AP, toM c.C.p (2 ^ (64 * c.n)) (c.mont c.C.a)), (c.sl BM, toM c.C.p (2 ^ (64 * c.n)) (c.mont c.C.b)), (c.sl ZERO, 0), (c.sl ONEP, 1)]

theorem cG_ok {c : Cfg} (hc : BaseCfgOk c) {base : Addr} {g : Reg → BitVec 64} {m : Mem} (F : Fixed c base g m) :
    ∀ w ∈ cG c, wordsVal m base w.1 c.n < c.C.p ∧ tv c.C c.n base m w.1 = w.2 := by
  have h0 : 0 < c.C.p := Nat.lt_of_lt_of_le (by decide) hc.p_ge
  have lt (x : Nat) : c.mont x < c.C.p := Nat.mod_lt _ h0
  intro w hw
  simp only [cG, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> dsimp only [tv]
  · rw [F.ap]; exact ⟨lt _, rfl⟩
  · rw [F.bm]; exact ⟨lt _, rfl⟩
  · rw [F.zero]; exact ⟨h0, toM_zero _ _⟩
  · rw [F.onep]; exact ⟨Nat.mod_lt _ h0, toM_one (unitMod_pow_two hc.p_odd _)⟩

def cW : Sl := cG p521Compact

theorem cG_keys (c : Cfg) : (cG c).map Prod.fst = [c.sl AP, c.sl BM, c.sl ZERO, c.sl ONEP] := rfl

theorem cW_keys : ∀ x ∈ cW.map Prod.fst, x ∈ winSlots K := by
  have h : cW.map Prod.fst = _ := cG_keys p521Compact
  rw [h]; decide

/-- The registers that the functions around the sum do not save are kept. -/
def Un (s t : State) : Prop := t.gpr .x26 = s.gpr .x26 ∧ t.gpr .x27 = s.gpr .x27 ∧ t.gpr .x28 = s.gpr .x28

theorem Un.trans {s t u : State} (h : Un s t) (k : Un t u) : Un s u := ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩

/-- A state of the code, from `o`. -/
structure At (p : Pm) (W : Sl) (X : (Reg → BitVec 64) → Prop) (o s : State) : Prop where
  org : Or p o
  x0 : s.gpr .x0 = p.base
  un : Un o s
  rw_ : s.rd = o.rd ∧ s.wr = o.wr ∧ s.sp = o.sp
  sy : s.syms = o.syms
  mem : Unch p.base FW o.mem s.mem
  h : Hold p.base W s.mem
  x : X s.gpr

section
variable {p : Pm} {W W' : Sl} {X X' : (Reg → BitVec 64) → Prop} {o s : State} {c : Prog isa}

theorem At.scr (h : At p W X o s) : Scr s p.base SZ := ⟨h.x0, by rw [h.rw_.2.1]; exact h.org.scr.wr, h.org.scr.nowrap, h.org.scr.enc⟩

theorem At.run (h : At p W X o s) {l : List Leak} {t : State} (he : Exec isa c s l t) (h0 : t.gpr .x0 = p.base ∧ Un s t) (hm : Unch p.base FW s.mem t.mem)
    (hW : Hold p.base W' t.mem) (hX : X' t.gpr) : At p W' X' o t := by
  have r := Exec.rdwr he
  exact ⟨h.org, h0.1, h.un.trans h0.2, ⟨r.1.trans h.rw_.1, r.2.1.trans h.rw_.2.1, r.2.2.trans h.rw_.2.2⟩, (Exec.syms he).trans h.sy,
    (h.mem.trans hm).mono fun _ hw => (List.mem_append.mp hw).elim id id, hW, hX⟩

theorem At.wp (h : At p W X o s) (k : WP isa c s fun t => (t.gpr .x0 = p.base ∧ Un s t) ∧ Unch p.base FW s.mem t.mem ∧ Hold p.base W' t.mem ∧ X' t.gpr) : WP isa c s (At p W' X' o) := by
  obtain ⟨l, t, he, h0, hm, hW, hX⟩ := k
  exact ⟨l, t, he, h.run he h0 hm hW hX⟩

theorem At.sub (h : At p W X o s) (hW : ∀ w ∈ W', w ∈ W) (hX : X s.gpr → X' s.gpr) : At p W' X' o s :=
  ⟨h.org, h.x0, h.un, h.rw_, h.sy, h.mem, fun w hw => h.h w (hW w hw), hX h.x⟩

theorem Or.fixed (h : Or p o) (u : Unch p.base FW o.mem s.mem) : ∃ g, Fixed p521Compact p.base g s.mem := by
  obtain ⟨g, F⟩ := h.fx
  exact ⟨g, F.unch (by decide) h.scr.nowrap (by unfold FixedOk; decide +kernel) u⟩

variable (hc : CfgOk p521)
include hc

theorem fixed_hold {base : Addr} {g : Reg → BitVec 64} {m : Mem} (F : Fixed p521Compact base g m) : Hold base cW m := fun w hw =>
  ⟨cW_keys _ (List.mem_map_of_mem hw), cG_ok (hc.toBaseCfgOk.withRoom (by decide)) F w hw⟩

theorem At.hold (h : At p W X o s) : Hold p.base (cW ++ W) s.mem := by
  obtain ⟨g, F⟩ := h.org.fixed h.mem
  exact (fixed_hold hc F).app h.h

theorem At.mod (h : At p W X o s) : ModOkA K.M SZ C.p s.mem p.base := by
  obtain ⟨g, F⟩ := h.org.fixed h.mem
  exact modP_of (c := p521Compact) (hc.toBaseCfgOk.withRoom (by decide)) F.mp

theorem At.inv (h : At p W X o s) {V : List Nat} (hV : ∀ x ∈ V, x ∈ (cW ++ W).map Prod.fst) :
    Inv K.M p.base SZ C.p (· ∈ winSlots K) V (tmv C K.M.n p.base s) s := (h.hold hc).inv h.scr (h.mod hc) hV

theorem At.val (h : At p W X o s) {w : Nat × Fe C} (hw : w ∈ cW ++ W) : tmv C K.M.n p.base s w.1 = w.2 := (h.hold hc w hw).2.2

/-- Two such states, as `FieldPair` has them. -/
theorem At.pair {o' t : State} (h : At p W X o s) (k : At p W X' o' t) {V : List Nat} (hV : ∀ x ∈ V, x ∈ (cW ++ W).map Prod.fst) :
    FieldPair K.M p.base SZ C.p (· ∈ winSlots K) V (tmv C K.M.n p.base s) s t := by
  refine ⟨h.inv hc hV, ⟨k.scr, k.mod hc, (k.inv hc hV).sl, (k.inv hc hV).lt, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hV x hx)
    exact (k.val hc hw).trans (h.val hc hw).symm
  · exact (h.rw_.2.2.trans h.org.sp).trans (k.rw_.2.2.trans k.org.sp).symm

end

/-! ## What both runs compute -/

/-- What a piece of code computes for both runs is one value. -/
theorem det_val {α : Type} [Nonempty α] {c : Prog isa} {I : State → Prop} {A B : State → State → Prop} {f : State → α} (h : RelCT isa A c B)
    (hA : ∀ s t, I s → I t → A s t) (hB : ∀ s t, B s t → f s = f t) : ∃ a, ∀ s tr t, I s → Exec isa c s tr t → f t = a := by
  by_cases e : ∃ s tr t, I s ∧ Exec isa c s tr t
  · obtain ⟨s, tr, t, hi, x⟩ := e
    exact ⟨f t, fun s' tr' t' hi' x' => hB _ _ (h _ _ _ _ _ _ (hA _ _ hi' hi) x' x).2⟩
  · exact ⟨Classical.ofNonempty, fun s tr t hi x => absurd ⟨s, tr, t, hi, x⟩ e⟩

abbrev F3 := Fe C × Fe C × Fe C
/-- The sum's slots. -/
def rW (r : F3) : Sl := [(K.R.x, r.1), (K.R.y, r.2.1), (K.R.z, r.2.2)]
abbrev Xj (j : Nat) (g : Reg → BitVec 64) : Prop := g .x19 = BitVec.ofNat 64 j

/-- The checks of timing that need the field functions' code. -/
structure Ck : Prop where
  dbl : FieldCT P521Joint.double
  add : AddCChecks K P521Joint.lin K.D K.E K.R
  finish : FieldCT (PubNaf.finish K)

theorem loopW_in : ∀ w ∈ loopW K, ∃ r ∈ FW, r.1 ≤ w.1 ∧ w.1 + w.2 ≤ r.1 + r.2 := by decide +kernel

theorem unch_loop {base : Addr} {m m' : Mem} (h : Unch base (loopW K) m m') : Unch base FW m m' := h.cover loopW_in

/-- What `R` holds, from what the arithmetic says. -/
theorem hold_R {base : Addr} {s : State} {V : List Nat} {E : Nat → Fe C} (h : Inv K.M base SZ C.p (· ∈ winSlots K) V E s) (hV : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ V) :
    Hold base (rW (E K.R.x, E K.R.y, E K.R.z)) s.mem := by
  have k {x : Nat} (hx : x ∈ [K.R.x, K.R.y, K.R.z]) : x ∈ winSlots K ∧ wordsVal s.mem base x K.M.n < C.p ∧ tv C K.M.n base s.mem x = E x :=
    ⟨h.sl _ (hV x hx), h.lt _ (hV x hx), h.val _ (hV x hx)⟩
  intro w hw
  simp only [rW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact k (by simp)
  · exact k (by simp)
  · exact k (by simp)

section
variable (hc : CfgOk p521) (ck : Ck) {p : Pm}
include hc

theorem hp : UnitMod C.p (2 ^ (64 * K.M.n)) := unitMod_pow_two hc.p_odd _

theorem dbl_spec (base : Addr) : DblSpec K C base SZ P521Joint.double K.R K.R (dblVR K) := by
  unfold P521Joint.double P521Joint.doubleBody
  refine P521.callDouble_ok _ rfl (P521.doubleLin_spec win_lay (win_al hc) (hp hc) (fun x hx => ?_) (some P521Joint.lin) .v28 0 (by decide) (fun G h => by
    obtain rfl := Option.some.inj h; decide +kernel)) ?_
  · exact List.mem_append_left [K.S.a, K.S.b3, K.zero] hx
  · have h : P521Joint.doubleBody.allInstrs (fun i => !vclobbers i .v31) = true := by decide +kernel
    rw [Code.allInstrs_eq] at h
    exact fun i hi => by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h i hi

omit hc in
theorem dblVR_keys (r : F3) : ∀ x ∈ dblVR K, x ∈ (cW ++ rW r).map Prod.fst := by
  have h : (cW ++ rW r).map Prod.fst = [p521.sl AP, p521.sl BM, p521.sl ZERO, p521.sl ONEP, K.R.x, K.R.y, K.R.z] := by
    rw [List.map_append, show cW.map Prod.fst = _ from cG_keys p521Compact]; rfl
  rw [h]; decide

include ck in
theorem dbl_D (r : F3) (j : Nat) : D P521Joint.double (At p (rW r) (Xj j)) (At p (rW (dblJF r.1 r.2.1 r.2.2)) (Xj j)) := by
  refine fcD (a := p.base) (S := p.S) ck.dbl (fun o s h => ⟨h.rw_.2.2.trans h.org.sp, h.x0⟩) fun o s h => h.wp ?_
  refine WP.mono (dbl_spec hc p.base _ s (h.inv hc (dblVR_keys r))) fun t ⟨k, u, E', i, v⟩ => ⟨⟨i.scr.x0, ⟨k.gpr _ (by decide), k.gpr _ (by decide), k.gpr _ (by decide)⟩⟩, unch_loop u, ?_, (k.gpr _ (by decide)).trans h.x⟩
  have hr := hold_R i fun x hx => List.mem_append_left _ hx
  rw [v.trans (dblJChoiceN_run (K.M.n == 4) _)] at hr
  have a : tmv C K.M.n p.base s K.R.x = r.1 := h.val hc (w := (K.R.x, r.1)) (List.mem_append_right _ (by simp [rW]))
  have b : tmv C K.M.n p.base s K.R.y = r.2.1 := h.val hc (w := (K.R.y, r.2.1)) (List.mem_append_right _ (by simp [rW]))
  have c : tmv C K.M.n p.base s K.R.z = r.2.2 := h.val hc (w := (K.R.z, r.2.2)) (List.mem_append_right _ (by simp [rW]))
  rw [← a, ← b, ← c]
  exact hr

/-- An addition's input: `d`, and the affine `e`. -/
def aW (d : F3) (e : Fe C × Fe C) : Sl :=
  [(K.D.x, d.1), (K.D.y, d.2.1), (K.D.z, d.2.2), (K.E.x, e.1), (K.E.y, e.2), (K.E.z, 1), (K.R.y, 1), (K.R.z, 1)]

/-- What it reads. -/
def aV : List Nat := winRo K ++ [K.D.x, K.D.y, K.D.z, K.E.x, K.E.y, K.E.z, K.R.y, K.R.z]

omit hc in
theorem aV_keys (d : F3) (e : Fe C × Fe C) : ∀ x ∈ aV, x ∈ (cW ++ aW d e).map Prod.fst := by
  have h : (cW ++ aW d e).map Prod.fst = [p521.sl AP, p521.sl BM, p521.sl ZERO, p521.sl ONEP, K.D.x, K.D.y, K.D.z, K.E.x, K.E.y, K.E.z, K.R.y, K.R.z] := by
    rw [List.map_append, show cW.map Prod.fst = _ from cG_keys p521Compact]; rfl
  rw [h]; decide

omit hc in
theorem rcbR_aV : ∀ x ∈ rcbR K.S K.D K.E, x ∈ aV := by decide
omit hc in
theorem dblV_aV : ∀ x ∈ dblVR K, x ∈ [K.R.x, K.R.y, K.R.z] ++ aV := by decide

omit hc in
theorem const_apart : ∀ x ∈ [K.S.a, K.S.b3, K.zero], ∀ r ∈ loopW K, x + 8 * K.M.n ≤ r.1 ∨ r.1 + r.2 ≤ x := by decide +kernel

/-- What the sum's triple is told from. -/
abbrev f3 (base : Addr) (t : State) : F3 := (tmv C K.M.n base t K.R.x, tmv C K.M.n base t K.R.y, tmv C K.M.n base t K.R.z)

omit hc in
theorem f3_eq {a b c a' b' c' : Fe C} (h : a = a') (k : b = b') (l : c = c') : (a, b, c) = (a', b', c') := by rw [h, k, l]

omit hc in
theorem dblVR_R (i : Nat) {x : Nat} (h : (dblVR K)[i]? = some x) : x ∈ dblVR K := List.mem_of_getElem? h

variable (hC : Law C) (hM3 : AM3 C) (h1 : K.one < C.p)
include ck h1

theorem add_ct (base : Addr) (E : Nat → Fe C) (h2 : E K.R.y = E K.E.z * E K.E.z) (h3 : E K.R.z = E K.E.z * (E K.E.z * E K.E.z)) :
    RelCT isa (fun s t => FieldPair K.M base SZ C.p (· ∈ winSlots K) aV E (savedDigitLink s .v22).callEntry (savedDigitLink t .v22).callEntry)
      P521Joint.add fun s t => f3 base s = f3 base t := by
  obtain ⟨-, a2, -, -, -, -, -, -⟩ := rcbApart_naf win_lay
  have sl := winJ_sl (o := K.R) (p := K.D) (q := K.E) (R_other K)
    (fun x hx => List.mem_append_right _ (D_other K x hx)) (fun x hx => List.mem_append_right _ (E_other K x hx))
  refine (callDigits_relCT _ .v22 (addCB_relCT win_lay.lay (win_al hc).al (hp hc) a2 sl.1 ((win_al hc).low sl.2.2) rcbR_aV (by decide) (by decide) h2 h3 h1 ck.add
    (L := dblVR K) dblV_aV fun E => ?_)).mono (fun _ _ h => h) ?_
  · intro s t ts tt s' t' h es et
    have e := ck.dbl _ _ _ _ _ _ trivial trivial h.public es et
    obtain ⟨_, _, x, k, u, E₁, i, v⟩ := dbl_spec hc base E s h.left
    obtain ⟨_, _, y, k', u', E₂, i', v'⟩ := dbl_spec hc base E t h.right
    obtain ⟨-, rfl⟩ := Exec.det es x
    obtain ⟨-, rfl⟩ := Exec.det et y
    have w := v.trans v'.symm
    simp only [Prod.mk.injEq] at w
    refine ⟨e, fun x => tmv C K.M.n base s' x, ⟨i.scr, i.mod, fun x hx => i.sl x (List.mem_append_right _ hx), fun x hx => i.lt x (List.mem_append_right _ hx), fun _ _ => rfl⟩,
      ⟨i'.scr, i'.mod, fun x hx => i.sl x (List.mem_append_right _ hx), fun x hx => i'.lt x (List.mem_append_right _ hx), fun x hx => ?_⟩, k.sp.trans (h.sp.trans k'.sp.symm)⟩
    rcases List.mem_append.mp (show x ∈ [K.R.x, K.R.y, K.R.z] ++ [K.S.a, K.S.b3, K.zero] from hx) with hr | hr
    · have a := i.val x (List.mem_append_left _ hr)
      have b := i'.val x (List.mem_append_left _ hr)
      refine b.trans (Eq.trans ?_ a.symm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact w.1.symm
      · exact w.2.1.symm
      · exact w.2.2.symm
    · have a := h.left.val x hx
      have b := h.right.val x hx
      have ap := const_apart x hr
      have le := win_lay.lay.le _ (i.sl x (List.mem_append_right _ hx))
      rw [tmv, u.wordsVal ap (Nat.le_trans le (by decide)), u'.wordsVal ap (Nat.le_trans le (by decide))]
      exact b.trans a.symm
  · rintro _ _ ⟨a, b, ⟨E', h⟩, rfl, rfl⟩
    have q (x : Nat) (hx : x ∈ dblVR K) : tmv C K.M.n base a x = tmv C K.M.n base b x := (h.left.val x hx).trans (h.right.val x hx).symm
    exact f3_eq (q _ (dblVR_R 0 rfl)) (q _ (dblVR_R 1 rfl)) (q _ (dblVR_R 2 rfl))

include hC hM3 in
theorem add_spec (base : Addr) : AddSpec K C base SZ P521Joint.add :=
  (addC_spec win_lay (win_al hc) (hp hc) hC hM3 h1 (dbl_spec hc base) ck.add.lin).call _ rfl (by
    intro i hi
    have h : (PubNaf.addC K P521Joint.lin P521Joint.double K.D K.E K.R).allInstrs (fun i => !vclobbers i .v22) = true := by decide +kernel
    rw [Code.allInstrs_eq] at h
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h i hi)

omit ck h1 in
theorem At.ones {X : (Reg → BitVec 64) → Prop} {o s : State} {d : F3} {e : Fe C × Fe C} (h : At p (aW d e) X o s) :
    (tmv C K.M.n p.base s K.D.x = d.1 ∧ tmv C K.M.n p.base s K.D.y = d.2.1 ∧ tmv C K.M.n p.base s K.D.z = d.2.2) ∧
    (tmv C K.M.n p.base s K.E.x = e.1 ∧ tmv C K.M.n p.base s K.E.y = e.2 ∧ tmv C K.M.n p.base s K.E.z = 1) ∧
    tmv C K.M.n p.base s K.R.y = 1 ∧ tmv C K.M.n p.base s K.R.z = 1 := by
  have h0 := h.val hc (w := (K.D.x, d.1)) (List.mem_append_right cW (List.mem_of_getElem? (i := 0) rfl))
  have h1 := h.val hc (w := (K.D.y, d.2.1)) (List.mem_append_right cW (List.mem_of_getElem? (i := 1) rfl))
  have h2 := h.val hc (w := (K.D.z, d.2.2)) (List.mem_append_right cW (List.mem_of_getElem? (i := 2) rfl))
  have h3 := h.val hc (w := (K.E.x, e.1)) (List.mem_append_right cW (List.mem_of_getElem? (i := 3) rfl))
  have h4 := h.val hc (w := (K.E.y, e.2)) (List.mem_append_right cW (List.mem_of_getElem? (i := 4) rfl))
  have h5 := h.val hc (w := (K.E.z, 1)) (List.mem_append_right cW (List.mem_of_getElem? (i := 5) rfl))
  have h6 := h.val hc (w := (K.R.y, 1)) (List.mem_append_right cW (List.mem_of_getElem? (i := 6) rfl))
  have h7 := h.val hc (w := (K.R.z, 1)) (List.mem_append_right cW (List.mem_of_getElem? (i := 7) rfl))
  exact ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7⟩

/-- States where an addition starts. -/
def AIn (p : Pm) (d : F3) (e : Fe C × Fe C) (s : State) : Prop := ∃ X o, At p (aW d e) X o s

/-- What related states of two runs are, there. -/
def APr (base : Addr) (s t : State) : Prop := ∃ E : Nat → Fe C, (E K.R.y = E K.E.z * E K.E.z ∧ E K.R.z = E K.E.z * (E K.E.z * E K.E.z)) ∧
  FieldPair K.M base SZ C.p (· ∈ winSlots K) aV E (savedDigitLink s .v22).callEntry (savedDigitLink t .v22).callEntry

omit ck h1 in
theorem AIn.pr {d : F3} {e : Fe C × Fe C} {s t : State} (h : AIn p d e s) (k : AIn p d e t) : APr p.base s t := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  obtain ⟨-, ⟨-, -, z⟩, y1, z1⟩ := h.ones hc
  refine ⟨_, ⟨?_, ?_⟩, (h.pair hc k (aV_keys d e)).digitSaved .v22⟩
  · rw [y1, z]; exact (Lean.Grind.Semiring.mul_one 1).symm
  · rw [z1, z]; rw [Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_one]

theorem add_rel (base : Addr) : RelCT isa (APr base) P521Joint.add fun s t => f3 base s = f3 base t :=
  RelCT.exists_ fun E _ _ _ _ _ _ ⟨⟨h2, h3⟩, h⟩ x y => add_ct hc ck h1 base E h2 h3 _ _ _ _ _ _ h x y

/-- The triple that an addition of `d` and `e` gives. -/
noncomputable def addR (p : Pm) (d : F3) (e : Fe C × Fe C) : F3 :=
  Classical.epsilon fun r => ∀ s tr t, AIn p d e s → Exec isa P521Joint.add s tr t → f3 p.base t = r

theorem addR_eq {d : F3} {e : Fe C × Fe C} {s t : State} {tr : List Leak} (h : AIn p d e s) (x : Exec isa P521Joint.add s tr t) : f3 p.base t = addR p d e :=
  Classical.epsilon_spec (det_val (I := AIn p d e) (f := f3 p.base) (add_rel hc ck h1 p.base) (fun _ _ h k => h.pr hc k) fun _ _ h => h) s tr t h x

include hC hM3 in
theorem add_D {d : F3} {f : Fe C × Fe C} {A B : Point C} (hA : onCurve C A = true) (hB : onCurve C B = true) (iA : InvJ C d.1 d.2.1 d.2.2 A) (iB : InvJ C f.1 f.2 1 B) (j : Nat) :
    D P521Joint.add (At p (aW d f) (Xj j)) fun o t => At p (rW (addR p d f)) (Xj j) o t ∧ InvJ C (addR p d f).1 (addR p d f).2.1 (addR p d f).2.2 (add A B) := by
  refine relD (add_rel hc ck h1 p.base) (fun _ _ _ _ h k => AIn.pr hc ⟨_, _, h⟩ ⟨_, _, k⟩) fun o s h => ?_
  obtain ⟨⟨dx, dy, dz⟩, ⟨ex, ey, ez⟩, y1, z1⟩ := h.ones hc
  obtain ⟨l, t, x, k, u, E', i, v⟩ := add_spec hc ck hC hM3 h1 p.base aV _ s A B (h.inv hc (aV_keys d f)) (fun _ h => h)
    (by rw [y1, ez]; exact (Lean.Grind.Semiring.mul_one 1).symm) (by rw [z1, ez, Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_one]) hA hB
    (by rw [dx, dy, dz]; exact iA) (by rw [ex, ey, ez]; exact iB)
  have q := addR_eq hc ck h1 ⟨_, _, h⟩ x
  have r := hold_R i fun x hx => List.mem_append_left [K.S.a, K.S.b3, K.zero] hx
  have e : (E' K.R.x, E' K.R.y, E' K.R.z) = addR p d f := by
    rw [← q]
    exact f3_eq (i.val _ (dblVR_R 0 rfl)).symm (i.val _ (dblVR_R 1 rfl)).symm (i.val _ (dblVR_R 2 rfl)).symm
  rw [e] at r
  refine ⟨l, t, x, h.run x ⟨i.scr.x0, ⟨k.gpr _ (by decide), k.gpr _ (by decide), k.gpr _ (by decide)⟩⟩ (unch_loop u) r ((k.gpr _ (by decide)).trans h.x), ?_⟩
  rw [← e]; exact v

end

/-! ## Table entries -/

/-- Memory of an area that keeps some words, less closely than what `Unch` says of its bytes. -/
theorem unch_words {base : Addr} {o n : Nat} {W : List (Nat × Nat)} {m m' : Mem} (ho : o + 8 * n < 2 ^ 64) (h : Unch base [(o, 8 * n)] m m')
    (k : ∀ i < n, word m' base (o + 8 * i) = word m base (o + 8 * i) ∨ ∃ w ∈ W, w.1 ≤ o + 8 * i ∧ o + 8 * i + 8 ≤ w.1 + w.2) : Unch base W m m' := by
  intro x hx
  by_cases hi : ofs base x < o ∨ o + 8 * n ≤ ofs base x
  · exact h x fun w hw => by rw [List.mem_singleton.mp hw]; exact hi
  have hr : (ofs base x - o) % 8 < 8 := Nat.mod_lt _ (by decide)
  rcases k ((ofs base x - o) / 8) (by omega) with e | ⟨w, hw, h1, h2⟩
  · have e' := congrArg (fun v : BitVec 64 => v.extractLsb' (8 * ((ofs base x - o) % 8)) 8) e
    have rb (m : Mem) (a : Addr) : (m.readW a 64).extractLsb' (8 * ((ofs base x - o) % 8)) 8 = m (a + BitVec.ofNat 64 ((ofs base x - o) % 8)) := by
      show ((m.read a 8).setWidth 64).extractLsb' _ 8 = _
      rw [BitVec.setWidth_eq, Mem.extractLsb'_read _ _ hr]
    have ha : off base (o + 8 * ((ofs base x - o) / 8)) + BitVec.ofNat 64 ((ofs base x - o) % 8) = x := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show o + 8 * ((ofs base x - o) / 8) + (ofs base x - o) % 8 = ofs base x by omega, ofs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      grind
    simp only [word, rb, ha] at e'
    exact e'
  · exact absurd (hx w hw) (by omega)

/-- The entry's number and `T1` at it. -/
abbrev preQ : List Instr := [.lsr .x .x3 .x2 6] ++ P521Joint.index 63 ++ [.movz .x .x16 144 0, .mul .x .x17 .x2 .x16, .add .x .x17 .x17 .x0, .addImm .x .x17 .x17 2520]

open VG.Proof.Fe58.AArch64 (M T Kp Kv Sm Two Te Ent nW tR frmR slW ev) in
theorem preQ_ok {b : Tall} {m : M} (h0 : m.g .x0 = b.base) {y i : Nat} (hy : y < 16 ∨ 112 ≤ y ∧ y < 128) (ho : y % 2 = 1) (hi : (if y < 64 then y else 128 - y) / 2 = i) (hi' : i < 8)
    (h : m.g .x2 = BitVec.ofNat 64 y) :
    T b (.block preQ) m fun m' => m'.g .x17 = b.base + BitVec.ofNat 64 (8 * (9 * (35 + 2 * i))) ∧ Kp [.x2, .x3, .x4, .x16, .x17] nW m m' := by
  have e := (mag_bv y (by omega) (by omega) ho).1
  rw [hi, ← h] at e
  have hT : ∀ i < 8, ∀ b : BitVec 64, BitVec.ofNat 64 i * 144#64 + b + 2520#64 = b + BitVec.ofNat 64 (8 * (9 * (35 + 2 * i))) := by
    intro i hi b
    have : ∀ i < 8, BitVec.ofNat 64 (8 * (9 * (35 + 2 * i))) = BitVec.ofNat 64 i * 144#64 + 2520#64 := by decide
    rw [this i hi]; grind
  refine T.run rfl ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  · rw [← hT i hi' b.base, ← e, ← h0]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

open VG.Proof.Fe58.AArch64 in
theorem entT_ok (H : Crv C) {b : Tall} {P : Point C} {m : M} (h0 : m.g .x0 = b.base) {y i : Nat} (hy : y < 16 ∨ 112 ≤ y ∧ y < 128) (ho : y % 2 = 1) (hi : (if y < 64 then y else 128 - y) / 2 = i) (hi' : i < 8)
    (h : m.g .x2 = BitVec.ofNat 64 y) (te : Te m 7) (en : Ent P m i) :
    T b (.block (preQ ++ (Impl.Fe58.AArch64.ofT 0 16 ++ (Impl.Fe58.AArch64.ofT 1 17 ++ (Impl.Fe58.AArch64.words 16 18 ++ Impl.Fe58.AArch64.words 17 20))))) m fun m' =>
      ((Two C m' 18 (xyOf (mul (2 * i + 1) P)).1 ∧ Two C m' 20 (xyOf (mul (2 * i + 1) P)).2) ∧ ∀ j, ¬ (144 ≤ j ∧ j < 198) → m'.w j = m.w j) ∧ m'.ln 1 = m.ln 1 ∧
        Kv tR [] (fun j => 144 ≤ j ∧ j < 198) m m' := by
  refine T.app (T.mono (preQ_ok h0 hy ho hi hi' h) fun m1 ⟨t1, k1⟩ => ?_)
  have g1 := (k1.g .x0 (by decide)).trans h0
  have ht := b.tall
  refine T.app (T.mono (ldT_ok (n := 16) (c := 0) g1 t1 (by decide) (by omega)) fun m2 ⟨s2, k2⟩ => ?_)
  have g2 := (k2.g .x0 (by decide)).trans g1
  refine T.app (T.mono (ldT_ok (n := 17) (c := 1) g2 ((k2.g _ (by decide)).trans t1) (by decide) (by omega)) fun m3 ⟨s3, k3⟩ => ?_)
  have g3 := (k3.g .x0 (by decide)).trans g2
  refine T.app (T.mono (words_ok (n := 16) (o := 18) g3 (by decide) (by decide)) fun m4 ⟨w4, k4⟩ => ?_)
  have g4 := (k4.g .x0 (by decide)).trans g3
  refine T.mono (words_ok (n := 17) (o := 20) g4 (by decide) (by decide)) fun m5 ⟨w5, k5⟩ => ?_
  have a16 : Sm m3 16 m (35 + 2 * i) := (k3.sm fun i h => by simp only [VG.Proof.Fe58.AArch64.slW]; omega).trans (s2.trans (k1.sm fun _ _ => id))
  have a17 : Sm m4 17 m (36 + 2 * i) := (k4.sm fun i h => by omega).trans (by
    have e : 35 + 2 * i + 1 = 36 + 2 * i := by omega
    rw [e] at s3
    exact s3.trans ((k2.sm fun k h => by simp only [VG.Proof.Fe58.AArch64.slW]; omega).trans (k1.sm fun _ _ => id)))
  have x := words_ev H (a16.lt (te _ (by omega) (by omega))) w4
  have z := words_ev H (a17.lt (te _ (by omega) (by omega))) w5
  obtain ⟨ex, ey⟩ := xy_of H en
  rw [a16.ev, ex] at x
  rw [a17.ev, ey] at z
  have k : Kp tR (fun j => 144 ≤ j ∧ j < 198) m m5 := by
    refine (((((k1.mono (rs' := tR) (by decide) fun _ h => absurd h id).trans k2 (by decide) fun i h => ?_).trans k3 (by decide) fun i h => ?_).trans k4 (by decide) fun i h => ?_).trans k5 (by decide) fun i h => ?_)
    all_goals first | (simp only [VG.Proof.Fe58.AArch64.slW] at h; omega) | omega
  exact ⟨⟨⟨x.sm (k5.sm fun i h => by omega) (k5.sm fun i h => by omega), z⟩, k.w⟩, by rw [M.ln, k.v]; rfl, k.kv _⟩

/-- An affine entry in `E`. -/
def eW (e : Fe C × Fe C) : Sl := [(K.E.x, e.1), (K.E.y, e.2)]

theorem loadQ_eq : P521Joint.loadQ = .seq (Impl.Fe58.AArch64.Area.near
    (.block (preQ ++ (Impl.Fe58.AArch64.ofT 0 16 ++ (Impl.Fe58.AArch64.ofT 1 17 ++ (Impl.Fe58.AArch64.words 16 18 ++ Impl.Fe58.AArch64.words 17 20))))) WS AT)
    (.block (Impl.Mont.AArch64.P521.add (p521Compact.sl 35) (Impl.Fe58.AArch64.Area.at_ 18 AT) (Impl.Fe58.AArch64.Area.at_ (18 + 1) AT) ++
      Impl.Mont.AArch64.P521.add (p521Compact.sl 36) (Impl.Fe58.AArch64.Area.at_ 20 AT) (Impl.Fe58.AArch64.Area.at_ (20 + 1) AT))) := by
  unfold P521Joint.loadQ
  simp only [preQ, List.append_assoc]
  rfl

theorem tv_keep {C : Curve} {n x : Nat} {base : Addr} {m m' : Mem} (e : wordsVal m' base x n = wordsVal m base x n) : tv C n base m' x = tv C n base m x := by rw [tv, tv, e]

theorem tv_move {C : Curve} {n x x' : Nat} {base base' : Addr} {m m' : Mem} (e : wordsVal m' base' x' n = wordsVal m base x n) : tv C n base' m' x' = tv C n base m x := by rw [tv, tv, e]

theorem prime_p : Impl.Mont.AArch64.P521.prime = p521Compact.C.p := by decide +kernel

/-- What `loadQ` writes. -/
abbrev lqW : List (Nat × Nat) := [(3264, 432), (5784, 168), (p521.sl 35, 72), (p521.sl 36, 72)]

theorem hold_E {base : Addr} {s : State} {e : Fe C × Fe C} (hx : wordsVal s.mem base K.E.x K.M.n < C.p ∧ tv C K.M.n base s.mem K.E.x = e.1)
    (hy : wordsVal s.mem base K.E.y K.M.n < C.p ∧ tv C K.M.n base s.mem K.E.y = e.2) : Hold base (eW e) s.mem := by
  intro w hw
  simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨show K.E.x ∈ winSlots K by decide, hx⟩
  · exact ⟨show K.E.y ∈ winSlots K by decide, hy⟩

theorem rW_keys (r : F3) : (rW r).map Prod.fst = [K.R.x, K.R.y, K.R.z] := rfl

theorem loadQ_ok (H : Crv C) {p : Pm} {r : F3} {X : (Reg → BitVec 64) → Prop} {o s : State} (h : At p (rW r) X o s) {y i : Nat} (hy : y < 16 ∨ 112 ≤ y ∧ y < 128) (ho : y % 2 = 1)
    (hi : (if y < 64 then y else 128 - y) / 2 = i) (hi' : i < 8) (h2 : s.gpr .x2 = BitVec.ofNat 64 y) :
    WP isa P521Joint.loadQ s fun t => (t.gpr .x0 = p.base ∧ Un s t) ∧ Unch p.base FW s.mem t.mem ∧ Hold p.base (rW r ++ eW (xyOf (mul (2 * i + 1) p.P))) t.mem := by
  have hs := h.scr
  have hA : (aA p.base).base = p.base + BitVec.ofNat 64 AT := rfl
  have keep (j : Nat) (h1 : 315 ≤ j) (h2 : j < 459) : (look (aA p.base) s).w j = (look (aA p.base) o).w j :=
    look_keepA hA h.mem (by show j < 480; omega) (by
      intro w hw
      simp only [FW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (simp only [AT]; omega)) (by decide)
  have sm (n : Nat) (h1 : 35 ≤ n) (h2 : n < 51) : VG.Proof.Fe58.AArch64.Sm (look (aA p.base) s) n (look (aA p.base) o) n := fun i hi => keep _ (by omega) (by omega)
  have te : VG.Proof.Fe58.AArch64.Te (look (aA p.base) s) 7 := fun n h1 h2 => (sm n h1 (by omega)).lt (h.org.te n h1 h2)
  have en : VG.Proof.Fe58.AArch64.Ent p.P (look (aA p.base) s) i := by
    have := h.org.tb i hi'
    rw [VG.Proof.Fe58.AArch64.Ent] at this ⊢
    rw [(sm (35 + 2 * i) (by omega) (by omega)).ev, (sm (36 + 2 * i) (by omega) (by omega)).ev]
    exact this
  rw [loadQ_eq]
  have sm' {m : VG.Proof.Fe58.AArch64.M} (e : ∀ i < WS, m.w i = (look (aA p.base) s).w i) (n : Nat) (h2 : n < 51) : VG.Proof.Fe58.AArch64.Sm m n (look (aA p.base) s) n :=
    fun i hi => e _ (by show _ < 459; omega)
  refine WP.seq (WP.mono (nearA_okR (V := []) (Q := fun m' => (VG.Proof.Fe58.AArch64.Two C m' 18 (xyOf (mul (2 * i + 1) p.P)).1 ∧ VG.Proof.Fe58.AArch64.Two C m' 20 (xyOf (mul (2 * i + 1) p.P)).2) ∧
      ∀ j, j < WS → ¬ (144 ≤ j ∧ j < 198) → m'.w j = (look (aA p.base) s).w j) (m := look (aA p.base) s) (aA p.base) WS (show 459 + 1 < 480 by decide) (o := AT) (by decide) (W := fun j => 144 ≤ j ∧ j < 198) (fun j hj => .inl (by show j < 459; omega))
    ((congrArg (· + BitVec.ofNat 64 AT) hs.x0).trans hA.symm) (fun m h0 hw _ hg => VG.Proof.Fe58.AArch64.T.mono (entT_ok H h0 hy ho hi hi' ((hg _ (by decide)).trans h2) (fun n h1 h2 => (sm' hw n (by omega)).lt (te n h1 h2)) (by
      rw [VG.Proof.Fe58.AArch64.Ent] at en ⊢
      rw [(sm' hw (35 + 2 * i) (by omega)).ev, (sm' hw (36 + 2 * i) (by omega)).ev]
      exact en)) fun m' ⟨⟨q, k⟩, l⟩ => ⟨⟨q, fun j hj hb => (k j hb).trans (hw j hj)⟩, l⟩) s (ar_atA hA hs) rfl) fun a ⟨⟨⟨m, ⟨⟨tx, ty⟩, km⟩, wm⟩, ga, _⟩, fa⟩ => ?_)
  have wa (j : Nat) (hj : j < WS) (hb : ¬ (144 ≤ j ∧ j < 198)) : (look (aA p.base) a).w j = (look (aA p.base) s).w j := (wm j hj).trans (km j hj hb)
  have ua : Unch p.base [(3264, 432), (5784, 168)] s.mem a.mem := by
    refine unch_words (o := AT) (n := 480) (by decide) (fr_memA (by decide) hA fa) fun j hj => ?_
    by_cases c1 : 144 ≤ j ∧ j < 198
    · exact .inr ⟨(3264, 432), by simp, by show 3264 ≤ 2112 + 8 * j; omega, by show 2112 + 8 * j + 8 ≤ 3264 + 432; omega⟩
    by_cases c2 : j < 459
    · exact .inl ((look_wA _ _ hA (by exact hj)).symm.trans ((wa j c2 c1).trans (look_wA _ _ hA (by exact hj))))
    · exact .inr ⟨(5784, 168), by simp, by show 5784 ≤ 2112 + 8 * j; omega, by show 2112 + 8 * j + 8 ≤ 5784 + 168; omega⟩
  have sa : Scr a p.base SZ := ⟨(ga .x0 (by decide)).trans hs.x0, by rw [fa.wr]; exact hs.wr, hs.nowrap, hs.enc⟩
  have wsm {m' : VG.Proof.Fe58.AArch64.M} (n : Nat) (h2 : n < 51) (e : ∀ i < WS, m'.w i = m.w i) : VG.Proof.Fe58.AArch64.Sm m' n m n := fun i hi => e _ (by show _ < 459; omega)
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Ecdh.AArch64.P521.Window.two_okL (W := [(p521Compact.sl 35, 72)]) (c := p521Compact) rfl H prime_p sa hA (by decide) (show 2112 + 8 * 480 ≤ size p521Compact by decide) (n := 18) (i := 35) (show 9 * 18 + 18 ≤ 480 by decide) (by decide)
    (tx.sm (wsm 18 (by decide) wm) (wsm 19 (by decide) wm)) (List.mem_singleton_self _)) fun b ⟨⟨lx, vx⟩, kb, ub⟩ => ?_
  have sb : Scr b p.base SZ := ⟨(kb.gpr .x0 (by decide)).trans sa.x0, by rw [kb.wr]; exact sa.wr, hs.nowrap, hs.enc⟩
  have wb (n : Nat) (h1 : n = 20 ∨ n = 21) : VG.Proof.Fe58.AArch64.Sm (look (aA p.base) b) n m n := fun i hi =>
    (look_keepA hA ub (by show _ < 480; omega) (by
      intro w hw
      rw [List.mem_singleton.mp (show w ∈ [(2584, 72)] from hw)]; simp only [AT]; omega) (by decide)).trans (wm _ (by show _ < 459; omega))
  refine WP.mono (VG.Proof.Ecdh.AArch64.P521.Window.two_okL (W := [(p521Compact.sl 36, 72)]) (c := p521Compact) rfl H prime_p sb hA (by decide) (show 2112 + 8 * 480 ≤ size p521Compact by decide) (n := 20) (i := 36) (show 9 * 20 + 18 ≤ 480 by decide) (by decide)
    (ty.sm (wb 20 (.inl rfl)) (wb 21 (.inr rfl))) (List.mem_singleton_self _)) fun t ⟨⟨ly, vy⟩, kt, ut⟩ => ?_
  have u : Unch p.base lqW s.mem t.mem := ((ua.trans ub).trans ut).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left [(p521.sl 35, 72), (p521.sl 36, 72)] hw
      · rw [List.mem_singleton.mp (show w ∈ [(2584, 72)] from hw)]; exact List.mem_of_getElem? (i := 2) rfl
    · rw [List.mem_singleton.mp (show w ∈ [(2656, 72)] from hw)]; exact List.mem_of_getElem? (i := 3) rfl
  have ex : wordsVal t.mem p.base (p521Compact.sl 35) p521Compact.n = wordsVal b.mem p.base (p521Compact.sl 35) p521Compact.n := ut.wordsVal (by decide) (by decide)
  have ly' : wordsVal t.mem p.base K.E.y K.M.n < C.p := ly
  have vy' : tv C K.M.n p.base t.mem K.E.y = (xyOf (mul (2 * i + 1) p.P)).2 := (tmv_tv p521Compact.C p521Compact.n p.base t (p521Compact.sl 36)).symm.trans vy
  have vx' : tv C K.M.n p.base b.mem K.E.x = (xyOf (mul (2 * i + 1) p.P)).1 := (tmv_tv p521Compact.C p521Compact.n p.base b (p521Compact.sl 35)).symm.trans vx
  have ks {r : Reg} (h : r ∈ [Reg.x26, .x27, .x28]) : t.gpr r = s.gpr r := ((kt.gpr r (by revert r; decide)).trans (kb.gpr r (by revert r; decide))).trans (ga r (by revert r; decide))
  refine ⟨⟨(kt.gpr .x0 (by decide)).trans sb.x0, ks (by simp), ks (by simp), ks (by simp)⟩, u.cover (by decide), (h.h.unch u (by rw [rW_keys]; decide)).app (hold_E (e := xyOf (mul (2 * i + 1) p.P)) ⟨?_, ?_⟩ ⟨ly', vy'⟩)⟩
  · exact lt_of_eq_of_lt ex lx
  · exact (tv_keep ex).trans vx'


open VG.Proof.Ed25519.AArch64 (Keeps read_x)

private theorem syms_write (s : State) (sz : Size) (r : Reg) (x : BitVec sz.bits) : (s.write sz r x).syms = s.syms := rfl

/-- A byte of the digits' word. -/
theorem word_ok {base : Addr} {s : State} {j c : Nat} {z : Byte} (hs : Scr s base SZ) (h19 : s.gpr .x19 = BitVec.ofNat 64 j) (hj : j < 522) (hc : c < 2)
    (hm : s.mem (off base (DG + (2 * j + c))) = z) : WP isa (.block (P521Joint.word c)) s fun t => t.gpr .x2 = BitVec.ofNat 64 z.toNat ∧ Keeps [.x2, .x16] s t := by
  have hr : InRegions (s.rd ++ s.wr) (off base (DG + (2 * j + c))) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, hs.contains (by show 1000 + (2 * j + c) + 1 ≤ 5952; omega) (by decide)⟩
  have he : base + BitVec.ofNat 64 j + BitVec.ofNat 64 j + BitVec.ofNat 64 (DG + c) = off base (DG + (2 * j + c)) := by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (base + BitVec.ofNat 64 ·) (by omega)
  have hb : DG + c < 4096 := by show 1000 + c < 4096; omega
  apply WP.of_runBlock
  simp only [P521Joint.word, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, State.load, addr, RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.mem_write, BitVec.setWidth_eq,
    hs.x0, h19, Size.bits, Nat.mod_one, hb, and_self, he, hr, ite_true, ite_false, reduceCtorEq, read1_zext, hm, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  · exact (BitVec.ofNat_toNat ..).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [RegUpd.gpr_write, hq.1, hq.2, ite_false]

theorem At.byte {p : Pm} {W : Sl} {X : (Reg → BitVec 64) → Prop} {o s : State} (h : At p W X o s) {i : Nat} (hi : i < 1044) : s.mem (off p.base (DG + i)) = FastNaf.pbyte p.u p.v i := by
  refine (h.mem.byte (fun w hw => ?_) (by show 1000 + i < _; omega)).trans (h.org.dg i hi)
  simp only [FW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · show 1000 + i + 1 ≤ 2112 ∨ _; omega
  · show 1000 + i + 1 ≤ 5784 ∨ _; omega

/-- The address of the generator's entry. -/
abbrev preG : List Instr := [.movz .x .x3 1 0, .logic .and .x .x3 .x3 .x2, .addImm .x .x2 .x5 0] ++ P521Joint.index 127 ++
  [.movz .x .x3 144 0, .mul .x .x2 .x2 .x3, .adrSym .x16 "VG_P521_GTAB", .add .x .x16 .x16 .x2]

theorem loadG_eq : P521Joint.loadG = .block (([.addImm .x .x5 .x2 0] : List Instr) ++ (P521Joint.word 1 ++ (preG ++ Joint.loadWords K.E.x 18))) := rfl

theorem preG_ok {s : State} {T : Addr} {y z x i : Nat} {n : Bool} (hy : y < 256 ∧ y % 2 = 1) (hz : z = 2 * x + if n then 1 else 0) (hi : (if n then 256 - y else y) / 2 = i)
    (h5 : s.gpr .x5 = BitVec.ofNat 64 y) (h2 : s.gpr .x2 = BitVec.ofNat 64 z) (ht : s.syms "VG_P521_GTAB" = T) :
    WP isa (.block preG) s fun t => t.gpr .x16 = T + BitVec.ofNat 64 (144 * i) ∧ Keeps [.x2, .x3, .x4, .x16] s t := by
  have e1 := mag9_bv y hy.1 hy.2 n
  rw [← sgn1 x n, ← hz, hi, BitVec.and_comm _ 1#64] at e1
  apply WP.of_runBlock
  simp only [preG, P521Joint.index, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, syms_write, BitVec.setWidth_eq, Size.bits, h5, h2, ht,
    show 0 < 4096 by decide, show 16 * 0 < 64 by decide, show 1 < 64 by decide, ite_true, ite_false, reduceCtorEq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  · show T + ((((BitVec.ofNat 64 y + 0#64) >>> 1 ^^^ 0#64 - (1#64 &&& BitVec.ofNat 64 z)) &&& 127#64) * 144#64) = _
    rw [BitVec.add_zero, e1, Nat.mul_comm 144 i]
    exact congrArg (T + ·) (BitVec.ofNat_mul ..).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [RegUpd.gpr_write, hq.1, hq.2, ite_false]

theorem TG.word {base T : Addr} {s t : State} (h : TG base T s) {W : List (Nat × Nat)} (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ SZ) {i k : Nat} (hi : i < 128) (hk : k < 18) :
    word t.mem (T + BitVec.ofNat 64 (144 * i)) (8 * k) = word s.mem (T + BitVec.ofNat 64 (144 * i)) (8 * k) :=
  Mem.readW_congr fun b hb => u _ fun w hw => .inr (Nat.le_trans (hW w hw) (h.out i hi k hk b hb))

theorem TG.unch {base T : Addr} {s t : State} (h : TG base T s) {W : List (Nat × Nat)} (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ SZ) (hr : t.rd = s.rd ∧ t.wr = s.wr) (hy : t.syms = s.syms) : TG base T t := by
  have v0 (i : Nat) (hi : i < 128) : wordsVal t.mem (T + BitVec.ofNat 64 (144 * i)) 0 9 = wordsVal s.mem (T + BitVec.ofNat 64 (144 * i)) 0 9 :=
    wordsVal_of_words₂ _ _ _ fun k hk => by simpa only [Nat.zero_add] using h.word u hW hi (k := k) (by omega)
  have v1 (i : Nat) (hi : i < 128) : wordsVal t.mem (T + BitVec.ofNat 64 (144 * i)) 72 9 = wordsVal s.mem (T + BitVec.ofNat 64 (144 * i)) 72 9 :=
    wordsVal_of_words₂ _ _ _ fun k hk => by simpa only [Nat.mul_add] using h.word u hW hi (k := 9 + k) (by omega)
  refine ⟨hy ▸ h.sym, fun i hi k hk => by rw [hr.1, hr.2]; exact h.rd i hi k hk, h.out, fun i hi => ?_, fun i hi => ?_⟩
  · rw [v0 i hi, v1 i hi]; exact h.lt i hi
  · rw [tv_keep (v0 i hi), tv_keep (v1 i hi)]; exact h.pt i hi

theorem loadG_ok (H : Crv C) {p : Pm} {r : F3} {X : (Reg → BitVec 64) → Prop} {o s : State} (h : At p (rW r) X o s) {j : Nat}
    (hm : FastNaf.magnitude 9 p.u j ≠ 0) (h5 : s.gpr .x5 = BitVec.ofNat 64 (FastNaf.byte 9 p.u j).toNat) (h2 : s.gpr .x2 = BitVec.ofNat 64 (FastNaf.pbyte p.u p.v (2 * j + 1)).toNat) :
    WP isa (.block (preG ++ Joint.loadWords K.E.x 18)) s fun t => (t.gpr .x0 = p.base ∧ Un s t) ∧ Unch p.base FW s.mem t.mem ∧ Hold p.base (rW r ++ eW (xyOf (mul (FastNaf.magnitude 9 p.u j) (G C)))) t.mem := by
  obtain ⟨i, hy, hi, hi', em⟩ := dig_y9 hm
  have hs := h.scr
  have g := h.org.g.unch h.mem (by decide) ⟨h.rw_.1, h.rw_.2.1⟩ h.sy
  rw [WP.block_append_iff]
  refine WP.mono_syms (preG_ok (T := p.τ) hy (FastNaf.pbyte_hi p.u p.v j) hi h5 h2 g.sym) fun c ⟨c16, kc⟩ _ => ?_
  have sc := hs.of_keeps kc (by decide)
  have mc : c.mem = s.mem := kc.mem
  refine WP.mono (jointLoadWords_ok (n := 18) (dst := K.E.x) sc c16 (by decide) (by decide) (by decide) (fun k hk => by rw [kc.rd, kc.wr]; exact g.rd i hi' k hk) (fun k hk => g.out i hi' k hk) 18 (Nat.le_refl _)) fun t ⟨wt, kt, ot⟩ => ?_
  have u : Unch p.base [(K.E.x, 144)] s.mem t.mem := by rw [← mc]; exact ot.unch
  have v0 : wordsVal t.mem p.base K.E.x 9 = wordsVal s.mem (p.τ + BitVec.ofNat 64 (144 * i)) 0 9 :=
    wordsVal_of_words₂ _ _ _ fun k hk => by rw [← mc]; simpa only [Nat.zero_add] using wt k (by omega)
  have v1 : wordsVal t.mem p.base K.E.y 9 = wordsVal s.mem (p.τ + BitVec.ofNat 64 (144 * i)) 72 9 :=
    wordsVal_of_words₂ _ _ _ fun k hk => by
      rw [← mc, show K.E.y = K.E.x + 72 from rfl]
      simpa only [Nat.mul_add, Nat.add_assoc] using wt (9 + k) (by omega)
  obtain ⟨ex, ey⟩ := xy_of H (g.pt i hi')
  rw [em]
  have hx : wordsVal t.mem p.base K.E.x 9 < C.p ∧ tv C 9 p.base t.mem K.E.x = _ := ⟨lt_of_eq_of_lt v0 (g.lt i hi').1, (tv_move v0).trans ex⟩
  have hy : wordsVal t.mem p.base K.E.y 9 < C.p ∧ tv C 9 p.base t.mem K.E.y = _ := ⟨lt_of_eq_of_lt v1 (g.lt i hi').2, (tv_move v1).trans ey⟩
  have ks {r : Reg} (h : r ∈ [Reg.x26, .x27, .x28]) : t.gpr r = s.gpr r := (kt.gpr r (by revert r; decide)).trans (kc.gpr r (by revert r; decide))
  exact ⟨⟨(kt.gpr _ (by decide)).trans sc.x0, ks (by simp), ks (by simp), ks (by simp)⟩, u.cover (by decide), (h.h.unch u (by rw [rW_keys]; decide)).app (hold_E hx hy)⟩

/-! ## An addition's input -/

section
variable (hc : CfgOk p521) {p : Pm} {W W' : Sl} {o s : State} {j d : Nat}

theorem run_neg {C : Curve} {E : Nat → Fe C} {o a b : Nat} {x : Fe C} (h : E a = 0) (k : E b = x) : (FOp.sub o a b).run E o = -x := by
  rw [show (FOp.sub o a b).run E o = E a - E b from Fun.update_self .., h, k]; grind

/-- An operation that writes one slot. -/
theorem At.op' {X : (Reg → BitVec 64) → Prop} (h : At p W X o s) (hd : d ∈ winOther K) {V : List Nat} {E : Nat → Fe C} {t : State} {x : Fe C} (k : OpKeep K.M p.base d s t)
    (i : Inv K.M p.base SZ C.p (· ∈ winSlots K) (d :: V) E t) (hv : E d = x) (hW : ∀ w ∈ W', w = (d, x) ∨ w ∈ W ∧ w.1 ≠ d) :
    (t.gpr .x0 = p.base ∧ Un s t) ∧ Unch p.base FW s.mem t.mem ∧ Hold p.base W' t.mem := by
  refine ⟨⟨i.scr.x0, ⟨k.gpr _ (by decide), k.gpr _ (by decide), k.gpr _ (by decide)⟩⟩, unch_loop (P521.unch_of_keep (progKeep_of_op k (List.mem_singleton_self d)) fun x hx => by rw [List.mem_singleton.mp hx]; exact hd), fun w hw => ?_⟩
  rcases hW w hw with rfl | ⟨hw, ne⟩
  · exact ⟨i.sl _ (List.mem_cons_self ..), i.lt _ (List.mem_cons_self ..), (i.val _ (List.mem_cons_self ..)).trans hv⟩
  · have hs := h.h w hw
    have ap := slots_apart _ hs.1 d (i.sl _ (List.mem_cons_self ..)) ne
    have at_ : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x := by decide +kernel
    have u : Unch p.base [(d, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem t.mem := fun x hx => k.mem x (hx _ (List.mem_cons_self ..)) (hx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    have e := u.wordsVal (d := w.1) (k := K.M.n) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ap
      · exact at_ _ hs.1) (Nat.le_trans (win_lay.lay.le _ hs.1) (by decide))
    rw [tv, e]
    exact hs

theorem At.op (h : At p W (Xj j) o s) (hd : d ∈ winOther K) {V : List Nat} {E : Nat → Fe C} {t : State} {x : Fe C} (k : OpKeep K.M p.base d s t)
    (i : Inv K.M p.base SZ C.p (· ∈ winSlots K) (d :: V) E t) (hv : E d = x) (hW : ∀ w ∈ W', w = (d, x) ∨ w ∈ W ∧ w.1 ≠ d) :
    (t.gpr .x0 = p.base ∧ Un s t) ∧ Unch p.base FW s.mem t.mem ∧ Hold p.base W' t.mem ∧ Xj j t.gpr := by
  obtain ⟨a, b, c⟩ := h.op' hd k i hv hW
  exact ⟨a, b, c, (k.gpr _ (by decide)).trans h.x⟩

include hc

/-- A slot becomes another's copy. -/
theorem At.copy (h : At p W (Xj j) o s) (hd : d ∈ winOther K) {w : Nat × Fe C} (hw : w ∈ cW ++ W) (hW : ∀ x ∈ W', x = (d, w.2) ∨ x ∈ W ∧ x.1 ≠ d) :
    WP isa (.block (copy 9 d w.1)) s (At p W' (Xj j) o) :=
  h.wp (WP.mono (copyField_ok win_lay.lay (win_al hc).al (h.inv hc (V := [w.1]) fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_map_of_mem hw) (winOther_mem hd) (List.mem_singleton_self _))
    fun t ⟨k, i⟩ => h.op hd k i ((Fun.update_self ..).trans (h.val hc hw)) hW)

/-- `E.y`'s negation. -/
theorem At.neg {r : F3} {e : Fe C × Fe C} (h : At p (rW r ++ eW e) (Xj j) o s) :
    WP isa (.block (VG.Impl.Mont.AArch64.sub K.M K.E.y K.zero K.E.y)) s (At p (rW r ++ eW (e.1, -e.2)) (Xj j) o) := by
  have m0 : ((K.zero, 0) : Nat × Fe C) ∈ cW ++ (rW r ++ eW e) := List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl)
  have m1 : ((K.E.y, e.2) : Nat × Fe C) ∈ cW ++ (rW r ++ eW e) := List.mem_append_right _ (List.mem_of_getElem? (i := 4) rfl)
  have hd : K.E.y ∈ winOther K := by decide
  have i := h.inv hc (V := [K.zero, K.E.y]) fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_map_of_mem m0
    · exact List.mem_map_of_mem m1
  refine h.wp (WP.mono (subRaw_ok win_lay.lay (win_al hc).al i (fun x hx => ?_) fun x hx => hx) fun t ⟨k, i⟩ => h.op hd k i (x := -e.2) ?_ fun w hw => ?_)
  · simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact winOther_mem hd
    · show K.zero ∈ winSlots K; decide
    · exact winOther_mem hd
  · have e0 := h.val hc m0
    have e1 := h.val hc m1
    dsimp only at e0 e1
    generalize tmv C K.M.n p.base s = E at e0 e1 ⊢
    exact run_neg e0 e1
  · simp only [rW, eW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨List.mem_of_getElem? (i := 0) rfl, show K.R.x ≠ K.E.y by decide⟩
    · exact .inr ⟨List.mem_of_getElem? (i := 1) rfl, show K.R.y ≠ K.E.y by decide⟩
    · exact .inr ⟨List.mem_of_getElem? (i := 2) rfl, show K.R.z ≠ K.E.y by decide⟩
    · exact .inr ⟨List.mem_of_getElem? (i := 3) rfl, show K.E.x ≠ K.E.y by decide⟩
    · exact .inl rfl

/-- The copies before an addition. -/
theorem setup_ok {r : F3} {e : Fe C × Fe C} (h : At p (rW r ++ eW e) (Xj j) o s) :
    WP isa (.block (copy 9 K.E.z (p521.sl ONEP) ++ copyPt 9 K.D K.R ++ copy 9 K.R.y (p521.sl ONEP) ++ copy 9 K.R.z (p521.sl ONEP))) s (At p (aW r e) (Xj j) o) := by
  have m1 (W : Sl) : ((p521.sl ONEP, 1) : Nat × Fe C) ∈ cW ++ W := List.mem_append_left _ (List.mem_of_getElem? (i := 3) rfl)
  have cs {d : Nat} {x : Fe C} {W : Sl} (h : ∀ w ∈ W, w.1 ≠ d) : ∀ w ∈ (d, x) :: W, w = (d, x) ∨ w ∈ W ∧ w.1 ≠ d := fun w hw => (List.mem_cons.mp hw).imp id fun hw => ⟨hw, h w hw⟩
  have ks {d : Nat} {W : Sl} (h : d ∉ W.map Prod.fst) : ∀ w ∈ W, w.1 ≠ d := fun w hw e => h (e ▸ List.mem_map_of_mem hw)
  simp only [copyPt, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (h.copy hc (d := K.E.z) (by decide) (m1 _) (cs (ks (show K.E.z ∉ [K.R.x, K.R.y, K.R.z, K.E.x, K.E.y] by decide)))) fun s1 h1 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (h1.copy hc (d := K.D.x) (w := (K.R.x, r.1)) (by decide) (List.mem_append_right cW (List.mem_of_getElem? (i := 1) rfl)) (cs (ks (show K.D.x ∉ [K.E.z, K.R.x, K.R.y, K.R.z, K.E.x, K.E.y] by decide)))) fun s2 h2 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (h2.copy hc (d := K.D.y) (w := (K.R.y, r.2.1)) (by decide) (List.mem_append_right cW (List.mem_of_getElem? (i := 3) rfl)) (cs (ks (show K.D.y ∉ [K.D.x, K.E.z, K.R.x, K.R.y, K.R.z, K.E.x, K.E.y] by decide)))) fun s3 h3 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (h3.copy hc (d := K.D.z) (w := (K.R.z, r.2.2)) (by decide) (List.mem_append_right cW (List.mem_of_getElem? (i := 5) rfl)) (cs (ks (show K.D.z ∉ [K.D.y, K.D.x, K.E.z, K.R.x, K.R.y, K.R.z, K.E.x, K.E.y] by decide)))) fun s4 h4 => ?_
  have h4 := h4.sub (W' := [(K.D.z, r.2.2), (K.D.y, r.2.1), (K.D.x, r.1), (K.E.z, 1), (K.E.x, e.1), (K.E.y, e.2)]) (X' := Xj j) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_of_getElem? (i := 0) rfl
    · exact List.mem_of_getElem? (i := 1) rfl
    · exact List.mem_of_getElem? (i := 2) rfl
    · exact List.mem_of_getElem? (i := 3) rfl
    · exact List.mem_of_getElem? (i := 7) rfl
    · exact List.mem_of_getElem? (i := 8) rfl) id
  rw [WP.block_append_iff]
  refine WP.mono (h4.copy hc (d := K.R.y) (by decide) (m1 _) (cs (ks (show K.R.y ∉ [K.D.z, K.D.y, K.D.x, K.E.z, K.E.x, K.E.y] by decide)))) fun s5 h5 => ?_
  refine WP.mono (h5.copy hc (d := K.R.z) (by decide) (m1 _) (cs (ks (show K.R.z ∉ [K.R.y, K.D.z, K.D.y, K.D.x, K.E.z, K.E.x, K.E.y] by decide)))) fun s6 h6 => ?_
  refine h6.sub (fun w hw => ?_) id
  simp only [aW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.mem_of_getElem? (i := 4) rfl
  · exact List.mem_of_getElem? (i := 3) rfl
  · exact List.mem_of_getElem? (i := 2) rfl
  · exact List.mem_of_getElem? (i := 6) rfl
  · exact List.mem_of_getElem? (i := 7) rfl
  · exact List.mem_of_getElem? (i := 5) rfl
  · exact List.mem_of_getElem? (i := 1) rfl
  · exact List.mem_of_getElem? (i := 0) rfl

end

/-! ## The digits -/

section
variable {p : Pm} {W W' : Sl} {X X' : (Reg → BitVec 64) → Prop} {o s : State} {c : Prog isa} {F : State → State → Prop} {j : Nat}

theorem D.at {rs : List Reg} (hc : CTs "VG_P521_GTAB" rs c) (g : Reg → BitVec 64) (hg : ∀ f : Reg → BitVec 64, f .x0 = p.base → X f → ∀ r ∈ rs, f r = g r)
    (h : ∀ o s, At p W X o s → WP isa c s (F o)) : D c (At p W X) F :=
  D.of (S := p.S) (τ := p.τ) hc g (fun _ _ h => ⟨h.rw_.2.2.trans h.org.sp, (congrFun h.sy _).trans h.org.g.sym, hg _ h.x0 h.x⟩) h

/-- Code that writes registers alone. -/
theorem At.regs (h : At p W X o s) {rs : List Reg} (h0 : .x0 ∉ rs) (k : WP isa c s fun t => Keeps rs s t ∧ X' t.gpr) (hu : .x26 ∉ rs ∧ .x27 ∉ rs ∧ .x28 ∉ rs := by decide) : WP isa c s (At p W X' o) :=
  h.wp (WP.mono k fun _ ⟨k, x⟩ => ⟨⟨(k.gpr _ h0).trans h.x0, k.gpr _ hu.1, k.gpr _ hu.2.1, k.gpr _ hu.2.2⟩, k.mem ▸ Unch.refl _ _ _, k.mem ▸ h.h, x⟩)

/-- What is known of the digits' registers. -/
abbrev X2 (j y : Nat) (g : Reg → BitVec 64) : Prop := Xj j g ∧ g .x2 = BitVec.ofNat 64 y
abbrev X3 (j : Nat) (n : Bool) (g : Reg → BitVec 64) : Prop := Xj j g ∧ g .x3 = if n then 1 else 0

theorem lsr_num : ∀ a < 128, ∀ b < 2, BitVec.ofNat 64 (2 * a + b) >>> 1 = BitVec.ofNat 64 a ∧ BitVec.ofNat 64 (2 * a + b) >>> 7 = if 64 ≤ a then 1 else 0 := by decide +kernel

theorem lsr_hi (u v j : Nat) : BitVec.ofNat 64 (FastNaf.pbyte u v (2 * j + 1)).toNat >>> 1 = BitVec.ofNat 64 ((FastNaf.byte 5 v j).toNat % 128) ∧
    BitVec.ofNat 64 (FastNaf.pbyte u v (2 * j + 1)).toNat >>> 7 = if 64 ≤ (FastNaf.byte 5 v j).toNat % 128 then 1 else 0 := by
  rw [FastNaf.pbyte_hi]
  exact lsr_num _ (Nat.mod_lt _ (by decide)) _ (by split <;> decide)

theorem At.word (h : At p W X o s) (h19 : Xj j s.gpr) (hj : j < 522) {c : Nat} (hc : c < 2) :
    WP isa (.block (P521Joint.word c)) s fun t => t.gpr .x2 = BitVec.ofNat 64 (FastNaf.pbyte p.u p.v (2 * j + c)).toNat ∧ Keeps [.x2, .x16] s t :=
  word_ok h.scr h19 hj hc (h.byte (by omega))

theorem ct_x19 {f : Reg → BitVec 64} (h : f .x0 = p.base) (k : Xj j f) : ∀ r ∈ [Reg.x0, .x19], f r = if r = .x0 then p.base else BitVec.ofNat 64 j := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h
  · exact k

theorem readG_D (hj : j < 522) : D (.block P521Joint.readG) (At p W (Xj j)) (At p W (X2 j (FastNaf.byte 9 p.u j).toNat)) :=
  D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k)
    fun _ _ h => h.regs (rs := [.x2, .x16]) (by decide) (WP.mono (h.word h.x hj (by decide)) fun _ ⟨a, k⟩ => ⟨k, (k.gpr _ (by decide)).trans h.x, by rw [a, Nat.add_zero, FastNaf.pbyte_lo]⟩)

theorem shr_ok (t : State) (d n : Reg) {k : Nat} (hk : k < 64) : WP isa (.block [.lsr .x d n k]) t fun u => u.gpr d = t.gpr n >>> k ∧ Keeps [d] t u := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hk, Size.bits, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨by rw [RegUpd.gpr_write_self, BitVec.setWidth_eq], fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  simp only [RegUpd.gpr_write, hq, ite_false]

theorem readQ_D (hj : j < 522) : D (.block P521Joint.readQ) (At p W (Xj j)) (At p W (X2 j ((FastNaf.byte 5 p.v j).toNat % 128))) :=
  D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k)
    fun _ _ h => h.regs (rs := [.x2, .x16]) (by decide) (by
      rw [P521Joint.readQ, WP.block_append_iff]
      refine WP.mono (h.word h.x hj (by decide)) fun t ⟨a, k⟩ => WP.mono (shr_ok t .x2 .x2 (by decide)) fun u ⟨b, l⟩ => ?_
      exact ⟨k.trans (l.mono (by decide)), (l.gpr _ (by decide)).trans ((k.gpr _ (by decide)).trans h.x), by rw [b, a, (lsr_hi _ _ _).1]⟩)

theorem signQ_D (hj : j < 522) : D (.block P521Joint.signQ) (At p W (Xj j)) (At p W (X3 j (decide (64 ≤ (FastNaf.byte 5 p.v j).toNat % 128)))) :=
  D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k)
    fun _ _ h => h.regs (rs := [.x2, .x16, .x3]) (by decide) (by
      rw [P521Joint.signQ, WP.block_append_iff]
      refine WP.mono (h.word h.x hj (by decide)) fun t ⟨a, k⟩ => WP.mono (shr_ok t .x3 .x2 (by decide)) fun u ⟨b, l⟩ => ?_
      exact ⟨(k.mono (by decide)).trans (l.mono (by decide)), (l.gpr _ (by decide)).trans ((k.gpr _ (by decide)).trans h.x), by rw [b, a, (lsr_hi _ _ _).2]; simp only [decide_eq_true_eq]⟩)

theorem signG_D (hj : j < 522) : D (.block P521Joint.signG) (At p W (Xj j)) (At p W (X3 j (FastNaf.negative 9 p.u j))) :=
  D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k)
    fun _ _ h => h.regs (rs := [.x2, .x16, .x3]) (by decide) (by
      rw [P521Joint.signG, WP.block_append_iff]
      refine WP.mono (h.word h.x hj (by decide)) fun t ⟨a, k⟩ => ?_
      have e := sgn1 ((FastNaf.byte 5 p.v j).toNat % 128) (FastNaf.negative 9 p.u j)
      rw [← FastNaf.pbyte_hi, BitVec.and_comm] at e
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, a, show 16 * 0 < 64 by decide, Size.bits, ite_true, Option.some.injEq, exists_eq_left', RegUpd.gpr_write, reduceCtorEq, ite_false, BitVec.setWidth_eq]
      refine ⟨⟨fun q hq => ?_, k.mem, k.rd, k.wr, k.sp⟩, (k.gpr _ (by decide)).trans h.x, (RegUpd.gpr_write_self ..).trans ((BitVec.setWidth_eq _).trans e)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      have := k.gpr q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hq.1, hq.2.1⟩)
      simpa only [RegUpd.gpr_write, hq.2.2, ite_false] using this)

end

section
variable (hc : CfgOk p521) {p : Pm} {j : Nat}

theorem ct_x2 {y : Nat} {f : Reg → BitVec 64} (h : f .x0 = p.base) (k : X2 j y f) : ∀ r ∈ [Reg.x0, .x2, .x19], f r = if r = .x0 then p.base else if r = .x2 then BitVec.ofNat 64 y else BitVec.ofNat 64 j := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact h
  · exact k.2
  · exact k.1

theorem clob_ok {c : Prog isa} {r : Reg} (h : c.allInstrs (fun i => !clobbers i r) = true) : ∀ i ∈ instrs c, clobbers i r = false := by
  rw [Code.allInstrs_eq] at h
  exact fun i hi => by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h i hi

theorem wp_x19 {c : Prog isa} (h : c.allInstrs (fun i => !clobbers i .x19) = true) {s : State} {Q : State → Prop} (k : WP isa c s Q) : WP isa c s fun t => Q t ∧ t.gpr .x19 = s.gpr .x19 := by
  obtain ⟨l, t, e, q⟩ := k
  exact ⟨l, t, e, q, Exec.gpr (clob_ok h) e⟩

theorem loadQ_D (H : Crv C) {r : F3} (h0 : FastNaf.magnitude 5 p.v j ≠ 0) :
    D P521Joint.loadQ (At p (rW r) (X2 j ((FastNaf.byte 5 p.v j).toNat % 128))) (At p (rW r ++ eW (xyOf (mul (FastNaf.magnitude 5 p.v j) p.P))) (Xj j)) :=
  D.at (rs := [.x0, .x2, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x2, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x2 h k)
    fun o s h => by
      obtain ⟨y, i, e, hy, ho, hi, hi', em, -⟩ := FastNaf.byte5_ok h0
      rw [em]
      exact h.wp (WP.mono (wp_x19 (by decide +kernel) (loadQ_ok H h hy ho hi hi' (h.x.2.trans (by rw [e])))) fun t ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d.trans h.x.1⟩)

/-- A block in two parts. -/
theorem D.append {σ : Type} {a b : List Instr} {I J F : σ → State → Prop} (h : D (.block a) I J) (k : D (.block b) J F) : D (.block (a ++ b)) I F :=
  ⟨fun x s hi => WP.block_append_iff.mpr (WP.mono (h.ok x s hi) fun t hj => k.ok x t hj), RelCT.block_append (h.seq k).ct⟩

theorem mov_ok (t : State) (d n : Reg) : WP isa (.block [.addImm .x d n 0]) t fun u => u.gpr d = t.gpr n ∧ Keeps [d] t u := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 0 < 4096 by decide, Size.bits, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨by rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]; exact BitVec.add_zero _, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  simp only [RegUpd.gpr_write, hq, ite_false]

/-- The digit's byte in `x5`, its sign's in `x2`. -/
abbrev X5 (j y z : Nat) (g : Reg → BitVec 64) : Prop := Xj j g ∧ g .x5 = BitVec.ofNat 64 y ∧ g .x2 = BitVec.ofNat 64 z

theorem loadG_D (H : Crv C) {r : F3} (hj : j < 522) (h0 : FastNaf.magnitude 9 p.u j ≠ 0) :
    D P521Joint.loadG (At p (rW r) (X2 j (FastNaf.byte 9 p.u j).toNat)) (At p (rW r ++ eW (xyOf (mul (FastNaf.magnitude 9 p.u j) (G C)))) (Xj j)) := by
  rw [loadG_eq, ← List.append_assoc]
  refine D.append (J := At p (rW r) (X5 j (FastNaf.byte 9 p.u j).toNat (FastNaf.pbyte p.u p.v (2 * j + 1)).toNat)) ?_ ?_
  · refine D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k.1)
      fun o s h => h.regs (rs := [.x5, .x2, .x16]) (by decide) ?_
    rw [WP.block_append_iff]
    refine WP.mono (mov_ok s .x5 .x2) fun a ⟨a5, ka⟩ => ?_
    have x19 := (ka.gpr .x19 (by decide)).trans h.x.1
    refine WP.mono (word_ok (z := FastNaf.pbyte p.u p.v (2 * j + 1)) (h.scr.of_keeps ka (by decide)) x19 hj (by decide) (by rw [ka.mem]; exact h.byte (by omega))) fun b ⟨b2, kb⟩ => ?_
    exact ⟨(ka.mono (by decide)).trans (kb.mono (by decide)), (kb.gpr _ (by decide)).trans x19, (kb.gpr _ (by decide)).trans (a5.trans h.x.2), b2⟩
  · refine D.at (rs := [.x0, .x5, .x2]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x5, .x2]) (fun _ _ _ _ h => h) (by taint_decide))
      (fun r => if r = .x0 then p.base else if r = .x5 then BitVec.ofNat 64 (FastNaf.byte 9 p.u j).toNat else BitVec.ofNat 64 (FastNaf.pbyte p.u p.v (2 * j + 1)).toNat) (fun f h k q hq => ?_)
      fun o s h => h.wp (WP.mono (wp_x19 (by decide +kernel) (loadG_ok H h h0 h.x.2.1 h.x.2.2)) fun t ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d.trans h.x.1⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h
    · exact k.2.1
    · exact k.2.2

/-- An entry with its digit's sign. -/
abbrev sgE (n : Bool) (e : Fe C × Fe C) : Fe C × Fe C := (e.1, if n then -e.2 else e.2)

/-- The sum's triple after a digit. -/
noncomputable def digR (p : Pm) (r : F3) (y : Nat) (e : Fe C × Fe C) : F3 := if y = 0 then r else addR p r e

theorem D.pure {σ : Type} {c : Prog isa} {I F : σ → State → Prop} {Q : Prop} (h : Q → D c I F) : D c (fun x s => I x s ∧ Q) F :=
  ⟨fun x s hi => (h hi.2).ok x s hi.1, fun _ _ _ _ _ _ ⟨⟨x, hx⟩, y, hy⟩ a b => (h hx.2).ct _ _ _ _ _ _ ⟨⟨x, hx.1⟩, y, hy.1⟩ a b⟩

variable (ck : Ck) (hC : Law C) (hM3 : AM3 C) (h1 : K.one < C.p)
include hc ck hC hM3 h1

theorem digit_D {read sign : List Instr} {load : Prog isa} {y : Nat} {n : Bool} {e : Fe C × Fe C} {r : F3} {A B : Point C} (hy : y < 256)
    (rd : D (.block read) (At p (rW r) (Xj j)) (At p (rW r) (X2 j y)))
    (ld : y ≠ 0 → D load (At p (rW r) (X2 j y)) (At p (rW r ++ eW e) (Xj j)))
    (sg : D (.block sign) (At p (rW r ++ eW e) (Xj j)) (At p (rW r ++ eW e) (X3 j n)))
    (hA : onCurve C A = true) (hB : onCurve C B = true) (iB : y ≠ 0 → InvJ C (sgE n e).1 (sgE n e).2 1 B) (h0 : y = 0 → B = .infinity) :
    D (P521Joint.digitA read sign load) (fun o t => At p (rW r) (Xj j) o t ∧ InvJ C r.1 r.2.1 r.2.2 A)
      fun o t => At p (rW (digR p r y (sgE n e))) (Xj j) o t ∧ InvJ C (digR p r y (sgE n e)).1 (digR p r y (sgE n e)).2.1 (digR p r y (sgE n e)).2.2 (add A B) := by
  refine D.pure fun iA => ?_
  have ev : ∀ o s, At p (rW r) (X2 j y) o s → VG.AArch64.eval (.nonzero .x .x2) s = some (decide (y ≠ 0)) := fun o s h => by
    refine (eval_nz .x2 s).trans (congrArg some ?_)
    rw [h.x.2]
    by_cases hz : y = 0
    · subst hz; rfl
    · rw [decide_eq_true hz, bne_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat] at this
      have z : (0 : BitVec 64).toNat = 0 := rfl
      omega
  refine D.seq rd (D.ite ev ?_)
  by_cases hz : y = 0
  · rw [ite_eq_right (by simp [hz])]
    refine D.nil fun o s h => ?_
    rw [digR, ite_eq_left hz, h0 hz, add_infinity]
    exact ⟨h.sub (fun _ h => h) (·.1), iA⟩
  rw [ite_eq_left (by simp [hz]), digR, ite_eq_right hz]
  refine D.seq (ld hz) (D.seq sg (D.seq (J := At p (rW r ++ eW (sgE n e)) (Xj j)) ?_ (D.seq (J := At p (aW r (sgE n e)) (Xj j)) ?_ (add_D hc ck hC hM3 h1 hA hB iA (iB hz) j))))
  · refine D.ite (b := n) (fun o s h => ?_) ?_
    · refine (eval_nz .x3 s).trans (congrArg some ?_)
      rw [h.x.2]; cases n <;> rfl
    cases n with
    | true =>
      exact D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k.1)
        fun o s h => (h.sub (X' := Xj j) (fun _ h => h) (·.1)).neg hc
    | false => exact D.nil fun o s h => h.sub (fun _ h => h) (·.1)
  · exact D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k)
        fun o s h => setup_ok hc h

end

/-! ## The loop -/

/-- The sum's triple after both digits of a position. -/
noncomputable def dsR (p : Pm) (r : F3) (j : Nat) : F3 :=
  digR p (digR p r ((FastNaf.byte 5 p.v j).toNat % 128) (sgE (decide (64 ≤ (FastNaf.byte 5 p.v j).toNat % 128)) (xyOf (mul (FastNaf.magnitude 5 p.v j) p.P))))
    (FastNaf.byte 9 p.u j).toNat (sgE (FastNaf.negative 9 p.u j) (xyOf (mul (FastNaf.magnitude 9 p.u j) (G C))))

/-- The sum's triple where `j` digits are left, from the top. -/
noncomputable def rS (p : Pm) (j : Nat) : F3 := dsR p (if j < 521 then dblJF (rS p (j + 1)).1 (rS p (j + 1)).2.1 (rS p (j + 1)).2.2 else (0, 1, 0)) j
termination_by 521 - j

/-- The sum's triple stands for a point. -/
abbrev Js (r : F3) (A : Point C) : Prop := InvJ C r.1 r.2.1 r.2.2 A

theorem point_zero {P : Point C} {w k j : Nat} (h : FastNaf.magnitude w k j = 0) : FastNaf.point C P w k j = .infinity := by
  have hi : Spec.Weierstrass.mul 0 P = .infinity := by rw [Spec.Weierstrass.mul]; rfl
  rw [FastNaf.point, h, hi]; split <;> rfl

theorem point_inv (H : Crv C) {P : Point C} {w k j : Nat} {n : Bool} (hn : FastNaf.negative w k j = n) (h : mul (FastNaf.magnitude w k j) P ≠ .infinity) :
    InvJ C (sgE n (xyOf (mul (FastNaf.magnitude w k j) P))).1 (sgE n (xyOf (mul (FastNaf.magnitude w k j) P))).2 1 (FastNaf.point C P w k j) := by
  have hi := inv_xy H h
  subst hn
  unfold FastNaf.point
  cases FastNaf.negative w k j with
  | true => exact hi.negY
  | false => exact hi

theorem byte9_zero (k j : Nat) : (FastNaf.byte 9 k j).toNat = 0 ↔ FastNaf.magnitude 9 k j = 0 := by
  have l : FastNaf.magnitude 9 k j ≤ 255 := FastNaf9.magnitude_le k j
  have h0 := FastNaf.negative_magnitude_pos 9 k j
  rw [FastNaf.byte_toNat]
  cases hn : FastNaf.negative 9 k j
  · simp only [Bool.false_eq_true, ite_false]
  · have := h0 hn
    simp only [ite_true]; omega

theorem At.same {p : Pm} {W : Sl} {j : Nat} {o s t : State} (h : At p W (Xj j) o s) (h0 : t.gpr .x0 = s.gpr .x0) (h19 : t.gpr .x19 = s.gpr .x19) (hr : t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) (hy : t.syms = s.syms)
    (hm : t.mem = s.mem) (hu : Un s t) : At p W (Xj j) o t :=
  ⟨h.org, h0.trans h.x0, h.un.trans hu, ⟨hr.1.trans h.rw_.1, hr.2.1.trans h.rw_.2.1, hr.2.2.trans h.rw_.2.2⟩, hy.trans h.sy, hm ▸ h.mem, hm ▸ h.h, h19.trans h.x⟩

section
variable (hc : CfgOk p521) (ck : Ck) (H : Crv C) (h1 : K.one < C.p) {p : Pm} (hP : onCurve C p.P = true) (hP0 : p.P ≠ .infinity) (hG : onCurve C (G C) = true) (hG0 : G C ≠ .infinity)
include hc ck H h1 hP hP0 hG hG0

theorem digits_D {j : Nat} (hj : j < 522) {r : F3} {A : Point C} (hA : onCurve C A = true) :
    D P521Joint.digits (fun o t => At p (rW r) (Xj j) o t ∧ Js r A)
      fun o t => At p (rW (dsR p r j)) (Xj j) o t ∧ Js (dsR p r j) (add (add A (FastNaf.point C p.P 5 p.v j)) (FastNaf.point C (G C) 9 p.u j)) := by
  have nz {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {w k : Nat} (hl : FastNaf.magnitude w k j < C.n) (hm : FastNaf.magnitude w k j ≠ 0) : mul (FastNaf.magnitude w k j) P ≠ .infinity := fun e => by
    have h1 := Nat.le_of_dvd (by omega) (H.ord P hP hP0 _ e)
    omega
  have l5 : FastNaf.magnitude 5 p.v j < C.n := by have := FastNaf.magnitude_le (.inl rfl : FastNaf.Width 5) p.v j; have := H.n1; omega
  have l9 : FastNaf.magnitude 9 p.u j < C.n := by have : FastNaf.magnitude 9 p.u j ≤ 255 := FastNaf9.magnitude_le p.u j; have := H.n9; omega
  have cQ := FastNaf.onCurve_point H.law hP 5 p.v j
  refine D_callVec (by rw [← Code.allInstrs_eq]; decide +kernel) (D.seq
    (digit_D hc ck H.law H.am3 h1 (by omega) (readQ_D hj) (fun h => loadQ_D H fun e => h ((FastNaf.byte5_mod _ _).mpr e)) (signQ_D hj) hA cQ
      (fun h => ?_) fun h => point_zero ((FastNaf.byte5_mod _ _).mp h))
    (digit_D hc ck H.law H.am3 h1 (BitVec.isLt _) (readG_D hj) (fun h => loadG_D H hj fun e => h ((byte9_zero _ _).mpr e)) (signG_D hj) (H.law.onCurve_add hA cQ) (FastNaf.onCurve_point H.law hG 9 p.u j)
      (fun h => point_inv H rfl (nz hG hG0 l9 fun e => h ((byte9_zero _ _).mpr e))) fun h => point_zero ((byte9_zero _ _).mp h))) (fun o s h => ⟨h.1.same rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ⟨rfl, rfl, rfl⟩, h.2⟩)
      fun o t w h => ⟨h.1.same rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ⟨rfl, rfl, rfl⟩, h.2⟩
  have hm : FastNaf.magnitude 5 p.v j ≠ 0 := fun e => h ((FastNaf.byte5_mod _ _).mpr e)
  obtain ⟨y, _, e, -, -, -, -, -, en⟩ := FastNaf.byte5_ok hm
  exact point_inv H (by rw [e]; exact en) (nz hP hP0 l5 hm)

/-- The states of the loop. -/
abbrev Lp (p : Pm) (j : Nat) (o s : State) : Prop := (At p (rW (rS p j)) (Xj j) o s ∧ Js (rS p j) (jointPoint (G C) p.P p.u p.v j 9)) ∧ j ≤ 521

theorem step_D (j : Nat) : D P521Joint.step (Lp p (j + 1)) fun o t => Lp p j o t ∧ (t.gpr .x19 = 0 ↔ j = 0) := by
  refine D.pure fun hj => D.pure fun hi => ?_
  have hA := jointPoint_curve H.law hG hP p.u p.v (j + 1) 9
  have e : rS p j = dsR p (dblJF (rS p (j + 1)).1 (rS p (j + 1)).2.1 (rS p (j + 1)).2.2) j := by rw [rS, ite_eq_left (by omega)]
  refine D.seq (J := At p (rW (rS p (j + 1))) (Xj j)) (D.at (rs := [.x0, .x19]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, .x19]) (fun _ _ _ _ h => h) (by taint_decide)) _ (fun _ h k => ct_x19 h k)
    fun o s h => h.regs (rs := [.x19]) (by decide) (WP.mono (decCounter_ok s (j := j + 1) (by omega) (by omega) h.x) fun t ⟨a, k⟩ => ⟨k, a⟩))
    (D.seq (J := fun o t => At p (rW (dblJF (rS p (j + 1)).1 (rS p (j + 1)).2.1 (rS p (j + 1)).2.2)) (Xj j) o t ∧ Js (dblJF (rS p (j + 1)).1 (rS p (j + 1)).2.1 (rS p (j + 1)).2.2) _)
      ((dbl_D hc ck _ j).mono (fun _ _ h => h) fun _ _ h => ⟨h, hi.dbl H.law H.am3 hA⟩)
      ((digits_D hc ck H h1 hP hP0 hG hG0 (by omega) (H.law.onCurve_add hA hA)).mono (fun _ _ h => h) fun o t h => ?_))
  rw [← e, jointPoint_step H.law hG hP p.u p.v j 9] at h
  refine ⟨⟨h, by omega⟩, ?_⟩
  rw [show t.gpr .x19 = _ from h.1.x]
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat] at this
  have z : (0 : BitVec 64).toNat = 0 := rfl
  omega

theorem first_D (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) : D P521Joint.digits (At p (rW (0, 1, 0)) (Xj 521)) (Lp p 521) := by
  refine (digits_D hc ck H h1 hP hP0 hG hG0 (j := 521) (r := (0, 1, 0)) (A := .infinity) (by decide) rfl).mono (fun _ _ h => ⟨h, .inl ⟨rfl, rfl⟩⟩) fun o t h => ⟨?_, by decide⟩
  rw [rS, ite_eq_right (by decide)]
  have e := jointPoint_step H.law hG hP p.u p.v 521 9
  rw [jointPoint_topB (G C) p.P hu hv 9] at e
  rw [← e]
  exact h

end

/-! ## The whole sum -/

/-- Where the sum goes. -/
abbrev RW : List (Nat × Nat) := [(p521.sl RX, 72), (p521.sl RY, 72), (p521.sl RZ, 72)]

/-- The sum's triple for the point, and what the code keeps. -/
structure Res (p : Pm) (o t : State) : Prop where
  x0 : t.gpr .x0 = p.base
  un : Un o t
  mem : Unch p.base (FW ++ RW) o.mem t.mem
  lt : ∀ i ∈ [RX, RY, RZ], wordsVal t.mem p.base (p521.sl i) 9 < C.p
  rep : Rep C (tv C 9 p.base t.mem (p521.sl RX)) (tv C 9 p.base t.mem (p521.sl RY)) (tv C 9 p.base t.mem (p521.sl RZ)) (add (mul p.u (G C)) (mul p.v p.P))

theorem kn : K.M.n = p521.n := rfl

theorem copyR_ok {base : Addr} {s : State} (hs : Scr s base SZ) : WP isa (.block (copyPt 9 (p521.pt RX RY RZ) K.R)) s fun t => (t.gpr .x0 = base ∧ Un s t) ∧ Unch base RW s.mem t.mem ∧
    wordsVal t.mem base (p521.sl RX) 9 = wordsVal s.mem base K.R.x 9 ∧ wordsVal t.mem base (p521.sl RY) 9 = wordsVal s.mem base K.R.y 9 ∧ wordsVal t.mem base (p521.sl RZ) 9 = wordsVal s.mem base K.R.z 9 := by
  rw [copyPt, List.append_assoc, WP.block_append_iff]
  refine WP.mono (copy_ok 9 hs (o := p521.sl RX) (a := K.R.x) (by decide) (by decide) (by decide) (by decide) (by decide)) fun a ⟨va, ka, oa⟩ => ?_
  have sa := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 9 sa (o := p521.sl RY) (a := K.R.y) (by decide) (by decide) (by decide) (by decide) (by decide)) fun b ⟨vb, kb, ob⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  refine WP.mono (copy_ok 9 sb (o := p521.sl RZ) (a := K.R.z) (by decide) (by decide) (by decide) (by decide) (by decide)) fun c ⟨vc, kc, oc⟩ => ?_
  have ua := oa.unch
  have ub := ob.unch
  have uc := oc.unch
  have ks {r : Reg} (h : r ∈ [Reg.x26, .x27, .x28]) : c.gpr r = s.gpr r := ((kc.gpr r (by revert r; decide)).trans (kb.gpr r (by revert r; decide))).trans (ka.gpr r (by revert r; decide))
  refine ⟨⟨(sb.of_keepRegs kc (by decide)).x0, ks (by simp), ks (by simp), ks (by simp)⟩, (ua.trans ub).trans uc, ?_, ?_, ?_⟩
  · exact (uc.wordsVal (by decide) (by decide)).trans ((ub.wordsVal (by decide) (by decide)).trans va)
  · exact (uc.wordsVal (by decide) (by decide)).trans (vb.trans (ua.wordsVal (by decide) (by decide)))
  · exact vc.trans ((ub.wordsVal (by decide) (by decide)).trans (ua.wordsVal (by decide) (by decide)))

section
variable (hc : CfgOk p521) {p : Pm}
include hc

theorem one_1 : toM C.p (2 ^ (64 * K.M.n)) K.one = 1 := by
  rw [kn]; exact (toM_cmont (c := p521) hc.toBaseCfgOk 1).trans rfl

theorem p_lt : C.p < 2 ^ (64 * K.M.n) := by rw [kn]; exact hc.p_lt

theorem set_ok {o s : State} {W : Sl} (h : At p W (fun _ => True) o s) {d v : Nat} {x : Fe C} (hd : d ∈ winOther K) (hv : v < C.p) (hx : toM C.p (2 ^ (64 * K.M.n)) v = x) (hW : d ∉ W.map Prod.fst) :
    WP isa (.block (setConst K.M.n d v)) s (At p ((d, x) :: W) (fun _ => True) o) :=
  h.wp (WP.mono (setField_ok win_lay.lay (win_al hc).al (h.inv hc (V := []) fun _ h => absurd h List.not_mem_nil) (winOther_mem hd) hv (p_lt hc)) fun t ⟨k, i⟩ => by
    obtain ⟨a, b, c⟩ := h.op' (W' := (d, x) :: W) hd k i ((Fun.update_self ..).trans hx) fun w hw => (List.mem_cons.mp hw).imp id fun hw => ⟨hw, fun e => hW (e ▸ List.mem_map_of_mem hw)⟩
    exact ⟨a, b, c, trivial⟩)

theorem start_ok (h1 : K.one < C.p) {o s : State} (h : At p [] (fun _ => True) o s) :
    WP isa (.block (Jacobian.infinity K K.R ++ ([.movz .x .x19 521 0] : List Instr))) s (At p (rW (0, 1, 0)) (Xj 521) o) := by
  have h0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  rw [Jacobian.infinity, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (set_ok hc h (d := K.R.x) (by decide) h0 (toM_zero _ _) (by decide)) fun a ha => ?_
  rw [WP.block_append_iff]
  refine WP.mono (set_ok hc ha (d := K.R.y) (by decide) h1 (one_1 hc) (show K.R.y ∉ [K.R.x] by decide)) fun b hb => ?_
  rw [WP.block_append_iff]
  refine WP.mono (set_ok hc hb (d := K.R.z) (by decide) h0 (toM_zero _ _) (show K.R.z ∉ [K.R.y, K.R.x] by decide)) fun c hc' => ?_
  refine hc'.regs (rs := [.x19]) (by decide) (W := [(K.R.z, 0), (K.R.y, 1), (K.R.x, 0)]) (X' := Xj 521) (WP.mono (setCounter_ok c (j := 521) (by decide)) fun t ⟨a, k⟩ => ⟨k, a⟩) |> fun h => WP.mono h fun t ht => ht.sub (fun w hw => ?_) id
  simp only [rW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact List.mem_of_getElem? (i := 2) rfl
  · exact List.mem_of_getElem? (i := 1) rfl
  · exact List.mem_of_getElem? (i := 0) rfl

variable (ck : Ck) (H : Crv C) (h1 : K.one < C.p) (hP : onCurve C p.P = true) (hP0 : p.P ≠ .infinity) (hG0 : G C ≠ .infinity)
include ck H h1 hP hP0 hG0

omit hP hP0 hG0 in
theorem finish_D : D (PubNaf.finish K) (Lp p 0) fun o t => ∃ r : F3, At p (rW r) (fun _ => True) o t ∧ Rep C r.1 r.2.1 r.2.2 (add (mul p.u (G C)) (mul p.v p.P)) := by
  refine fcD (a := p.base) (S := p.S) ck.finish (fun o s h => ⟨h.1.1.rw_.2.2.trans h.1.1.org.sp, h.1.1.x0⟩) fun o s ⟨⟨h, i⟩, _⟩ => ?_
  rw [jointPoint_zero (G C) p.P p.u p.v 9] at i
  obtain ⟨g, F⟩ := h.org.fixed h.mem
  have hh := h.hold hc
  have m (n : Nat) {w : Nat × Fe C} (e : (rW (rS p 0))[n]? = some w) : w ∈ cW ++ rW (rS p 0) := List.mem_append_right _ (List.mem_of_getElem? e)
  have r1 : ∀ x ∈ winRo K, wordsVal s.mem p.base x K.M.n < C.p := fun x hx => by
    have ks : ∀ x ∈ winRo K, x ∈ [p521.sl AP, p521.sl BM, p521.sl ZERO, p521.sl ONEP] := by decide
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (show x ∈ cW.map Prod.fst from (cG_keys p521Compact).symm ▸ ks x hx)
    exact (hh w (List.mem_append_left _ hw)).2.1
  have r2 : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem p.base x K.M.n < C.p := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (show x ∈ (rW (rS p 0)).map Prod.fst from hx)
    exact (h.h w hw).2.1
  obtain ⟨l, t, e, ⟨st, k, ut⟩, lt, rep⟩ := finishW_ok win_lay (win_al hc) (hp hc) H.law (p_lt hc) h1 (one_1 hc) h.scr (h.mod hc) r1 F.zero r2
    (A := add (mul p.u (G C)) (mul p.v p.P)) (by
      have e0 := h.val hc (m 0 rfl)
      have e1 := h.val hc (m 1 rfl)
      have e2 := h.val hc (m 2 rfl)
      dsimp only at e0 e1 e2
      rw [e0, e1, e2]; exact i)
  · refine ⟨l, t, e, f3 p.base t, h.run (X' := fun _ => True) e ⟨st.x0, ⟨k.gpr _ (by decide), k.gpr _ (by decide), k.gpr _ (by decide)⟩⟩ (unch_loop ut) (fun w hw => ?_) trivial, rep⟩
    simp only [rW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨show K.R.x ∈ winSlots K by decide, lt _ (List.mem_of_getElem? (i := 0) rfl), rfl⟩
    · exact ⟨show K.R.y ∈ winSlots K by decide, lt _ (List.mem_of_getElem? (i := 1) rfl), rfl⟩
    · exact ⟨show K.R.z ∈ winSlots K by decide, lt _ (List.mem_of_getElem? (i := 2) rfl), rfl⟩

theorem points_D (hu : p.u < 2 ^ 521) (hv : p.v < 2 ^ 521) : D P521Joint.points (fun o s => s = o ∧ Or p o) (Res p) := by
  have hG := hc.onG
  rw [P521Joint.points]
  refine D.seq (J := At p (rW (0, 1, 0)) (Xj 521)) (fcD (a := p.base) (S := p.S) (LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)) (fun o s ⟨e, h⟩ => by subst e; exact ⟨h.sp, h.scr.x0⟩) fun o s ⟨e, h⟩ => ?_)
    ((first_D hc ck H h1 hP hP0 hG hG0 hu hv).seq ((D.loop (fun j => step_D hc ck H h1 hP hP0 hG hG0 j) 520).seq ((finish_D hc ck H h1).seq
      (fcD (a := p.base) (S := p.S) (LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)) (fun o s ⟨_, h, _⟩ => ⟨h.rw_.2.2.trans h.org.sp, h.x0⟩) fun o s ⟨r, h, q⟩ => ?_))))
  · subst e
    exact start_ok hc h1 ⟨h, h.scr.x0, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, Unch.refl _ _ _, fun _ h => absurd h List.not_mem_nil, trivial⟩
  · refine WP.mono (copyR_ok h.scr) fun t ⟨x0, u, a, b, c⟩ => ?_
    obtain ⟨-, l0, e0⟩ := h.h (K.R.x, r.1) (List.mem_of_getElem? (i := 0) rfl)
    obtain ⟨-, l1, e1⟩ := h.h (K.R.y, r.2.1) (List.mem_of_getElem? (i := 1) rfl)
    obtain ⟨-, l2, e2⟩ := h.h (K.R.z, r.2.2) (List.mem_of_getElem? (i := 2) rfl)
    refine ⟨x0.1, h.un.trans x0.2, h.mem.trans u, fun i hi => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact lt_of_eq_of_lt a l0
      · exact lt_of_eq_of_lt b l1
      · exact lt_of_eq_of_lt c l2
    · rw [tv_move a, tv_move b, tv_move c]
      have e0 : tv C 9 p.base s.mem K.R.x = r.1 := e0
      have e1 : tv C 9 p.base s.mem K.R.y = r.2.1 := e1
      have e2 : tv C 9 p.base s.mem K.R.z = r.2.2 := e2
      rw [e0, e1, e2]; exact q

end

end VG.Proof.Ecdsa.Verify.AArch64.P521.Fallback
