module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Dig
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6End
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Init
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Plane
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhWin
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Win
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Weierstrass.InvMask
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import Mathlib.Tactic.Ring

-- separate module: the window's proof imports Mathlib's ring, which the exchange's modules must not import publicly

/-!
# P-521's six-base comb: the window

`combWin` (`Impl/Fe48/X86_64/P521C6.lean`): the point as elements (`point_okL`), the scalar's digits
(`digits_ok`), the constants (`setC_ok`, `setPS_ok`), the entry and the plane's seven states (`entC_ok`,
`planeR_ok`), the table (`tbl_run`, `tbl_pts`), the 87 columns (`P521Duo.chainCode_ok`, `qstep_pts`), the end (`fin_wp`, `fin_pts`) and the result as Montgomery words (`toW_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Weierstrass.X86_64 (TblMem)
open VG.Proof.Mont (ofs)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The static of constants and the working space -/

/-- The static of the products' constants and the lookup's rows: in memory, readable, and apart from the working
space. -/
structure ConstsAt (base T : Addr) (s : State) : Prop where
  sym : s.syms constsName = T
  mem : TblMem s T constsWords
  nowrap : T.toNat + 8 * constsWords.length ≤ 2 ^ 64
  far : Region.Disjoint ⟨T, 8 * constsWords.length⟩ ⟨base, 16384⟩

/-- The whole working space, written. -/
noncomputable def parF : Par := { parW with zs := [(0, 16384)] }

theorem kwK_len : kwordsK.length = 60 := by decide +kernel

theorem constsWords_len : constsWords.length = 400 := by decide +kernel

theorem constsWords_length : constsWords.length = kwordsK.length + 340 := by rw [constsWords_len, kwK_len]

theorem parF_cst : parF.cst = kwordsK.lit := rfl

theorem constsWords_small : constsWords.length < 2 ^ 32 := by rw [constsWords_length, kwK_len]; decide

theorem constsWords_getD {i : Nat} (hi : i < kwordsK.length) :
    constsWords.getD i 0 = BitVec.ofNat 64 (kwordsK.getD i 0) :=
  (by decide +kernel : ∀ i < 60, constsWords.getD i 0 = BitVec.ofNat 64 (kwordsK.getD i 0)) i (kwK_len ▸ hi)

/-- Ranges in two disjoint regions are separate. -/
theorem sep_far {T base : Addr} {L n : Nat} (hT : T.toNat + L ≤ 2 ^ 64) (hb : base.toNat + 16384 ≤ 2 ^ 64)
    (hd : Region.Disjoint ⟨T, L⟩ ⟨base, 16384⟩) {d e k : Nat} (hdl : d + n ≤ L) (hek : e + k ≤ 16384) :
    Mem.Sep (T + BitVec.ofNat 64 d) n (base + BitVec.ofNat 64 e) k := by
  intro x h₁ h₂
  rw [Offset.lt_iff x T (by omega)] at h₁
  rw [Offset.lt_iff x base (by omega)] at h₂
  exact hd x (show (x - T).toNat + 1 ≤ L by omega) (show (x - base).toNat + 1 ≤ 16384 by omega)

/-- The context of every vector phase, from the working space and the static at `r10`. -/
theorem ctxF {base T : Addr} {s : State} (hs : Scr s base 16384) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) :
    Ctx parF s where
  win d hd := by
    have hd : d + 32 ≤ 16384 := hd
    rw [hs.rdi]; exact hs.wr.inRegions (Offset.contains_base _ hd (by have := hs.nowrap; omega))
  small := by decide
  rd b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  sep b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  crd d hd := by
    rw [parF_cst, ← kwordsK.lit_eq] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd hd (by have := constsWords_small; omega)
  csep d hd z hz := by
    rw [parF_cst, ← kwordsK.lit_eq] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    simp only [parF, List.mem_singleton] at hz
    subst hz
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + _) 16384
    rw [h10, hs.rdi]
    exact sep_far hC.nowrap hs.nowrap hC.far hd (by decide)
  cst i hi := by
    rw [parF_cst, ← kwordsK.lit_eq] at hi ⊢
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, hC.mem.val i (by rw [constsWords_length]; omega), constsWords_getD hi]
  cb := by decide

/-- The constants survive writes to the working space. -/
theorem ConstsAt.unch {base T : Addr} {s t : State} (h : ConstsAt base T s) (hy : t.syms = s.syms)
    (hrd : t.rd ++ t.wr = s.rd ++ s.wr) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 16384) : ConstsAt base T t := by
  refine ⟨by rw [hy]; exact h.sym, h.mem.of_unch hrd hU hW fun i hi b hb => ?_, h.nowrap, h.far⟩
  have hn := h.nowrap
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := Offset.contains_base T (d := 8 * i + b) (n := 1) (k := 8 * constsWords.length) (by omega) (by omega)
  have := h.far _ hc
  simp only [Region.Contains, Nat.not_le] at this
  simp only [Mont.ofs]
  omega

theorem constsWords_duo : ∀ c < 42, ∀ j < 8, constsWords.getD (64 + 8 * c + j) 0 = P521Duo.duoC c j := by decide +kernel

/-- The doublings' and the columns' vectors, `P521Duo.CB` past the constants at `r10`. -/
theorem dctx_of {base T : Addr} {s : State} (hs : Scr s base 16384) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s)
    {zs : List (Nat × Nat)} (hz : ∀ z ∈ zs, z.1 + z.2 ≤ 16384) : P521Duo.DCtx zs s where
  wr d hd := by rw [hs.rdi]; exact hs.wr.inRegions (Offset.contains_base _ hd (by have := hs.nowrap; omega))
  rd c hc := by
    rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd (by rw [constsWords_len]; unfold Impl.Fe48.X86_64.P521Duo.CB; omega)
      (by rw [constsWords_len]; decide)
  sep c hc z hz' := by
    rw [h10, hs.rdi]
    exact sep_far hC.nowrap hs.nowrap hC.far (by rw [constsWords_len]; unfold Impl.Fe48.X86_64.P521Duo.CB; omega)
      (hz z hz')
  cst c hc j hj := by
    rw [h10, BitVec.add_assoc, ← BitVec.ofNat_add, show Impl.Fe48.X86_64.P521Duo.CB + 64 * c + 8 * j = 8 * (64 + 8 * c + j) by
      unfold Impl.Fe48.X86_64.P521Duo.CB; omega, hC.mem.val _ (by rw [constsWords_len]; omega), constsWords_duo c hc j hj]

/-! ## Scalar blocks keep the vector registers -/

/-- Instructions of `setConst` and of setting a pointer. -/
def vcI : Instr → Bool
  | .alu32 .. | .mov32 .. | .movImm64 .. | .store .. | .mov .. | .alu .. => true
  | _ => false

/-- The vector registers. -/
def VEq (s t : State) : Prop := t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi ∧ t.ymmH = s.ymmH

theorem exec_vC {i : Instr} (hi : vcI i = true) {s t : State} (h : exec i s = some t) : VEq s t := by
  cases i <;> simp only [vcI, Bool.false_eq_true] at hi
  all_goals simp only [reduceExec, Option.map_eq_some_iff] at h
  all_goals first
    | (obtain ⟨v, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)
    | (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩)
    | (unfold State.store64 at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h;
       exact ⟨rfl, rfl, rfl⟩)
    | (unfold execAlu at h
       simp only [Option.bind_eq_some_iff] at h
       obtain ⟨b, -, h⟩ := h
       split at h <;> (try simp only [Option.map_eq_some_iff] at h) <;> obtain ⟨v, -, rfl⟩ := h <;>
         exact ⟨rfl, rfl, rfl⟩)
    | (unfold execAlu32 at h
       simp only [Option.bind_eq_some_iff] at h
       obtain ⟨b, -, h⟩ := h
       split at h <;> (try simp only [Option.map_eq_some_iff, Option.some.injEq] at h) <;>
         first | (obtain ⟨v, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩) | (subst h; exact ⟨rfl, rfl, rfl⟩))

theorem execBlock_vC : ∀ {is : List Instr}, is.all vcI = true → ∀ {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → VEq s s'
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]; exact ⟨rfl, rfl, rfl⟩
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1]
      obtain ⟨a1, b1, c1⟩ := exec_vC hs.1 he
      obtain ⟨a2, b2, c2⟩ := execBlock_vC hs.2 h
      exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem WP.vC {is : List Instr} (hc : is.all vcI = true) {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q) :
    WP isa (.block is) s fun t => Q t ∧ VEq s t := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q, ?_⟩
  cases e with
  | block e => exact execBlock_vC hc e

theorem pl0_veq {s t : State} (h : VEq s t) {p : Nat} (hp : p < 16) (k : Nat) : pl 0 t p k = pl 0 s p k := by
  rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega)]
  obtain ⟨a, b, c⟩ := h
  have e : t.vy (VG.Impl.Rsa.X86_64.CrtIfma.vreg p) = s.vy (VG.Impl.Rsa.X86_64.CrtIfma.vreg p) := by
    cases VG.Impl.Rsa.X86_64.CrtIfma.vreg p <;> simp only [State.vy, State.ymm, a, b, c]
  simp only [envOf, VG.Proof.Bignum.X86_64.Ifma.qv, e]

/-! ## What every phase keeps -/

/-- The registers the phases may change. -/
def kL : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .rbx]

structure Fr (s₀ s : State) : Prop where
  gpr : ∀ r, r ∉ kL → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem Fr.trans {s₀ s₁ s₂ : State} (h : Fr s₀ s₁) (h' : Fr s₁ s₂) : Fr s₀ s₂ :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr⟩

theorem scr_of {r : Reg} (h : r ∉ kL) : scr r = false ∧ r ≠ .rbx := by
  revert h; cases r <;> decide

theorem kp_of {r : Reg} (h : r ∉ kL) : P521Duo.kpR r = true := by
  revert h; cases r <;> decide

theorem Fr.of_vs {P : Par} {s t : State} (h : VsL P s t) : Fr s t :=
  ⟨fun r hr => h.gpr r (scr_of hr).1, h.rd, h.wr⟩

theorem Fr.of_keep {L : List Reg} {s t : State} (h : KeepRegs L s t) (hL : ∀ r ∈ L, r ∈ kL) : Fr s t :=
  ⟨fun r hr => h.gpr r fun m => hr (hL r m), h.rd, h.wr⟩

theorem Fr.keep {s t : State} (h : Fr s t) : KeepRegs kL s t := ⟨h.gpr, h.rd, h.wr⟩

/-- The working space, the static and its address in `r10`. -/
structure St (base T : Addr) (s : State) : Prop where
  scr : Scr s base 16384
  s8 : Scr s base 8192
  cs : ConstsAt base T s
  r10 : s.gpr .r10 = T

theorem St.step {base T : Addr} {s t : State} (h : St base T s) (hd : t.gpr .rdi = s.gpr .rdi)
    (h10 : t.gpr .r10 = s.gpr .r10) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) (hy : t.syms = s.syms)
    {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 16384) : St base T t :=
  ⟨⟨hd.trans h.scr.rdi, hwr ▸ h.scr.wr, h.scr.nowrap⟩, ⟨hd.trans h.s8.rdi, hwr ▸ h.s8.wr, h.s8.nowrap⟩,
    h.cs.unch hy (by rw [hrd, hwr]) hU hW, h10.trans h.r10⟩

theorem St.ctx {base T : Addr} {s : State} (h : St base T s) : Ctx parF s := ctxF h.scr h.r10 h.cs

/-! ## The chain, its end and the result -/

section Back
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P521 (MP tm Cv toW_ok ctx_ok kat_of)
open Fin.CommRing

theorem fK1_eq : ∀ l < 4, fK1.getD l .zero = ⟨0, l, 16777217, 0⟩ := by decide

theorem fS1_eq {m : Nat} [NeZero m] (E : Nat → Fin m) : ∀ l < 4, evF E (fS1.getD l []) = E (16 + l) := by
  intro l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> exact evF_one _ _

theorem uw_le : ∀ j < 11, UW j ≤ 2 ^ 24 := by decide

/-- An element in registers, as the products' framework of `toW` reads it. -/
theorem hd_of_hdW {s : State} {l : Nat} {x : Fin p} (h : HdW UW 0 11 s ⟨0, l, 16777217, 0⟩ x) : Hd 0 11 s ⟨0, l, 41⟩ x := by
  refine ⟨fun j hj => ?_, h.val⟩
  obtain ⟨h1, h2⟩ := h.bd j hj
  have hu := uw_le j hj
  have hn := le_un 11
  dsimp only at h1 h2 ⊢
  constructor
  · have : (0 : Int) ≤ (((41 - nn 11) * un 11 : Nat) : Int) := Int.natCast_nonneg _
    omega
  · have e : ((41 * un 11 : Nat) : Int) = 41 * (un 11 : Int) := by push_cast; ring
    rw [e]
    have : (16777217 : Int) * (UW j : Int) ≤ 16777217 * 2 ^ 24 := by
      have : ((UW j : Nat) : Int) ≤ ((2 ^ 24 : Nat) : Int) := Int.ofNat_le.2 hu
      push_cast at this
      omega
    have : ((2 ^ 56 : Nat) : Int) ≤ (un 11 : Int) := Int.ofNat_le.2 hn
    push_cast at this
    omega

theorem hdW_veq {s t : State} (hv : VEq s t) {l : Nat} {x : Fin p} (h : HdW UW 0 11 s ⟨0, l, 16777217, 0⟩ x) :
    HdW UW 0 11 t ⟨0, l, 16777217, 0⟩ x := by
  have e : ∀ j < 11, pl 0 t (0 + j) l = pl 0 s (0 + j) l := fun j hj => pl0_veq hv (by omega) l
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  dsimp only
  rw [numL]
  rw [numL]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

theorem curve_p : Spec.P521.p = Cv.p := rfl

/-- `r10` at the products' constants of `toW`. -/
theorem r10_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 VG.Impl.Fe48.X86_64.P521.KB))]) s
    fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2440 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  xrun []
  all_goals first | rfl | decide

/-- What the chain, the end and `toW` write. -/
def zB : List (Nat × Nat) := P521Duo.zG ++ zF ++ [(2440, 272)] ++ P521.wW

theorem hold4 {s : State} {x : Nat → Fin p} (h : ∀ l < 4, HdW UW 0 11 s ⟨0, l, 16777217, 0⟩ (x l)) :
    Holds 0 11 s [⟨0, 0, 41⟩, ⟨0, 1, 41⟩, ⟨0, 2, 41⟩, ⟨0, 3, 41⟩] x := by
  intro i hi
  have hi : i < 4 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact hd_of_hdW (h _ (by decide))

/-- The result: `k P`, twice its projective coordinates in Montgomery's form at 1072, 1144 and 1216. -/
def RepR (base : Addr) (m : Mem) (k : Int) (P : Point Cv) : Prop :=
  Rep Cv (tm base m 1072) (tm base m 1144) (tm base m 1216) (zmul k P)

theorem rep2 {C : Curve} (hL : Law C) (h2 : (2 : Fe C) ≠ 0) {x y z X Y Z xR yR : Fe C} (hZ : Z ≠ 0)
    (hx : x = 2 * X) (hy : y = 2 * Y) (hz : z = 2 * Z) (hX : X = xR * Z) (hY : Y = yR * Z) :
    Rep C x y z (.affine xR yR) := by
  subst hx hy hz hX hY
  exact ⟨hL.mul_ne_zero h2 hZ, by ring, by ring⟩

/-- The end's inputs: the chain's results, the constants and the table's scale. -/
def fIn (w : P521Duo.CS6) (n S : Fin p) (i : Nat) : Fin p :=
  [w.X, w.e, w.z, w.K, w.u, n, 0, 0, 0, Fin.ofNat p inv24, S, S * S * S].getD i 0

theorem fK0_len : fK0.length = 12 := by decide

theorem dg_unch {s t : State} {zs : List (Nat × Nat)} (hd : t.gpr .rdi = s.gpr .rdi)
    (hm : Unch (s.gpr .rdi) zs s.mem t.mem) (hz : ∀ w ∈ zs, MK + 87 ≤ w.1 ∨ w.1 + w.2 ≤ MK) {c : Nat} (hc : c < 87) :
    dg t c = dg s c := by
  unfold dg
  rw [hd, hm.byte (d := MK + c) (fun w hw => by have := hz w hw; omega) (by simp only [MK]; omega)]

theorem tK16_q : tK16.getD 64 .zero = ⟨315, 0, 16777217, 0⟩ ∧ tK16.getD 68 .zero = ⟨293, 0, 16777217, 0⟩ ∧
    tK16.getD 72 .zero = ⟨392, 0, 16777217, 0⟩ ∧ tK16.getD 76 .zero = ⟨403, 0, 16777217, 0⟩ := by decide

theorem tK16_len : tK16.length = 84 := by decide

/-- The chain's state after `D` columns, unless the scalar is exceptional. -/
def QK (S : Fin p) (P : Point Cv) (e : Nat → Nat → Int) (Ex En : Nat → Fin p) (D : Nat) (v : P521Duo.CS6) : Prop :=
  ¬ (Cv.n : Int) ∣ acc e 87 → QC (C := Cv) S P e Ex En D v.U v.X v.e v.z v.K v.u

/-- From the table's results to the result: the chain, the end and `toW` give `acc 87` times `P`, twice its projective
coordinates, in Montgomery's form. -/
theorem mid_ok {M : Impl.Mont.Mod} (h : MP M) (htI : (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll = (VG.Impl.Fe48.X86_64.P521.toW M).inline)
    {base T : Addr} {s : State} {P : Point Cv} {B : Nat → Bool}
    (hL : Law Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (hT : St base T s) (hM : Mont.ModOkW M 8192 p s.mem base) (hk : KOk kFix s)
    (hD : ∀ c < 87, dg s c = dgv B c)
    (hCs : ∀ k < 4, HdW UW 0 11 s (cE k) ([0, 0, 0, Fin.ofNat p inv24].getD k 0))
    {y : Nat → Fin p} (hH : HoldsW UW 0 11 s tK16 y) {S : Fin p} (hS : S ≠ 0)
    (hE : ∀ i < 32, TEnt (C := Cv) S (y (tXq.getD i 0)) (y (tNq.getD i 0)) (zmul (entM i) P))
    (hSc : Sc (C := Cv) S (y qSx) (y qSy) (zmul 2 P)) (hFs : y qFsc = S) (hFc : y qFc = S * S * S) :
    WP isa (.seq chain.inlineAll (.seq (steps finSteps).inlineAll
      (.seq (.block (VG.Impl.Weierstrass.X86_64.setConst 34 VG.Impl.Fe48.X86_64.P521.KB VG.Impl.Fe48.X86_64.P521.knum ++ [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 VG.Impl.Fe48.X86_64.P521.KB))]))
      (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll))) s
      fun s' => KeepRegs (VG.Proof.Weierstrass.X86_64.invClob 9) s s' ∧ Unch base zB s.mem s'.mem ∧
        Mont.ModOkW M 8192 p s'.mem base ∧ (∀ a ∈ [1072, 1144, 1216], Mont.wordsVal s'.mem base a 9 < p) ∧
        (¬ (Cv.n : Int) ∣ acc (eB B) 87 →
          RepR base s'.mem (acc (eB B) 87) P) := by
  have hn := hT.scr.nowrap
  have h2 : (2 : Fe Cv) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by decide +kernel)
  obtain ⟨q64, q68, q72, q76⟩ := tK16_q
  have hX : HdW UW 0 11 s ⟨403, 0, 16777217, 0⟩ (y qSx) := by
    have h := hH 76 (by rw [tK16_len]; decide); rw [q76] at h; exact h
  have hY : HdW UW 0 11 s ⟨392, 0, 16777217, 0⟩ (y qSy) := by
    have h := hH 72 (by rw [tK16_len]; decide); rw [q72] at h; exact h
  have hFs' : HdW UW 0 11 s ⟨293, 0, 16777217, 0⟩ S := by
    have h := hH 68 (by rw [tK16_len]; decide); rw [q68] at h; rw [← hFs]; exact h
  have hFc' : HdW UW 0 11 s ⟨315, 0, 16777217, 0⟩ (S * S * S) := by
    have h := hH 64 (by rw [tK16_len]; decide); rw [q64] at h; rw [← hFc]; exact h
  -- the chain
  have hF : P521Duo.Fx s (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) :=
    ⟨dctx_of hT.scr hT.r10 hT.cs (by decide), tab_of hH, hCs 1 (by decide), fun c hc => by rw [hD c hc]; exact (col_ent hE B c).1⟩
  have hE' : ∀ c < 87, TEnt (C := Cv) S (P521Duo.exV s (fun i => y (tXq.getD i 0)) (c + 1))
      (P521Duo.enV s (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) c) (zmul (col (eB B) c) P) := fun c hc => by
    have := (col_ent hE B c).2
    rw [← hD c hc] at this
    unfold P521Duo.exV P521Duo.enV
    rw [P521Duo.bt_succ, ite_eq_left hc]
    exact this
  have hQ : P521Duo.QS (P521Duo.exV s (fun i => y (tXq.getD i 0)))
      (P521Duo.enV s (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)))
      (QK S P (eB B) (P521Duo.exV s (fun i => y (tXq.getD i 0)))
        (P521Duo.enV s (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)))) :=
    fun D hD v w hq ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hW, hX⟩ hK =>
      qstep_pts hL hO h2 hP hP0 (sgnOk_eB B) (by decide +kernel) (by decide +kernel) hK hS hE' hD (hq hK) hp hW hX
  have h0 : QK S P (eB B) (P521Duo.exV s (fun i => y (tXq.getD i 0)))
      (P521Duo.enV s (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0))) 0
      (P521Duo.v0 (P521Duo.exV s (fun i => y (tXq.getD i 0)) 87) (y qSx) (y qSy)) := fun _ => by
    exact qc_start (C := Cv) hSc (by rw [P521Duo.enV, ite_eq_right (by decide)]; rfl)
  refine WP.seq (WP.mono_syms (P521Duo.chainCode_ok hF hX hY hQ h0) fun w ⟨CW, v, QW, HW⟩ yw => ?_)
  have dd : w.gpr .rdi = s.gpr .rdi := CW.gpr .rdi rfl
  have dw : w.gpr .rdi = base := dd.trans hT.scr.rdi
  have Uw : Unch base P521Duo.zG s.mem w.mem := by rw [← hT.scr.rdi]; exact CW.mem
  have Tw : St base T w := hT.step dd (CW.gpr .r10 rfl) CW.rd CW.wr yw Uw (by decide)
  have kw : KOk kFix w := fun k m e => by
    have h6 : k ≠ .k6 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at e
    have h7 : k ≠ .k7 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at e
    rw [CW.kreg k h6 h7]; exact hk k m e
  have Kw : ∀ e, OutZ P521Duo.zG e → ∀ {x : Fin p}, HdW UW 0 11 s e x → HdW UW 0 11 w e x := fun e he x H =>
    hdW_unch dd CW.mem he H
  -- the end
  have HF : HoldsW UW 0 11 w fK0 (fIn v (P521Duo.enV s (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) 0) S) := by
    intro i hi
    rw [fK0_len] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact HW.X
    · exact HW.e
    · exact HW.z
    · exact HW.K
    · exact HW.u
    · exact HW.n
    · exact Kw _ (by decide) (hCs 0 (by decide))
    · exact Kw _ (by decide) (hCs 1 (by decide))
    · exact Kw _ (by decide) (hCs 2 (by decide))
    · exact Kw _ (by decide) (hCs 3 (by decide))
    · exact Kw _ (by decide) hFs'
    · exact Kw _ (by decide) hFc'
  refine WP.seq (WP.mono_syms (fin_wp _
    (Ctx.zs (P := parF) (zs := zF) (by decide) (by decide) Tw.ctx) kw HF)
    fun r ⟨Vv, _, kv, Hv⟩ yv => ?_)
  generalize hI : fIn v (P521Duo.enV s (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) 0) S = I at Hv
  have Uv : Unch base zF w.mem r.mem := by rw [← dw]; exact Vv.mem
  have Tv : St base T r := Tw.step Vv.rdi (Vv.gpr .r10 rfl) Vv.rd Vv.wr yv Uv (by decide)
  have Hv4 : ∀ l < 4, HdW UW 0 11 r ⟨0, l, 16777217, 0⟩ (envO I fO (16 + l)) := fun l hl => by
    have h := Hv l (by simp only [fK1, List.length_cons, List.length_nil]; omega)
    rw [fK1_eq l hl] at h; beta_reduce at h; rw [fS1_eq _ l hl] at h
    exact h
  -- the constants of `toW`, and their address
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (WP.vC (by decide) (VG.Proof.Weierstrass.X86_64.setConst_ok Tv.scr (n := 34) (o := 2440) (x := VG.Impl.Fe48.X86_64.P521.knum) (by decide)
    (by decide +kernel))) fun a ⟨⟨a1, ka, Oa⟩, va⟩ => ?_
  refine WP.mono (WP.vC (by decide) (r10_ok a)) fun u ⟨⟨⟨u10, um⟩, ku⟩, vu⟩ => ?_
  have Ua : Unch base [(2440, 272)] r.mem u.mem := by rw [um]; exact Oa.unch
  have da : a.gpr .rdi = base := (ka.gpr .rdi (by decide)).trans Tv.scr.rdi
  have du : u.gpr .rdi = base := (ku.gpr .rdi (by decide)).trans da
  have su : Scr u base 8192 := ⟨du, by rw [ku.wr, ka.wr]; exact Tv.s8.wr, Tv.s8.nowrap⟩
  have kk : P521.KOk base u.mem := kat_of (by rw [um]; exact a1)
  have U3 : Unch base (P521Duo.zG ++ zF ++ [(2440, 272)]) s.mem u.mem := (Uw.trans Uv).trans Ua
  have hMu : Mont.ModOkW M 8192 p u.mem base := hM.unch U3 (by rw [h.n, h.mo]; decide) Tv.s8.nowrap
  have Hu : ∀ l < 4, HdW UW 0 11 u ⟨0, l, 16777217, 0⟩ (envO I fO (16 + l)) := fun l hl =>
    hdW_veq ⟨vu.1.trans va.1, vu.2.1.trans va.2.1, vu.2.2.trans va.2.2⟩ (Hv4 l hl)
  -- the result
  rw [htI]
  refine WP.mono (toW_ok h su hMu (ctx_ok su (by rw [u10, da]) kk) (by decide) (hold4 Hu))
    fun s' ⟨F', M', L', ex, ey, ez⟩ => ?_
  have Fu : Fr s u := (((⟨fun r hr => CW.gpr r (kp_of hr), CW.rd, CW.wr⟩ : Fr s w).trans
    (Fr.of_vs Vv)).trans (Fr.of_keep ka (by decide))).trans (Fr.of_keep ku (by decide))
  refine ⟨(Fu.keep.mono (by decide)).trans F'.keep, (U3.trans F'.unch).cover (by decide), M', L', fun hK => ?_⟩
  subst hI
  obtain ⟨xR, yR, hR, hZ, hX, hY⟩ := fin_pts (I := fIn v _ S) hL h2 hS (QW hK) rfl rfl rfl rfl
  unfold RepR
  rw [hR]
  exact rep2 hL h2 hZ ex ey ez hX hY

end Back

/-! ## The front: the point, the scalar, the digits, the constants, the plane and the table -/

section Front
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P521 (MP tm Cv)
open VG.Proof.Fe48.X86_64.P384Plane (PS entPS psV)

theorem lim_le : ∀ j < 11, 2 ^ VG.Impl.Fe48.X86_64.P521.w j ≤ 16777216 * UW j := by decide

/-- A limb of the point's coordinates, as an element. -/
theorem hdW_of_lim {t : State} {N l : Nat} (hb : numL (fun i => (P521.lim N i : Int)) 11 = N)
    (ti : ∀ j < 11, pl 0 t (136 + j) l = (P521.lim N j : Int)) :
    HdW UW 0 11 t ⟨136, l, 16777216, 0⟩ (Fin.ofNat p N) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (136 + j) l ∧ pl 0 t (136 + j) l ≤ _
    have hlt : P521.lim N j < 16777216 * UW j :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (lim_le j hj)
    rw [ti j hj]
    constructor
    · have : (0 : Int) ≤ (P521.lim N j : Int) := Int.natCast_nonneg _
      simp only [Int.zero_mul, Int.neg_zero]; exact this
    · have : ((P521.lim N j : Nat) : Int) ≤ ((16777216 * UW j : Nat) : Int) := Int.ofNat_le.2 (Nat.le_of_lt hlt)
      push_cast at this
      exact this
  · have e : numL (fun j => pl 0 t (136 + j) l) 11 = ((N : Nat) : Int) := by
      rw [← hb]
      exact sumL_congr fun j hj => ti j (List.mem_range.1 hj)
    show ofI p (numL (fun j => pl 0 t (136 + j) l) 11) = _
    rw [e, ofI_natCast]

theorem di_unch {W : Nat} {base : Addr} {s₀ s : State} {c : Nat} (h : DI W base s₀ s c) :
    Unch base [(MK, c)] s₀.mem s.mem := fun x hx => by
  have hx := hx _ (List.mem_singleton_self _)
  have e : base + BitVec.ofNat 64 (Mont.ofs base x) = x := by
    simp only [Mont.ofs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact h.unch _ (BitVec.isLt _) (by dsimp only at hx; omega)

/-- The point is `(X, Y)`. -/
theorem xy_of_invJ {C : Curve} {X Y : Fe C} {P : Point C} (hP0 : P ≠ .infinity) (h : InvJ C X Y 1 P) :
    ptX P = X ∧ ptY P = Y := by
  rcases h with ⟨h, -⟩ | h
  · exact absurd h hP0
  · cases P with
    | infinity => exact absurd rfl hP0
    | affine x y =>
      obtain ⟨-, hx, hy⟩ := h
      simp only [Lean.Grind.Semiring.mul_one] at hx hy
      exact ⟨hx.symm, hy.symm⟩

theorem v5_eq : V5 * 154742504910672534362390528 = ((2 ^ (87 * 6) : Nat) : Int) := by unfold V5; decide +kernel

theorem combC_eq : combC = 2 ^ (87 * 6) - 1 - 309485009821345068724781056 := by decide +kernel

theorem n_lt : Cv.n < 2 ^ (87 * 6) := by decide +kernel

theorem scalG {A B c k : Nat} (hc : c = A - 1 - B) (hA : B + 1 ≤ A) (hB : B % 2 = 0)
    (hA2 : A % 2 = 0) (hk1 : k % 2 = 1) (hk : k < A) :
    (k + c) / 2 < A ∧ 2 * (((k + c) / 2 : Nat) : Int) + 1 - ((A : Int) - (B : Int)) = k := by
  subst hc
  omega

/-- The digits' scalar: the comb's multiple is `k` itself. -/
theorem scal {k : Nat} (hk1 : k % 2 = 1) (hk2 : k < Cv.n) :
    (k + combC) / 2 < 2 ^ (87 * 6) ∧
      2 * (((k + combC) / 2 : Nat) : Int) + 1 - (V5 * 154742504910672534362390528 - 309485009821345068724781056) = k := by
  rw [v5_eq]
  have := scalG (B := 309485009821345068724781056) combC_eq (by decide +kernel) (by decide) (by decide +kernel) hk1
    (Nat.lt_trans hk2 n_lt)
  exact this

/-- The static's address in `r10`. -/
theorem pre6_ok (s : State) : WP isa (.block [.leaSym .r10 constsName]) s fun t =>
    (t.gpr .r10 = s.syms constsName ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  xrun []
  all_goals rfl

theorem eK_eq : ∀ i < 8, eK.getD i .zero = if i < 4 then ⟨136, i, 16777216, 0⟩ else cE (i - 4) := by decide

theorem eK_len : eK.length = 8 := by decide

theorem dbK_eq : ∀ i < 6, dbK.getD i .zero = if i < 4 then eK1.getD i .zero else ⟨271, i - 2, 1, 0⟩ := by
  decide

theorem dbK_len : dbK.length = 6 := by decide

theorem eK1_len : eK1.length = 4 := by decide

theorem tK0_eq : ∀ i < 32, tK0.getD i .zero = if i < 24 then (svPre 6).getD i .zero else if i < 28 then dbK.getD (i - 24) .zero
    else cE (i - 28) := by decide

theorem tK0_len : tK0.length = 32 := by decide

theorem svPre_len : (svPre 6).length = 24 := by decide

theorem out_cE : ∀ k < 4, OutZ (zE ++ [(7648, 352)] ++ zS) (cE k) := by decide

theorem out_eK1 : ∀ i < 4, OutZ [(7648, 352)] (eK1.getD i .zero) := by decide

/-- The plane's state of `2^n P`. -/
theorem pt_at {C : Curve} (hC : Law C) (ha : AM3 C) {P : Point C} (hG : Gen P) (n : Nat) :
    ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (psV ((entPS (ptX P) (ptY P)).dbls n) 0) (psV ((entPS (ptX P) (ptY P)).dbls n) 1)
      (psV ((entPS (ptX P) (ptY P)).dbls n) 2) (psV ((entPS (ptX P) (ptY P)).dbls n) 3) k ∧
      zmul ((2 ^ n : Nat) : Int) P = .affine c.x0 c.y0 := by
  obtain ⟨k, hk⟩ := P384EcdhWin.plane_part hC ha hG n
  refine ⟨chainAt P n, k, hG.chainOk hC _, hk, ?_⟩
  rw [zmul_natCast]
  have h := hG.aff n 1 (by decide) (by decide)
  rw [Nat.mul_one] at h
  exact h

theorem svN_pow : ∀ j < 6, (((2 ^ svN.getD j 0 : Nat)) : Int) = [1, 2, V1, V2, V3, V4].getD j 0 := by
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem v5_pow : (((2 ^ 435 : Nat)) : Int) = V5 := by unfold V5; decide +kernel

/-- The table's inputs. -/
def tIn {m : Nat} [NeZero m] (S : PS m) (c : Fin m) (i : Nat) : Fin m :=
  if i < 24 then svVal S i else if i < 28 then psV (S.dbls 435) (i - 24) else [0, 0, 0, c].getD (i - 28) 0

theorem i24 {m : Nat} [inst : NeZero m] (hm : Spec.P521.p = m) (S : PS m) : (24 : Fin m) * tIn S (Fin.ofNat m inv24) 31 = 1 := by
  show (24 : Fin m) * Fin.ofNat m inv24 = 1
  clear S
  subst hm
  refine Fin.ext ?_
  show (24 % Spec.P521.p * (inv24 % Spec.P521.p)) % Spec.P521.p = 1 % Spec.P521.p
  clear inst
  decide +kernel

/-- The places the entry, the plane and the table write. -/
def zP : List (Nat × Nat) := zE ++ [(7648, 352)] ++ zS ++ zT

theorem zP_mk : ∀ w ∈ zP, MK + 87 ≤ w.1 ∨ w.1 + w.2 ≤ MK := by decide

theorem out_cE' : ∀ k < 4, OutZ zP (cE k) := by decide

/-- From the point's and the constants' lanes to the result. -/
theorem back6_ok {M : Impl.Mont.Mod} (h : MP M) (htI : (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll = (VG.Impl.Fe48.X86_64.P521.toW M).inline)
    {base T : Addr} {s : State} {P : Point Cv} {B : Nat → Bool}
    (hL : Law Cv) (hO : PrimeOrder Cv) (hA : AM3 Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (hT : St base T s) (hM : Mont.ModOkW M 8192 p s.mem base) (hk : KOk kFix s)
    (hD : ∀ c < 87, dg s c = dgv B c)
    (hX : ∀ l < 4, HdW UW 0 11 s ⟨136, l, 16777216, 0⟩ ([ptX P, ptY P, 0, 1].getD l 0))
    (hCs : ∀ k < 4, HdW UW 0 11 s (cE k) ([0, 0, 0, Fin.ofNat p inv24].getD k 0)) :
    WP isa (.seq (steps entSteps).inlineAll (.seq (.seq (.block setPS) planeR.inlineAll) (.seq (steps tblSteps).inlineAll
      (.seq chain.inlineAll (.seq (steps finSteps).inlineAll
      (.seq (.block (VG.Impl.Weierstrass.X86_64.setConst 34 VG.Impl.Fe48.X86_64.P521.KB VG.Impl.Fe48.X86_64.P521.knum ++
        ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 VG.Impl.Fe48.X86_64.P521.KB))] : List Instr)))
      (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll)))))) s fun s' =>
      KeepRegs (VG.Proof.Weierstrass.X86_64.invClob 9) s s' ∧ Unch base (zP ++ zB) s.mem s'.mem ∧
      Mont.ModOkW M 8192 p s'.mem base ∧
      (∀ x ∈ [1072, 1144, 1216], Mont.wordsVal s'.mem base x 9 < p) ∧
      (¬ (Cv.n : Int) ∣ acc (eB B) 87 → RepR base s'.mem (acc (eB B) 87) P) := by
  have hn := hT.scr.nowrap
  -- the entry
  have HE : HoldsW UW 0 11 s eK (eV (ptX P) (ptY P) (Fin.ofNat p inv24)) := by
    intro i hi
    rw [eK_len] at hi
    rw [eK_eq i hi]
    by_cases h4 : i < 4
    · simp only [h4, ↓reduceIte]
      have := hX i h4
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact this
    · simp only [h4, ↓reduceIte]
      have := hCs (i - 4) (by omega)
      rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl <;> exact this
  refine WP.seq (WP.mono_syms (entC_ok (Ctx.zs (P := parF) (zs := zE) (by decide) (by decide) hT.ctx) hk HE)
    fun s₁ ⟨V₁, _, k₁, H₁⟩ y₁ => ?_)
  have U₁ : Unch base zE s.mem s₁.mem := by rw [← hT.scr.rdi]; exact V₁.mem
  have T₁ : St base T s₁ := hT.step V₁.rdi (V₁.gpr .r10 rfl) V₁.rd V₁.wr y₁ U₁ (by decide)
  -- the plane's constants
  refine WP.seq (WP.seq (WP.mono_syms (P384EcdhWin.WP.kregC (by decide) (setPS_ok T₁.scr))
    fun s₂ ⟨⟨H₂, K₂, U₂⟩, e₂⟩ y₂ => ?_))
  have T₂ : St base T s₂ := T₁.step (K₂.gpr .rdi (by decide)) (K₂.gpr .r10 (by decide)) K₂.rd K₂.wr y₂ U₂ (by decide)
  have kk₂ : KOk kFix s₂ := fun k m e => by rw [e₂]; exact k₁ k m e
  have HD : HoldsW UW 0 11 s₂ dbK (psW (entPS (ptX P) (ptY P))) := by
    intro i hi
    rw [dbK_len] at hi
    rw [dbK_eq i hi]
    by_cases h4 : i < 4
    · simp only [psW, h4, ↓reduceIte]
      exact hdW_unch (T₂.scr.rdi.trans T₁.scr.rdi.symm) (by rw [T₁.scr.rdi]; exact U₂) (out_eK1 i h4)
        (H₁ i (by rw [eK1_len]; exact h4))
    · simp only [psW, h4, ↓reduceIte]
      have := H₂ (i - 2) (by omega)
      rcases (by omega : i = 4 ∨ i = 5) with rfl | rfl <;> exact this
  -- the plane
  refine WP.mono_syms (planeR_ok (Ctx.zs (P := parF) (zs := zS) (by decide) (by decide) T₂.ctx) (dctx_of T₂.scr T₂.r10 T₂.cs (by decide)) kk₂ HD)
    fun s₃ ⟨F₃, H₃, P₃⟩ y₃ => ?_
  have U₃ : Unch base zS s₂.mem s₃.mem := by rw [← T₂.scr.rdi]; exact F₃.mem
  have T₃ : St base T s₃ := T₂.step (F₃.gpr .rdi rfl (by decide)) (F₃.gpr .r10 rfl (by decide)) F₃.rd F₃.wr y₃ U₃
    (by decide)
  have U13 : Unch base (zE ++ [(7648, 352)] ++ zS) s.mem s₃.mem := (U₁.trans U₂).trans U₃
  -- the table
  have HT : HoldsW UW 0 11 s₃ tK0 (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24)) := by
    intro i hi
    rw [tK0_len] at hi
    rw [tK0_eq i hi]
    unfold tIn
    by_cases h24 : i < 24
    · simp only [h24, ↓reduceIte]
      exact P₃ i (by rw [svPre_len]; exact h24)
    · by_cases h28 : i < 28
      · simp only [h24, h28, ↓reduceIte]
        have := H₃ (i - 24) (by rw [dbK_len]; omega)
        rwa [psW, ite_eq_left (by omega)] at this
      · simp only [h24, h28, ↓reduceIte]
        exact hdW_unch (T₃.scr.rdi.trans hT.scr.rdi.symm) (by rw [hT.scr.rdi]; exact U13) (out_cE (i - 28) (by omega))
          (hCs (i - 28) (by omega))
  refine WP.seq (WP.mono_syms (tbl_run (Ctx.zs (P := parF) (zs := zT) (by decide) (by decide) T₃.ctx) F₃.kk HT)
    fun s₄ ⟨V₄, _, k₄, H₄⟩ y₄ => ?_)
  have U₄ : Unch base zT s₃.mem s₄.mem := by rw [← T₃.scr.rdi]; exact V₄.mem
  have T₄ : St base T s₄ := T₃.step V₄.rdi (V₄.gpr .r10 rfl) V₄.rd V₄.wr y₄ U₄ (by decide)
  have UP : Unch base zP s.mem s₄.mem := U13.trans U₄
  have hD₄ : ∀ c < 87, dg s₄ c = dgv B c := fun c hc => by
    rw [dg_unch (T₄.scr.rdi.trans hT.scr.rdi.symm) (by rw [hT.scr.rdi]; exact UP) zP_mk hc, hD c hc]
  have hCs₄ : ∀ k < 4, HdW UW 0 11 s₄ (cE k) ([0, 0, 0, Fin.ofNat p inv24].getD k 0) := fun k hk =>
    hdW_unch (T₄.scr.rdi.trans hT.scr.rdi.symm) (by rw [hT.scr.rdi]; exact UP) (out_cE' k hk) (hCs k hk)
  have F₄ : Fr s s₄ := (((Fr.of_vs V₁).trans (Fr.of_keep K₂ (by decide))).trans
    (⟨fun r hr => F₃.gpr r (scr_of hr).1 (scr_of hr).2, F₃.rd, F₃.wr⟩ : Fr s₂ s₃)).trans (Fr.of_vs V₄)
  -- the table's points
  have hG := P384EcdhWin.gen_of hO hP hP0 (by decide +kernel) (by decide +kernel)
  have hSv : ∀ j < 6, ∃ (c : Chain Cv) (kk : Fe Cv), c.Ok ∧
      PlaneSt c (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) (4 * j))
        (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) (4 * j + 1))
        (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) (4 * j + 2))
        (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) (4 * j + 3)) kk ∧
      zmul ([1, 2, V1, V2, V3, V4].getD j 0) P = .affine c.x0 c.y0 := fun j hj => by
    rw [← svN_pow j hj]
    have e (i : Nat) (hi : i < 4) : tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) (4 * j + i) =
        psV ((entPS (ptX P) (ptY P)).dbls (svN.getD j 0)) i := by
      unfold tIn svVal
      simp only [show 4 * j + i < 24 by omega, ↓reduceIte]
      rw [show (4 * j + i) / 4 = j by omega, show (4 * j + i) % 4 = i by omega]
    rw [show 4 * j = 4 * j + 0 from rfl, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    exact pt_at hL hA hG _
  have hS6 : ∃ (c : Chain Cv) (kk : Fe Cv), c.Ok ∧
      PlaneSt c (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) 24) (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) 25)
        (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) 26) (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24) 27) kk ∧
      zmul V5 P = .affine c.x0 c.y0 := by
    rw [← v5_pow]
    exact pt_at hL hA hG 435
  obtain ⟨z, hz, hE, hSc, hFs, hFc⟩ := tbl_pts hL hO hP hP0 (by decide +kernel) hA
    (fun h => absurd (congrArg Fin.val h) (by decide +kernel)) (fun h => absurd (congrArg Fin.val h) (by decide +kernel))
    (tIn (entPS (ptX P) (ptY P)) (Fin.ofNat p inv24)) rfl rfl rfl
    (i24 curve_p _) (hSv 0 (by decide)) (hSv 1 (by decide)) (hSv 2 (by decide))
    (hSv 3 (by decide)) (hSv 4 (by decide)) (hSv 5 (by decide)) hS6
  -- the rest
  refine WP.mono (mid_ok h htI hL hO hP hP0 T₄ (hM.unch UP (by rw [h.n, h.mo]; decide) hT.s8.nowrap) k₄ hD₄ hCs₄ H₄ hz hE hSc hFs hFc)
    fun s' ⟨K', U', M', L', R'⟩ => ?_
  refine ⟨(F₄.keep.mono (by decide)).trans K', UP.trans U', M', L', ?_⟩
  generalize acc (eB B) 87 = K at R' ⊢
  exact R'

end Front

/-! ## The window -/

section Win
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P521 (MP tm Cv point_okL split01)
open VG.Proof.Fe48.X86_64.P384Plane (PS entPS psV)

theorem xyX_getD {m : Nat} {_ : NeZero m} (x y : Fin m) : ∀ l < 4, xyX x y l = [x, y, 0, 1].getD l 0
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, h => absurd h (by omega)

theorem dgv_lt (B : Nat → Bool) (c : Nat) : dgv B c < 64 := (dg_ent _ _ _ _ _ _).1

/-- The places the window writes before the entry. -/
def zFr : List (Nat × Nat) := [(1848, 144)] ++ P521.pW ++ [(4640, 80), (4384, 87), (3680, 352)]

/-- The places the window writes. -/
def zW : List (Nat × Nat) := zFr ++ (zP ++ zB)

theorem kL_inv : ∀ r ∈ kL, r ∈ VG.Proof.Weierstrass.X86_64.invClob 9 := by decide

theorem out_pt : ∀ l < 4, OutZ ([(4640, 80), (4384, 87), (3680, 352)]) ⟨136, l, 16777216, 0⟩ := by decide

theorem sum_lt {w c A B : Nat} (hw : w < A) (hc : c + A ≤ B) : w + c < B := by omega

/-- The six-base comb: `k P` for an odd `k < n`, from the point at `PX`, `PY` and the scalar at `KS`. -/
theorem combWin_ok {M : Impl.Mont.Mod} (h : MP M)
    (hpI : (VG.Impl.Fe48.X86_64.P521.point M).inlineAll = (VG.Impl.Fe48.X86_64.P521.point M).inline)
    (htI : (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll = (VG.Impl.Fe48.X86_64.P521.toW M).inline)
    {base T : Addr} {s : State} {P : Point Cv} {k : Nat}
    (hL : Law Cv) (hO : PrimeOrder Cv) (hA : AM3 Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (hs : Scr s base 16384) (hs8 : Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW M 8192 p s.mem base)
    (hx : Mont.wordsVal s.mem base 2800 9 < p) (hy : Mont.wordsVal s.mem base 3160 9 < p)
    (hj : InvJ Cv (tm base s.mem 2800) (tm base s.mem 3160) 1 P) (hk : Mont.wordsVal s.mem base 2296 9 = k) :
    WP isa (combWin M).inlineAll s fun s' =>
      KeepRegs (VG.Proof.Weierstrass.X86_64.invClob 9) s s' ∧ Unch base zW s.mem s'.mem ∧
      Mont.ModOkW M 8192 p s'.mem base ∧
      (∀ x ∈ [1072, 1144, 1216], Mont.wordsVal s'.mem base x 9 < p) ∧
      (k % 2 = 1 ∧ k < Cv.n → RepR base s'.mem k P) := by
  have hn := hs.nowrap
  show WP isa (.seq (.block (VG.Impl.Weierstrass.X86_64.setConst 18 VG.Impl.Fe48.X86_64.P521.S3 _))
    (.seq (VG.Impl.Fe48.X86_64.P521.point M).inlineAll
    (.seq (.block (VG.Impl.Weierstrass.X86_64.WinCfg.addConst 9 VG.Impl.Fe48.X86_64.P521.KS U0 combC)) (.seq digits
    (.seq (.block ([.leaSym .r10 constsName] ++ VG.Impl.Fe48.X86_64.LanesK.kInit ++ setC))
    (.seq (steps entSteps).inlineAll (.seq (.seq (.block setPS) planeR.inlineAll) (.seq (steps tblSteps).inlineAll
      (.seq chain.inlineAll (.seq (steps finSteps).inlineAll
      (.seq (.block (VG.Impl.Weierstrass.X86_64.setConst 34 VG.Impl.Fe48.X86_64.P521.KB VG.Impl.Fe48.X86_64.P521.knum ++
        [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 VG.Impl.Fe48.X86_64.P521.KB))]))
      (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll))))))))))) s _
  -- the point's 0 and 1
  refine WP.seq (WP.mono_syms (VG.Proof.Weierstrass.X86_64.setConst_ok hs (n := 18) (o := 1848) (by decide)
    (by decide +kernel)) fun a ⟨a1, ka, Oa⟩ ya => ?_)
  have sp := VG.Proof.Weierstrass.wordsVal_split a.mem base 1848 9 9
  have l1 := Mont.wordsVal_lt a.mem base 1848 9
  have l2 := Mont.wordsVal_lt a.mem base (1848 + 8 * 9) 9
  rw [show 9 + 9 = 18 from rfl, a1, show 576 = 64 * 9 from rfl] at sp
  have b3 : Mont.wordsVal a.mem base 1848 9 = 0 := (split01 l1 l2 sp).1
  have b4 : Mont.wordsVal a.mem base 1920 9 = 1 := (split01 l1 l2 sp).2
  have Ua : Unch base [(1848, 144)] s.mem a.mem := Oa.unch
  have ha : Scr a base 16384 := hs.of_keepRegs ka (by decide)
  have ha8 : Scr a base 8192 := hs8.of_keepRegs ka (by decide)
  have ea (o : Nat) (h1 : 1992 ≤ o) (h2 : o + 72 ≤ 16384) : Mont.wordsVal a.mem base o 9 = Mont.wordsVal s.mem base o 9 :=
    Ua.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  have tx : tm base a.mem 2800 = tm base s.mem 2800 := by unfold tm; rw [ea 2800 (by decide) (by decide)]
  have ty : tm base a.mem 3160 = tm base s.mem 3160 := by unfold tm; rw [ea 3160 (by decide) (by decide)]
  -- the point
  rw [hpI]
  refine WP.seq (WP.mono_syms (point_okL h ha8 (hM.unch Ua (by rw [h.n, h.mo]; decide) hs8.nowrap)
    (by rw [ea 2800 (by decide) (by decide)]; exact hx) (by rw [ea 3160 (by decide) (by decide)]; exact hy) b3 b4)
    fun b ⟨Fb, Mb, _, _, Lb⟩ yb => ?_)
  have hb : Scr b base 16384 := ⟨Fb.scr.rdi, by rw [Fb.keep.wr, ka.wr]; exact hs.wr, hn⟩
  -- the scalar
  have kb : Mont.wordsVal b.mem base 2296 9 = k := by
    rw [Fb.unch.wordsVal (by decide) (by omega), ea 2296 (by decide) (by decide), hk]
  refine WP.seq (WP.mono_syms (VG.Proof.Weierstrass.X86_64.addConst_ok hb (n := 9) (src := 2296) (dst := 4640) (c := combC) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (sum_lt (Mont.wordsVal_lt _ _ _ _) (by decide +kernel)))
    fun c ⟨c1, kc, Oc⟩ yc => ?_)
  have hc : Scr c base 16384 := hb.of_keepRegs kc (by decide)
  rw [kb] at c1
  -- the digits
  refine WP.seq (WP.mono_syms (digits_ok hc) fun d D yd => ?_)
  have Ud : Unch base [(4384, 87)] c.mem d.mem := di_unch D
  have W : Mont.wordsVal c.mem base U0 10 = k + combC := c1
  rw [W] at D
  have hd : Scr d base 16384 := D.scr
  -- the set-up
  simp only [List.append_assoc]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (pre6_ok d) fun e ⟨⟨e10, em⟩, ke⟩ ye => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (P384EcdhWin.kInit_ok e) fun f ⟨lf, gf, kkf⟩ yf => ?_
  have kf := P384EcdhWin.keepRegs_lt lf gf
  have he : Scr e base 16384 := hd.of_keepRegs ke (by decide)
  have hf : Scr f base 16384 := he.of_keepRegs kf (by decide)
  have mf : f.mem = e.mem := by obtain ⟨_, _, _, _, _, _, rfl, _⟩ := lf; rfl
  refine WP.mono_syms (P384EcdhWin.WP.kregC (by decide) (setC_ok hf)) fun t ⟨⟨Ht, Kt, Ut⟩, et⟩ yt => ?_
  have kkt : KOk kFix t := fun k m e => by rw [et]; exact kkf k m e
  have Ut' : Unch base [(3680, 352)] d.mem t.mem := by rw [mf, em] at Ut; exact Ut
  -- the state before the entry
  have yS : t.syms = s.syms := by rw [yt, yf, ye, yd, yc, yb, ya]
  have UF : Unch base zFr s.mem t.mem := by
    have U1 := (((Ua.trans Fb.unch).trans Oc.unch).trans Ud)
    exact (U1.trans Ut').cover (by decide)
  have Fst : Fr b t := (((Fr.of_keep kc (by decide)).trans ⟨fun r hr => D.keep.1 r (by revert hr; cases r <;> decide),
    D.keep.2.1, D.keep.2.2⟩).trans ((Fr.of_keep ke (by decide)).trans (Fr.of_keep kf (by decide)))).trans
    (Fr.of_keep Kt (by decide))
  have K0 : KeepRegs (VG.Proof.Weierstrass.X86_64.invClob 9) s t :=
    ((ka.mono (by decide)).trans Fb.keep).trans (Fst.keep.mono kL_inv)
  have Tt : St base T t := ⟨⟨(Kt.gpr .rdi (by decide)).trans hf.rdi, by rw [Kt.wr]; exact hf.wr, hn⟩,
    ⟨(Kt.gpr .rdi (by decide)).trans hf.rdi, by rw [K0.wr]; exact hs8.wr, hs8.nowrap⟩,
    hC.unch yS (by rw [K0.rd, K0.wr]) UF (by decide),
    by rw [Kt.gpr .r10 (by decide), gf .r10 (by decide), e10, yd, yc, yb, ya, hC.sym]⟩
  have hMt : Mont.ModOkW M 8192 p t.mem base := by
    have U2 : Unch base [(4640, 80), (4384, 87), (3680, 352)] b.mem t.mem := by
      have := (Oc.unch.trans Ud)
      exact (this.trans Ut').cover (by decide)
    exact Mb.unch U2 (by rw [h.n, h.mo]; decide) hs8.nowrap
  -- the digits, the point's lanes and the constants at the entry
  have hD : ∀ c < 87, dg t c = dgv (fun i => (k + combC).testBit (i + 1)) c := fun c hc => by
    have e1 : dg t c = dg d c := by
      unfold dg
      rw [Tt.scr.rdi, hd.rdi]
      exact congrArg BitVec.toNat <| Ut'.byte (d := MK + c) (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; simp only [MK]; omega)
        (by simp only [MK]; omega)
    rw [e1]
    unfold dg
    rw [hd.rdi, D.done c hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := dgv_lt (fun i => (k + combC).testBit (i + 1)) c; omega)]
  obtain ⟨ex, ey⟩ := xy_of_invJ hP0 hj
  have hX : ∀ l < 4, HdW UW 0 11 t ⟨136, l, 16777216, 0⟩ ([ptX P, ptY P, 0, 1].getD l 0) := fun l hl => by
    obtain ⟨N, hN, eN, hN'⟩ := Lb l hl
    have H := hdW_of_lim (t := b) (l := l) (P521.lim_sum hN) hN'
    rw [eN, tx, ty, xyX_getD _ _ l hl] at H
    obtain ⟨px, py, rfl⟩ : ∃ px py, P = .affine px py := ⟨_, _, aff_of_ne hP0⟩
    have ex' : px = tm base s.mem 2800 := ex
    have ey' : py = tm base s.mem 3160 := ey
    subst ex' ey'
    have U2 : Unch base [(4640, 80), (4384, 87), (3680, 352)] b.mem t.mem := by
      have := (Oc.unch.trans Ud)
      exact (this.trans Ut').cover (by decide)
    exact hdW_unch (Tt.scr.rdi.trans hb.rdi.symm) (by rw [hb.rdi]; exact U2) (out_pt l hl) H
  -- the rest
  generalize hB : (fun i => (k + combC).testBit (i + 1)) = B at hD
  refine WP.mono (back6_ok h htI hL hO hA hP hP0 Tt hMt kkt hD hX Ht) fun s' ⟨K', U', M', L', R'⟩ => ?_
  refine ⟨K0.trans K', UF.trans U', M', L', fun ⟨hk1, hk2⟩ => ?_⟩
  obtain ⟨hu, he⟩ := scal hk1 hk2
  have hacc := acc_bits hu (B := B) fun i _ => by rw [← hB]; exact Nat.testBit_succ _ _
  rw [he] at hacc
  generalize acc (eB B) 87 = K at R' hacc
  subst hacc
  refine R' fun hd => ?_
  rw [Int.natCast_dvd_natCast] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

end Win

end VG.Proof.Fe48.X86_64.P521C6
