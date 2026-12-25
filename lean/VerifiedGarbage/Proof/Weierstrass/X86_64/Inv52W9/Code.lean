module

public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.InvToM
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Code
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52W9.Finish
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.AddrArith
import Mathlib.Data.Int.ModEq
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Lanes
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.X448.X86_64.Chain

/-!
# The P-521 IFMA inversion on x86-64: the whole code

The start as one step from `rdi` at the working space to the first pass's precondition, the
first pass's invariant, and the code from the start through the passes to the finish.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52W9

open VG VG.X86_64
open VG.Impl.Weierstrass.X86_64.Inv52 hiding FRAME MV SAV STG X code dl finish pass seed side1 side2 start updLimb
  updStart w xr
open VG.Impl.Weierstrass.X86_64.Inv52W9 (FRAME MV SAV STG xr start)
open VG.Proof.Weierstrass.X86_64.Inv52 (UIn PIn FrameOk sl sl_quad Sc1 Chain GKeep restM restM_wr qv_restM kreg_restM
  rotOkI LwRegs kmovw15 kmovw0 vs_add ex_eop wd mask52_toNat neg_word and_26 low_a low_b MASK52 VSet VSet.keep VSet.qv_other VSet.qv_hit
  Cnt LSlots pregs_rdi area cntInit_ok nextState)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Divstep52 (Regs Word)

/-- A chunk of the start keeps the registers outside `G`, the slots outside `W`, the vector registers
outside `V` and the masks outside `K`. -/
structure Fr (base : Addr) (Z : Nat) (G : List Reg) (W : Nat → Bool) (V : VReg → Bool) (K : KReg → Bool)
    (s t : State) : Prop where
  sk : SK base Z s t
  gk : GKeep G s t
  ks : ∀ o, o % 8 = 0 → o + 8 ≤ FRAME → W o = false → sl t.mem (s.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64
  kv : ∀ r k, V r = false → k < 4 → qv t r k = qv s r k
  kr : ∀ k, K k = false → t.kreg k = s.kreg k

theorem Fr.trans {base : Addr} {Z : Nat} {G G' : List Reg} {W W' : Nat → Bool} {V V' : VReg → Bool}
    {K K' : KReg → Bool} {s t u : State} (h : Fr base Z G W V K s t) (h' : Fr base Z G' W' V' K' t u) :
    Fr base Z (G ++ G') (fun o => W o || W' o) (fun r => V r || V' r) (fun k => K k || K' k) s u where
  sk := h.sk.trans h'.sk
  gk r hr := by
    rw [List.mem_append, not_or] at hr
    exact (h'.gk r hr.2).trans (h.gk r hr.1)
  ks o h8 ho hw := by
    rw [Bool.or_eq_false_iff] at hw
    rw [← h.sk.rdi, h'.ks o h8 ho hw.2, h.sk.rdi, h.ks o h8 ho hw.1]
  kv r k hv hk := by
    rw [Bool.or_eq_false_iff] at hv
    exact (h'.kv r k hv.2 hk).trans (h.kv r k hv.1 hk)
  kr k hk := by
    rw [Bool.or_eq_false_iff] at hk
    exact (h'.kr k hk.2).trans (h.kr k hk.1)

/-- A chunk that keeps everything but the registers `G` and the memory. -/
theorem Fr.ofRestM {base : Addr} {Z : Nat} {G : List Reg} {W : Nat → Bool} {s t : State} (hk : SK base Z s t)
    (hg : GKeep G s t) (hr : restM t = restM s)
    (hw : ∀ o, o % 8 = 0 → o + 8 ≤ FRAME → W o = false → sl t.mem (s.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64) :
    Fr base Z G W (fun _ => false) (fun _ => false) s t :=
  ⟨hk, hg, hw, fun r k _ _ => qv_restM hr r k, fun k _ => by rw [kreg_restM hr]⟩

theorem SK.ofRestM {base : Addr} {Z : Nat} {s t : State} (hg : t.gpr = s.gpr) (hr : restM t = restM s)
    (hw : Frame [areaW s] s.mem t.mem) : SK base Z s t :=
  ⟨by rw [hg], by rw [hg], congrArg (fun x => x.2.2.2.2.2.2.2.1) hr, restM_wr hr, hw⟩

/-! ## Each chunk as a frame -/

/-- The slots `hdrA` writes. -/
def wA (o : Nat) : Bool :=
  decide (o = K60 ∨ o = CNT ∨ o = BIASC ∨ o = SAV ∨ o = SAV + 8 ∨ o = SAV + 16 ∨ o = SAV + 24)

def vV (r : VReg) : Bool := decide (r = MASKV ∨ r = BIASV ∨ r = MINVV ∨ r = ZERO)

def wD (o : Nat) : Bool := decide (STG ≤ o ∧ o < STG + 32)

def wM (o : Nat) : Bool := decide (MV ≤ o ∧ o < MV + 352)

def wL (l o : Nat) : Bool := (List.range 11).any fun j => decide (o = STG + 32 * j + 8 * l)

def vE (r : VReg) : Bool := (List.range 11).any fun j => decide (r = xr j)

def wC (o : Nat) : Bool := decide (ND ≤ o ∧ o < NC + 32)

def wW (o : Nat) : Bool := decide (o = FH ∨ o = G0 ∨ o = GH)

theorem wL_iff {l o : Nat} (h : wL l o = false) : ∀ j, j < 11 → o ≠ STG + 32 * j + 8 * l := by
  intro j hj e
  simp only [wL, List.any_eq_false, List.mem_range, decide_eq_true_eq] at h
  exact h j hj e

theorem vE_iff {r : VReg} (h : vE r = false) : ∀ j, j < 11 → r ≠ xr j := by
  intro j hj e
  simp only [vE, List.any_eq_false, List.mem_range, decide_eq_true_eq] at h
  exact h j hj e

theorem frD {base : Addr} {Z : Nat} {s t : State} (hg : t.gpr = s.gpr) (hd : t.rd = s.rd) (hw : t.wr = s.wr)
    (hk : t.kreg = s.kreg) (hws : Frame [areaW s] s.mem t.mem)
    (hsl : ∀ o, o % 8 = 0 → o + 8 ≤ FRAME → (o + 8 ≤ STG ∨ STG + 32 ≤ o) →
      sl t.mem (s.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64)
    (hv : ∀ r k, r ≠ DEV → k < 4 → qv t r k = qv s r k) :
    Fr base Z [] wD (fun r => decide (r = DEV)) (fun _ => false) s t where
  sk := ⟨by rw [hg], by rw [hg], hd, hw, hws⟩
  gk r _ := by rw [hg]
  ks o h8 ho hW := hsl o h8 ho (by
    simp only [wD, decide_eq_false_iff_not, not_and, Nat.not_lt] at hW
    simp only [STG] at hW ⊢; omega)
  kv r k hr hk := hv r k (of_decide_eq_false hr) hk
  kr k _ := by rw [hk]

/-- Slots `b + 32 j + c` that no chunk of a frame writes. -/
theorem Fr.ksJ {base : Addr} {Z : Nat} {G : List Reg} {W : Nat → Bool} {V : VReg → Bool} {K : KReg → Bool}
    {s t : State} (h : Fr base Z G W V K s t) {b c n : Nat}
    (hW : ∀ j, j < n → (b + 32 * j + c) % 8 = 0 ∧ b + 32 * j + c + 8 ≤ FRAME ∧ W (b + 32 * j + c) = false) :
    ∀ j, j < n → sl t.mem (s.gpr .rdi) (b + 32 * j + c) 64 = sl s.mem (s.gpr .rdi) (b + 32 * j + c) 64 :=
  fun j hj => h.ks _ (hW j hj).1 (hW j hj).2.1 (hW j hj).2.2

/-- The modulus's slots `MV + 32 j + 8 k`, which no chunk of a frame writes. -/
theorem Fr.ksM {base : Addr} {Z : Nat} {G : List Reg} {W : Nat → Bool} {V : VReg → Bool} {K : KReg → Bool}
    {s t : State} (h : Fr base Z G W V K s t)
    (hW : ∀ j, j < 11 → ∀ k, k < 4 → W (MV + 32 * j + 8 * k) = false) :
    ∀ j k, j < 11 → k < 4 →
      sl t.mem (s.gpr .rdi) (MV + 32 * j + 8 * k) 64 = sl s.mem (s.gpr .rdi) (MV + 32 * j + 8 * k) 64 :=
  fun j k hj hk => h.ks _ (by simp only [MV]; omega) (by simp only [MV, FRAME]; omega) (hW j hj k hk)

theorem dj9_of {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {b : Nat} (hb : b + 72 ≤ Z)
    (h : b + 72 ≤ C.fb ∨ C.fb + FRAME ≤ b) : Dj9 (s.gpr .rdi) base b :=
  fun i hi => dj_of hs (by omega) (by omega)

/-! ## The first pass's words -/

/-- The lanes' limbs at the start: `m`, `x`, `0`, `st`. -/
def laneW (C : Cfg) (m : Mem) (base : Addr) (k j : Nat) : BitVec 64 :=
  if k = 0 then limbV (Wb m base C.mo) j else if k = 1 then limbV (Wb m base C.x) j
  else if k = 2 then 0 else limbV (Wb m base C.st) j

/-- The top limb biased by `2^51`. -/
def bl (j : Nat) (v : BitVec 64) : BitVec 64 := if j = 10 then v + 0x8000000000000 else v

/-- The first update: the lanes `m`, `x`, `0`, `st` by `-2^52`. -/
def U0 (C : Cfg) (m : Mem) (base : Addr) : UIn where
  x j k := bl j (laneW C m base k j)
  m j _ := limbV (Wm C m base) j
  nd _ := -0x10000000000000
  nc _ := 0
  b1 _ := true
  b2 _ := false
  minv _ := wd m base C.minv &&& MASK52
  dev k := if k < 2 then 0 else BitVec.allOnes 64
  bias _ := 0x8000000000000

/-- The first pass's words, from the low words of `-m` and `-x`. -/
def P0 (C : Cfg) (m : Mem) (base : Addr) : PIn :=
  ⟨U0 C m base, (0 - wd m base C.mo) &&& 0x3ffffff, (0 - wd m base C.x) &&& 0x3ffffff,
    (0 - wd m base C.mo) >>> 26, (0 - wd m base C.x) >>> 26,
    ⟨((0 - wd m base C.mo) <<< 38) >>> 32, (((0 - wd m base C.x) <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat),
      0⟩⟩

/-- What the start leaves: the first pass's precondition, the count, the saved registers, and
the working space's words apart from the working area as they were. -/
def StartPost (C : Cfg) (base : Addr) (Z : Nat) (s0 t : State) : Prop :=
  WS C t base Z ∧ t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧ PassPre (P0 C s0.mem base) t ∧
    t.gpr .rbp = s0.gpr .rbp ∧ sl t.mem (t.gpr .rdi) SAV 64 = s0.gpr .rbx ∧
    sl t.mem (t.gpr .rdi) (SAV + 8) 64 = s0.gpr .r12 ∧ sl t.mem (t.gpr .rdi) (SAV + 16) 64 = s0.gpr .r13 ∧
    sl t.mem (t.gpr .rdi) (SAV + 24) 64 = s0.gpr .r15 ∧ sl t.mem (t.gpr .rdi) BIASC 64 = 0x8000000000000 ∧
    (∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) → wd t.mem base d = wd s0.mem base d) ∧
    Frame [areaW t] s0.mem t.mem

theorem add10_ok (t : State) :
    WP isa (.block [ebin .vpaddq (xr 10) (xr 10) BIASV]) t fun t' =>
      VSet t t' (xr 10) fun k => qv t (xr 10) k + qv t BIASV k := by
  apply WP.of_runBlock
  exact ⟨_, by simp only [ebin, runBlock_cons, runStep_some, runBlock_nil, ex_eop], vs_add t (xr 10) (xr 10) BIASV⟩

theorem frVSet {base : Addr} {Z : Nat} {s t : State} {d : VReg} {f : Nat → BitVec 64} (h : VSet s t d f) :
    Fr base Z [] (fun _ => false) (fun r => decide (r = d)) (fun _ => false) s t := by
  have vk := h.keep
  exact ⟨⟨by rw [vk.gpr], by rw [vk.gpr], vk.rd, vk.wr, fun _ _ => by rw [vk.mem]⟩, fun _ _ => by rw [vk.gpr],
    fun _ _ _ _ => by rw [vk.mem], fun r k hr hk => h.qv_other (of_decide_eq_false hr) hk, fun _ _ => by rw [vk.kreg]⟩

/-- The start: from `rdi` at the working space, the first pass's precondition. -/
theorem startW_ok (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 72 ≤ Z) (hx : C.x + 72 ≤ Z) (hst : C.st + 72 ≤ Z) (hmi : C.minv + 8 ≤ Z)
    (amo : C.mo + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv) :
    WP isa (.block (start C)) s0 (StartPost C base Z s0) := by
  rw [start_eq, List.append_assoc, WP.block_append_iff]
  refine (adi_ok C hdi hw hn hZ hfb).mono fun t1 ⟨hs1, g1, r1, m1⟩ => ?_
  rw [WP.block_append_iff]
  refine (hdrA_ok C hs1).mono fun t2 ⟨k2, r2, g2, h15, sK60, sSAV, sS8, sS16, sS24, sBI, kp2⟩ => ?_
  have FA : Fr base Z [.rax, .r15] wA (fun _ => false) (fun _ => false) t1 t2 :=
    Fr.ofRestM k2 g2 r2 fun o h8 ho hW => by
      simp only [wA, decide_eq_false_iff_not, not_or] at hW
      obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := hW
      exact kp2 o h8 ho n0 n1 n2 n3 n4 n5 n6
  have hs2 : WS C t2 base Z := k2.scr hs1
  rw [WP.block_append_iff]
  refine (hdrV_ok C hs2 h15 hmi).mono fun t3 ⟨g3, m3, d3, w3, kr3, kv3, cv3⟩ => ?_
  have FV : Fr base Z [.rax] (fun _ => false) vV (fun _ => false) t2 t3 :=
    ⟨⟨g3 .rdi (by decide), g3 .rsp (by decide), d3, w3, fun _ _ => by rw [m3]⟩, g3,
      fun _ _ _ _ => by rw [m3], fun r k hr hk => by
        simp only [vV, decide_eq_false_iff_not, not_or] at hr
        exact kv3 r k hk hr.1 hr.2.1 hr.2.2.1 hr.2.2.2, fun _ _ => by rw [kr3]⟩
  have hs3 : WS C t3 base Z := FV.sk.scr hs2
  rw [WP.block_append_iff]
  refine (hdrD_ok hs3.frame).mono fun t4 ⟨g4, d4, w4, kr4, ws4, sl4, kv4, dev4⟩ => ?_
  have FD := frD (base := base) (Z := Z) g4 d4 w4 kr4 ws4 sl4 kv4
  have hs4 : WS C t4 base Z := FD.sk.scr hs3
  have h154 : t4.gpr .r15 = MASK52 := by rw [g4, g3 .r15 (by decide), h15]
  rw [WP.block_append_iff]
  refine (mv_ok C hs4 h154 hmo (dj9_of hs4 hmo amo)).mono fun t5 ⟨k5, r5, g5, mv5, kp5⟩ => ?_
  have FM : Fr base Z [.rax, .rdx] wM (fun _ => false) (fun _ => false) t4 t5 :=
    Fr.ofRestM k5 g5 r5 fun o h8 ho hW => kp5 o h8 ho (by
      simp only [wM, decide_eq_false_iff_not, not_and, Nat.not_lt] at hW; simp only [MV] at hW ⊢; omega)
  have hs5 : WS C t5 base Z := k5.scr hs4
  have h155 : t5.gpr .r15 = MASK52 := (g5 .r15 (by decide)).trans h154
  rw [WP.block_append_iff]
  refine (ln_ok C hs5 h155 (l := 0) (by decide) hmo (dj9_of hs5 hmo amo)).mono fun t6 ⟨k6, r6, g6, ln6, kp6⟩ => ?_
  have FL0 : Fr base Z [.rax, .rdx] (wL 0) (fun _ => false) (fun _ => false) t5 t6 :=
    Fr.ofRestM k6 g6 r6 fun o h8 ho hW => kp6 o h8 ho (wL_iff hW)
  have hs6 : WS C t6 base Z := k6.scr hs5
  have h156 : t6.gpr .r15 = MASK52 := (g6 .r15 (by decide)).trans h155
  rw [WP.block_append_iff]
  refine (ln_ok C hs6 h156 (l := 1) (by decide) hx (dj9_of hs6 hx ax)).mono fun t7 ⟨k7, r7, g7, ln7, kp7⟩ => ?_
  have FL1 : Fr base Z [.rax, .rdx] (wL 1) (fun _ => false) (fun _ => false) t6 t7 :=
    Fr.ofRestM k7 g7 r7 fun o h8 ho hW => kp7 o h8 ho (wL_iff hW)
  have hs7 : WS C t7 base Z := k7.scr hs6
  have h157 : t7.gpr .r15 = MASK52 := (g7 .r15 (by decide)).trans h156
  rw [WP.block_append_iff]
  refine (ln_ok C hs7 h157 (l := 3) (by decide) hst (dj9_of hs7 hst ast)).mono fun t8 ⟨k8, r8, g8, ln8, kp8⟩ => ?_
  have FL3 : Fr base Z [.rax, .rdx] (wL 3) (fun _ => false) (fun _ => false) t7 t8 :=
    Fr.ofRestM k8 g8 r8 fun o h8 ho hW => kp8 o h8 ho (wL_iff hW)
  have hs8 : WS C t8 base Z := k8.scr hs7
  rw [WP.block_append_iff]
  refine (zr_ok hs8.frame).mono fun t9 ⟨g9, r9, ws9, zr9, kp9⟩ => ?_
  have FZ : Fr base Z [] (wL 2) (fun _ => false) (fun _ => false) t8 t9 :=
    Fr.ofRestM (SK.ofRestM g9 r9 ws9) (fun _ _ => by rw [g9]) r9 fun o h8 ho hW => kp9 o h8 ho (wL_iff hW)
  have hs9 : WS C t9 base Z := FZ.sk.scr hs8
  rw [WP.block_append_iff]
  refine (ev_ok hs9.frame).mono fun t10 ⟨g10, m10, d10, w10, kr10, xv10, kv10⟩ => ?_
  have FE : Fr base Z [] (fun _ => false) vE (fun _ => false) t9 t10 :=
    ⟨⟨by rw [g10], by rw [g10], d10, w10, fun _ _ => by rw [m10]⟩, fun _ _ => by rw [g10],
      fun _ _ _ _ => by rw [m10], fun r k hr hk => kv10 r k (vE_iff hr) hk, fun _ _ => by rw [kr10]⟩
  have hs10 : WS C t10 base Z := FE.sk.scr hs9
  rw [WP.block_append_iff]
  refine (add10_ok t10).mono fun t11 hv11 => ?_
  have FP := frVSet (base := base) (Z := Z) hv11
  have hs11 : WS C t11 base Z := FP.sk.scr hs10
  rw [WP.block_append_iff]
  refine (c4_ok hs11.frame).mono
    fun t12 ⟨g12, d12, w12, kv12, k1_12, k2_12, ws12, sl12, n0, n1, n2, n3, c0, c1, c2, c3⟩ => ?_
  have FC : Fr base Z [.rax] wC (fun _ => false) (fun _ => true) t11 t12 :=
    ⟨⟨g12 .rdi (by decide), g12 .rsp (by decide), d12, w12, ws12⟩, g12, fun o h8 ho hW => sl12 o h8 ho (by
      simp only [wC, decide_eq_false_iff_not, not_and, Nat.not_lt] at hW; simp only [ND, NC] at hW ⊢; omega),
      fun r k _ _ => kv12 r k, fun _ h => Bool.noConfusion h⟩
  have hs12 : WS C t12 base Z := FC.sk.scr hs11
  refine (lw_ok C hs12 (by omega) (by omega) (dj_of hs12 (by omega) (by omega))).mono fun t13 hl => ?_
  obtain ⟨g13, d13, w13, kr13, kv13, e9, e12, ebx, ebp, e10, sFH, sG0, sGH, ws13, sl13⟩ := hl
  have FW : Fr base Z LwRegs wW (fun _ => false) (fun _ => false) t12 t13 :=
    ⟨⟨g13 .rdi (by decide), g13 .rsp (by decide), d13, w13, ws13⟩, g13, fun o h8 ho hW => by
      simp only [wW, decide_eq_false_iff_not, not_or] at hW
      exact sl13 o h8 ho hW.1 hW.2.1 hW.2.2, fun r k _ _ => kv13 r k, fun _ _ => by rw [kr13]⟩
  have T11 := FC.trans FW
  have T10 := FP.trans T11
  have T5 := FL0.trans (FL1.trans (FL3.trans (FZ.trans (FE.trans T10))))
  have T4 := FM.trans T5
  have T3 := FD.trans T4
  have T2 := FV.trans T3
  have T1 := FA.trans T2
  have Q4 := FA.trans (FV.trans FD)
  have Q5 := Q4.trans FM
  have Q6 := Q5.trans FL0
  have Q7 := Q6.trans FL1
  have Q12 := Q7.trans (FL3.trans (FZ.trans (FE.trans (FP.trans FC))))
  have wsT : ∀ {G : List Reg} {W : Nat → Bool} {V : VReg → Bool} {K : KReg → Bool} {t : State},
      Fr base Z G W V K t1 t → ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) →
        wd t.mem base d = wd s0.mem base d := fun Q d hd h => by
    rw [Q.sk.ws d hd (dj_of hs1 hd h), m1]
  have W9 : ∀ (t : State) {G : List Reg} {W : Nat → Bool} {V : VReg → Bool} {K : KReg → Bool},
      Fr base Z G W V K t1 t → ∀ b, b + 72 ≤ Z → (b + 72 ≤ C.fb ∨ C.fb + FRAME ≤ b) →
        ∀ i, i < 9 → Wb t.mem base b i = Wb s0.mem base b i := fun t _ _ _ _ Q b hb h i _ =>
    wsT Q (b + 8 * i) (by omega) (by omega)
  have wmo12 := wsT Q12 C.mo (by omega) (by omega)
  have wx12 := wsT Q12 C.x (by omega) (by omega)
  have xne : ∀ j, j < 11 → j ≠ 10 → xr j ≠ xr 10 := by decide
  have lanes : ∀ j k, j < 11 → k < 4 →
      sl t9.mem (t9.gpr .rdi) (STG + 32 * j + 8 * k) 64 = laneW C s0.mem base k j := by
    intro j k hj hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · have P6 := FL1.trans (FL3.trans FZ)
      rw [P6.sk.rdi, P6.ksJ (b := STG) (c := 8 * 0) (by decide) j hj, FL0.sk.rdi, ln6 j hj,
        limbV_congr (W9 t5 Q5 C.mo hmo amo)]
      simp only [laneW, ↓reduceIte]
    · have P7 := FL3.trans FZ
      rw [P7.sk.rdi, P7.ksJ (b := STG) (c := 8 * 1) (by decide) j hj, FL1.sk.rdi, ln7 j hj,
        limbV_congr (W9 t6 Q6 C.x hx ax)]
      simp only [laneW, Nat.one_ne_zero, ↓reduceIte]
    · rw [FZ.sk.rdi]
      exact (zr9 j hj).trans (by simp only [laneW, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one])
    · rw [FZ.sk.rdi, FZ.ksJ (b := STG) (c := 8 * 3) (by decide) j hj, FL3.sk.rdi, ln8 j hj,
        limbV_congr (W9 t7 Q7 C.st hst ast)]
      simp only [laneW, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff]
  have e2 : t2.gpr .rdi = t1.gpr .rdi := FA.sk.rdi
  have biasV10 : ∀ k, k < 4 → qv t10 BIASV k = 0x8000000000000 := fun k hk => by
    rw [← T10.kv BIASV k (by decide) hk, T3.kv BIASV k (by decide) hk]; exact (cv3 k hk).2.1
  refine ⟨T1.sk.scr hs1, T1.sk.rsp.trans (g1 .rsp (by decide)),
    T1.sk.rd.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) r1),
    T1.sk.wr.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) r1), ⟨?_, fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩, ?_,
    ?_, ?_, ?_, ?_, ?_, fun d hd h => wsT T1 d hd h, frame_area T1.sk.rdi.symm (m1 ▸ T1.sk.fr)⟩
  · refine ⟨(T1.sk.scr hs1).frame.ok, rfl, ?_, ?_, ?_, ?_, trivial⟩
    · rw [e12, wmo12]; rfl
    · rw [FW.sk.rdi, sG0, wx12]; rfl
    · rw [FW.sk.rdi, sFH, wmo12]; rfl
    · rw [FW.sk.rdi, sGH, wx12]; rfl
  · have wW8 : ∀ o, ND ≤ o → wW o = false := fun o h => by
      simp only [ND] at h
      exact decide_eq_false (by simp only [FH, G0, GH]; omega)
    refine ⟨by rw [T3.kv MASKV k (by decide) hk]; exact (cv3 k hk).1,
      by rw [T3.kv ZERO k (by decide) hk]; exact (cv3 k hk).2.2.2,
      by rw [T3.kv MINVV k (by decide) hk, (cv3 k hk).2.2.1, wsT FA C.minv hmi ami]; rfl,
      by rw [T4.kv DEV k (by decide) hk, dev4 k hk]; rfl,
      by rw [T3.kv BIASV k (by decide) hk]; exact (cv3 k hk).2.1,
      by rw [kr13, k1_12]; exact kmovw15 k hk,
      by rw [kr13, k2_12]; exact kmovw0 k hk, ?_, ?_, fun j hj => ?_⟩
    · rw [qword256, sl_quad _ _ _ hk, FW.sk.rdi, FW.ks _ (by simp only [ND]; omega) (by simp only [ND, FRAME]; omega)
        (wW8 _ (Nat.le_add_right _ _)), FC.sk.rdi]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · rw [Nat.mul_zero, Nat.add_zero, n0]; rfl
      · exact n1
      · exact n2
      · exact n3
    · rw [qword256, sl_quad _ _ _ hk, FW.sk.rdi, FW.ks _ (by simp only [NC]; omega) (by simp only [NC, FRAME]; omega)
        (wW8 _ (by simp only [NC, ND]; omega)), FC.sk.rdi]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · rw [Nat.mul_zero, Nat.add_zero, c0]; rfl
      · exact c1
      · exact c2
      · exact c3
    · rw [qword256, sl_quad _ _ _ hk, T5.sk.rdi, T5.ksM (by decide) j k hj hk, FM.sk.rdi, mv5 j k hj hk]
      show limbV (Wb t4.mem base C.mo) j = _
      rw [limbV_congr (W9 t4 Q4 C.mo hmo amo)]
      rfl
  · refine ⟨fun j _ hj => ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have hx13 : qv t13 (xr j) k = qv t11 (xr j) k := T11.kv (xr j) k rfl hk
    by_cases hj10 : j = 10
    · subst hj10
      rw [hx13, hv11.qv_hit hk, xv10 10 k (by decide) hk, biasV10 k hk, lanes 10 k hj hk]
      rfl
    · rw [hx13, hv11.qv_other (xne j hj hj10) hk, xv10 j k hj hk, lanes j k hj hk]
      simp only [P0, U0, bl, hj10, ↓reduceIte]
  · refine ⟨rotOkI, e10, ?_⟩
    have k60 : sl t13.mem (t13.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat) := by
      rw [T2.sk.rdi, T2.ks K60 (by decide) (by decide) (by decide), e2]; exact sK60
    show (⟨t13.gpr .r9, t13.gpr .rbx, t13.gpr .r11⟩ : Regs Word) = (P0 C s0.mem base).w
    rw [e9, ebx, ebp, wmo12, wx12, ← FW.ks K60 (by decide) (by decide) (by decide), ← FW.sk.rdi, k60]; rfl
  · rw [T2.sk.rdi, T2.ks K60 (by decide) (by decide) (by decide), e2]; exact sK60
  · rw [T1.gk .rbp (by decide), g1 .rbp (by decide)]
  · rw [T2.sk.rdi, T2.ks SAV (by decide) (by decide) (by decide), e2, sSAV, g1 .rbx (by decide)]
  · rw [T2.sk.rdi, T2.ks (SAV + 8) (by decide) (by decide) (by decide), e2, sS8, g1 .r12 (by decide)]
  · rw [T2.sk.rdi, T2.ks (SAV + 16) (by decide) (by decide) (by decide), e2, sS16, g1 .r13 (by decide)]
  · rw [T2.sk.rdi, T2.ks (SAV + 24) (by decide) (by decide) (by decide), e2, sS24, g1 .r15 (by decide)]
  · rw [T2.sk.rdi, T2.ks BIASC (by decide) (by decide) (by decide), e2]; exact sBI

/-! ## The first pass's invariant -/

section Int
local notation "word" => VG.Proof.Divstep52.word
open VG.Proof.Weierstrass.X86_64.Inv52 (own across)

theorem val11_bias (a : Nat → Int) (c : Int) :
    val11 (fun j => a j + if j = 10 then c else 0) = val11 a + (2 ^ 52) ^ 10 * c := by
  simp only [val11, ↓reduceIte, add_zero, Nat.reduceEqDiff]
  ring

theorem bl_toNat (v : BitVec 64) (j : Nat) (h : j = 10 → v.toNat < 2 ^ 51) :
    (bl j v).toNat = v.toNat + if j = 10 then 2 ^ 51 else 0 := by
  unfold bl
  split
  · rename_i hj
    have := h hj
    rw [BitVec.toNat_add, show (0x8000000000000 : BitVec 64).toNat = 2 ^ 51 from rfl]; omega
  · rfl

theorem limbV10_lt (w : Nat → BitVec 64) (h8 : (w 8).toNat < 2 ^ 59) : (limbV w 10).toNat < 2 ^ 51 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e10⟩ := limbV_toNat w
  rw [e10]; omega

theorem top9_lt (w : Nat → BitVec 64) (h : val9 (fun i => (w i).toNat) < 2 ^ 521) : (w 8).toNat < 2 ^ 59 := by
  simp only [val9] at h; omega

theorem rep_limbV (w : Nat → BitVec 64) (h8 : (w 8).toNat < 2 ^ 59) {X : Int}
    (h : (val9 fun i => (w i).toNat : Int) = X) : Rep11 (fun j => bl j (limbV w j)) X := by
  have h10 := limbV10_lt w h8
  have e : ∀ j, ((bl j (limbV w j)).toNat : Int) = (limbV w j).toNat + if j = 10 then 2 ^ 51 else 0 := fun j => by
    rw [bl_toNat _ _ fun hj => hj ▸ h10]; push_cast; rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [bl_toNat _ _ fun hj => hj ▸ h10]
    have := limbV_lt w j
    split <;> rename_i h7 <;> [subst h7; skip] <;> omega
  · unfold V11
    simp only [e]
    rw [limbV_val w (by omega), h]

theorem rep_zero : Rep11 (fun j => bl j 0) 0 := by
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [bl_toNat _ _ fun _ => by decide]; split <;> decide
  · unfold V11
    rw [show (fun j => ((bl j (0 : BitVec 64)).toNat : Int)) = fun j => (0 : Int) + if j = 10 then 2 ^ 51 else 0
      from funext fun j => by rw [bl_toNat _ _ fun _ => by decide]; push_cast; rfl, val11_bias]
    simp only [val11]; norm_num

theorem val9_mod (w : Nat → BitVec 64) : ((val9 fun i => (w i).toNat : Int) - (w 0).toNat) % 2 ^ 64 = 0 := by
  unfold val9; push_cast; omega

theorem val9_nonneg (w : Nat → Nat) : (0 : Int) ≤ val9 w := Int.natCast_nonneg _

/-- The first pass's words hold `-m`, `-x` and the lanes `m`, `x`, `0`, `st`, with the matrix `-2^52`. -/
theorem P0_inv (C : Cfg) (m : Mem) (base : Addr) {M x st B : Int}
    (hM : (val9 fun i => (Wb m base C.mo i).toNat : Int) = M) (hx : (val9 fun i => (Wb m base C.x i).toNat : Int) = x)
    (hst : (val9 fun i => (Wb m base C.st i).toNat : Int) = st) (hxM : x ≤ M) (hB : st ≤ B)
    (h8m : (Wb m base C.mo 8).toNat < 2 ^ 59) (h8x : (Wb m base C.x 8).toNat < 2 ^ 59)
    (h8s : (Wb m base C.st 8).toNat < 2 ^ 59)
    (hmi : (wd m base C.minv).toNat * (wd m base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1) :
    PInv11 M x st B (P0 C m base) (VG.Proof.Divstep52.start (-M) (-x)) := by
  have M0 : 0 ≤ M := hM ▸ val9_nonneg _
  have x0 : 0 ≤ x := hx ▸ val9_nonneg _
  have s0 : 0 ≤ st := hst ▸ val9_nonneg _
  have own_ : ∀ k, own ⟨-2 ^ 52, 0, 0, -2 ^ 52⟩ k = -2 ^ 52 := fun k => by unfold own; split <;> rfl
  have acr_ : ∀ k, across ⟨-2 ^ 52, 0, 0, -2 ^ 52⟩ k = 0 := fun k => by unfold across; split <;> rfl
  have nM : 0 - wd m base C.mo = word (-M) := neg_word _ (hM ▸ val9_mod (Wb m base C.mo))
  have nx : 0 - wd m base C.x = word (-x) := neg_word _ (hx ▸ val9_mod (Wb m base C.x))
  refine ⟨fun k => match k with | 0 => M | 1 => x | 2 => 0 | _ => st, ⟨-2 ^ 52, 0, 0, -2 ^ 52⟩,
    fun k hk => ⟨fun j _ => limbV_lt _ j, ?_, rfl, fun h2 => ?_, fun h2 => ⟨?_, ?_⟩⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨by norm_num, by norm_num⟩, fun k _ => ⟨by rw [own_]; rfl, by rw [acr_]; rfl, by rw [own_]; rfl,
        by rw [acr_]; rfl⟩⟩, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨-st, by show 0 * x - st * M = M * -st; ring⟩,
    ⟨0, by show st * x - st * x = M * 0; ring⟩, ?_, fun hx0 => ⟨hx0, dvd_zero _, rfl, rfl⟩⟩
  · have := limbV_val (Wb m base C.mo) (by omega)
    rw [val11_bias] at this
    show val11 (fun j => ((limbV (Wb m base C.mo) j).toNat : Int)) = M
    linarith
  · simp only [P0, U0]; exact ite_eq_left_iff.mpr fun h => absurd h2 h
  · simp only [P0, U0]; exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
  · show (wd m base C.minv &&& MASK52).toNat % 2 ^ 52 * (limbV (Wb m base C.mo) 0).toNat % 2 ^ 52 = 2 ^ 52 - 1
    rw [MASK52, mask52_toNat, show limbV (Wb m base C.mo) 0 = wd m base (C.mo + 8 * 0) &&& 0xfffffffffffff from rfl,
      mask52_toNat, Nat.mul_zero, Nat.add_zero, Nat.mod_mod, ← Nat.mul_mod, hmi]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact rep_limbV _ h8m hM
    · exact rep_limbV _ h8x hx
    · exact rep_zero
    · exact rep_limbV _ h8s hst
  · show |M| ≤ M; rw [abs_of_nonneg M0]
  · show |x| ≤ M; rw [abs_of_nonneg x0]; exact hxM
  · show |(0 : Int)| ≤ B; rw [abs_zero]; omega
  · show |st| ≤ B; rw [abs_of_nonneg s0]; exact hB
  · show 2 ^ 52 * -M = -2 ^ 52 * M + 0 * x; ring
  · show 2 ^ 52 * -x = 0 * M + -2 ^ 52 * x; ring
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (0 - wd m base C.mo) &&& 0x3ffffff = _; rw [nM, and_26]; rfl
    · show (0 - wd m base C.x) &&& 0x3ffffff = _; rw [nx, and_26]; rfl
    · show (0 - wd m base C.mo) >>> 26 = _; rw [nM]; rfl
    · show (0 - wd m base C.x) >>> 26 = _; rw [nx]; rfl
    · show (⟨((0 - wd m base C.mo) <<< 38) >>> 32, (((0 - wd m base C.x) <<< 38) >>> 31) |||
        (1 : BitVec 64) <<< (60 : Nat), 0⟩ : Regs Word) = _
      rw [nM, nx, low_a, low_b]; rfl

end Int

/-! ## The whole code -/

/-- The passes' working area is in the finish's. -/
theorem frame_areaW {s : State} {m m' : Mem} (h : Frame [area s] m m') : Frame [areaW s] m m' := fun x hx =>
  h x fun r hr hc => by
    rw [List.mem_singleton.mp hr] at hc
    refine hx _ (List.mem_singleton_self _) ?_
    simp only [Region.Contains, area, areaW, VG.Impl.Weierstrass.X86_64.Inv52.FRAME, FRAME] at hc ⊢
    omega

/-- A byte apart from `[fb, fb + FRAME)` of the working space is apart from the working area. -/
theorem not_areaW {x base : Addr} {fb : Nat} (h : (x - base).toNat < fb ∨ fb + FRAME ≤ (x - base).toNat)
    (hfb : fb + FRAME ≤ 2 ^ 64) : ¬ (⟨base + BitVec.ofNat 64 fb, FRAME⟩ : Region).Contains x 1 := by
  simp only [Region.Contains, FRAME] at h hfb ⊢
  have := base.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- The bounds the passes need of a modulus below `2^521`. -/
theorem bound521 {M : Nat} (h : M < 2 ^ 521) : 64 * (M : Int) < (2 ^ 52) ^ 10 * 2 ^ 51 ∧ (M : Int) ≤ 2 ^ 521 := by
  have h1 : (M : Int) < 2 ^ 521 := by
    have := Nat.cast_lt (α := Int) |>.mpr h
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  refine ⟨?_, h1.le⟩
  have c1 : (2 : Int) ^ 521 * 64 ≤ (2 ^ 52) ^ 10 * 2 ^ 51 := by
    rw [← pow_mul, ← pow_add, show (64 : Int) = 2 ^ 6 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc 64 * (M : Int) < 64 * 2 ^ 521 := Int.mul_lt_mul_of_pos_left h1 (by decide)
    _ = 2 ^ 521 * 64 := Int.mul_comm _ _
    _ ≤ _ := c1

/-- The code from `rdi` at the working space: `[out] = st / (x 2^19) mod m`, `0` for `x = 0`. -/
theorem code_ws (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 72 ≤ Z) (hx : C.x + 72 ≤ Z) (hst : C.st + 72 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (hout : C.out + 72 ≤ Z)
    (amo : C.mo + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) (hp1 : 24 ≤ C.passes) (hp2 : C.passes ≤ 28)
    {M x st : Nat} (hM : val9 (fun i => (Wb s0.mem base C.mo i).toNat) = M)
    (hxv : val9 (fun i => (Wb s0.mem base C.x i).toNat) = x)
    (hstv : val9 (fun i => (Wb s0.mem base C.st i).toNat) = st) (hxM : x < M) (hstM : st < M) (hMo : M % 2 = 1)
    (hMb : M < 2 ^ 521)
    (hmi : (wd s0.mem base C.minv).toNat * (wd s0.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1) :
    WP isa (VG.Impl.Weierstrass.X86_64.Inv52W9.code C) s0 fun t =>
      t.gpr .rbp = s0.gpr .rbp ∧ t.gpr .rbx = s0.gpr .rbx ∧ t.gpr .r12 = s0.gpr .r12 ∧
      t.gpr .r13 = s0.gpr .r13 ∧ t.gpr .r15 = s0.gpr .r15 ∧ t.gpr .rdi = s0.gpr .rdi ∧
      t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧
      Unch base [(C.fb, FRAME), (C.out, 72)] s0.mem t.mem ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 9 < M ∧
      (x = 0 → VG.Proof.Mont.wordsVal t.mem base C.out 9 = 0) ∧
      (Nat.gcd M x = 1 → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 9 : Int) * 2 ^ 19 * x - st) := by
  unfold Impl.Weierstrass.X86_64.Inv52W9.code
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine (startW_ok C hdi hw hn hZ hfb hmo hx hst hmi8 amo ax ast ami).mono fun t0 hp => ?_
  refine (cntInit_ok C t0 (by omega)).mono fun t1 ⟨g01, v01, k101, k201, w01, rd01, m01, hcnt⟩ => ?_
  obtain ⟨hs0, sp1, rd1, wr1, hP0, bp1, sSAV, sS8, sS16, sS24, sBI, ws1, fs1⟩ := hp
  have di01 : t1.gpr .rdi = t0.gpr .rdi := g01 .rdi (by decide)
  have hs1 : WS C t1 base Z := hs0.of di01 w01
  have hP1 : PassPre (P0 C s0.mem base) t1 := hP0.ofK g01 v01 k101 k201 w01 m01
  rw [← m01, ← di01] at sSAV sS8 sS16 sS24 sBI
  rw [← g01 .rsp (by decide)] at sp1
  rw [← g01 .rbp (by decide)] at bp1
  rw [← rd01] at rd1
  rw [← w01] at wr1
  rw [← m01] at ws1
  replace fs1 : Frame [areaW t1] s0.mem t1.mem := by unfold areaW; rw [di01, m01]; exact fs1
  refine WP.seq ((loop_frame _ (by omega) (by omega) hP1 hcnt).mono fun t2 ⟨hP2, k2, l2, rd2, wr2, fr2'⟩ => ?_)
  have fr2 := frame_areaW fr2'
  have di21 : t2.gpr .rdi = t1.gpr .rdi := k2 .rdi pregs_rdi
  have hs2 : WS C t2 base Z := hs1.of di21 wr2
  have tw : ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) → wd t2.mem base d = wd s0.mem base d :=
    fun d hd h => by rw [wd_frameA fr2 (dj_of hs1 hd h)]; exact ws1 d hd h
  have twb : ∀ o, o + 72 ≤ Z → (o + 72 ≤ C.fb ∨ C.fb + FRAME ≤ o) → ∀ i, i < 9 →
      Wb t2.mem base o i = Wb s0.mem base o i := fun o ho h i hi => tw _ (by omega) (by omega)
  -- the integers
  have hM0 : 0 < M := by omega
  have I0 := P0_inv C s0.mem base (M := M) (x := x) (st := st) (B := M) (by exact_mod_cast hM)
    (by exact_mod_cast hxv) (by exact_mod_cast hstv) (by exact_mod_cast hxM.le) (by exact_mod_cast hstM.le)
    (top9_lt _ (by rw [hM]; exact hMb)) (top9_lt _ (by rw [hxv]; omega)) (top9_lt _ (by rw [hstv]; omega)) hmi
  obtain ⟨h64, hM521⟩ := bound521 hMb
  have hM0' : (0 : Int) ≤ M := Int.natCast_nonneg M
  have hMM : (M : Int) + M < (2 ^ 52) ^ 10 * 2 ^ 51 := by linarith only [h64, hM0']
  have hp : (C.passes : Int) * M ≤ 28 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hp2) (by positivity)
  obtain ⟨In, -, -⟩ := PInv11.iter (M := M) (x := x) (c := st) (by positivity) (by exact_mod_cast hMo) hMM C.passes I0
    (by show (-(M : Int)) % 2 = 1; omega) (by simp only [VG.Proof.Divstep52.start, abs_zero]; omega)
    (by linarith only [h64, hp, hM0'])
  obtain ⟨D, E, hf, -, hD, -, -, -, hDb, -, td, -, hz⟩ := In.lanes (by positivity) (by exact_mod_cast hMo)
    (by linarith only [h64, hp, hM0']) hMM
  obtain ⟨-, hfa⟩ := final_state_neg (M := M) (x := x) (by exact_mod_cast hMo) (by positivity)
    (by exact_mod_cast hxM.le) hM521 (n := C.passes) (by omega)
  -- the finish
  have hb2 : sl t2.mem (t2.gpr .rdi) BIASC 64 = 0x8000000000000 := by
    rw [di21, l2 BIASC 64 (by decide) (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _, by decide⟩))]; exact sBI
  have hMv : val9 (fun i => (Wb t2.mem base C.mo i).toNat) = M := by rw [val9_congr (twb _ hmo amo), hM]
  have hmi2 : (wd t2.mem base C.minv).toNat * (wd t2.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    rw [tw _ hmi8 ami, tw _ (by omega) (by omega)]; exact hmi
  refine (fin_ok C hs2 hP2 hb2 hf hD hMv (by linarith only [hDb, hp, (by exact_mod_cast hM0 : (0 : Int) < M)]) hM0 hMo hMb hmi2 hfb hmo hmi8 hout amo ami aout).mono
    fun t ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, v1, v2, v3⟩ => ?_
  have slt : ∀ o, VG.Impl.Weierstrass.X86_64.Inv52.MV ≤ o → o + 8 < 2 ^ 62 →
      sl t2.mem (t2.gpr .rdi) o 64 = sl t1.mem (t1.gpr .rdi) o 64 := fun o h h' => by
    rw [di21, l2 o 64 (by decide) (by omega) (Or.inr (Or.inr h))]
  refine ⟨by rw [b1, k2 .rbp (by decide), bp1], by rw [b2, slt SAV (by decide) (by decide), sSAV],
    by rw [b3, slt (SAV + 8) (by decide) (by decide), sS8], by rw [b4, slt (SAV + 16) (by decide) (by decide), sS16],
    by rw [b5, slt (SAV + 24) (by decide) (by decide), sS24], ?_, by rw [b7, k2 .rsp (by decide), sp1],
    by rw [b8, rd2, rd1], by rw [b9, wr2, wr1], fun y hy => ?_, v1, fun h0 => v3 ?_, fun hg => ?_⟩
  · rw [b6, di21, hs1.rdi, BitVec.add_sub_cancel, hdi]
  · have hA : ∀ r ∈ [areaW t1], ¬ r.Contains y 1 := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      unfold areaW
      rw [hs1.rdi]
      exact not_areaW (hy _ (List.mem_cons_self ..)) (by simp only [FRAME]; omega)
    have hA2 : ∀ r ∈ [areaW t2], ¬ r.Contains y 1 := by unfold areaW; rw [di21]; exact hA
    rw [b10 y hA2 (hy _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fr2 y hA]
    exact fs1 y hA
  · obtain ⟨-, hd⟩ := hz (by exact_mod_cast h0)
    exact hd
  · have hf1 : (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f = 1 ∨
        (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f = -1 := by
      have : (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f.natAbs = 1 := by
        rw [hfa, Int.gcd_natCast_natCast, hg]
      omega
    have h1 := v2 hf1
    generalize (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f = f at hf1 h1 td
    have hff : f * f = 1 := by rcases hf1 with rfl | rfl <;> rfl
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := td
    refine ⟨x * a + f * b, ?_⟩
    linear_combination (x : Int) * ha + f * hb + (st : Int) * hff

/-! ## The contract -/

theorem val9_wordsVal (m : Mem) (base : Addr) (o : Nat) :
    val9 (fun i => (Wb m base o i).toNat) = VG.Proof.Mont.wordsVal m base o 9 := by
  simp only [val9, Wb, wd, VG.Proof.Mont.wordsVal, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc,
    Nat.reduceMul, Nat.reduceAdd]

/-- The nine-word IFMA inversion is sound for every prime modulus. -/
theorem invSoundsI9 : InvSoundsI9 := by
  intro m _ hpr C base size hL hm2 h521 hR s hs hmo hx hst hmi
  have hodd : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  have hsm : VG.Impl.Weierstrass.X86_64.Inv52W9.seed m < m := by unfold VG.Impl.Weierstrass.X86_64.Inv52W9.seed; exact Nat.mod_lt _ (by omega)
  have hmi52 : (wd s.mem base C.minv).toNat * (wd s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    show (VG.Proof.Mont.word s.mem base C.minv).toNat * (VG.Proof.Mont.word s.mem base C.mo).toNat % 2 ^ 52 = _
    rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ^ 52 ∣ 2 ^ 64), hmi]
    norm_num
  refine (code_ws C hs.rdi hs.wr hs.nowrap hL.fb hL.fb31 hL.mo hL.x hL.st hL.minv hL.out hL.amo hL.ax hL.ast hL.ami
    hL.aout hL.p1 hL.p2 (M := m) (x := VG.Proof.Mont.wordsVal s.mem base C.x 9) (st := VG.Impl.Weierstrass.X86_64.Inv52W9.seed m)
    (by rw [val9_wordsVal]; exact hmo) (val9_wordsVal _ _ _) (by rw [val9_wordsVal]; exact hst) hx hsm hodd (by omega)
    hmi52).mono fun t ⟨b1, _, _, _, _, b6, b7, b8, b9, U, lt, z, g⟩ => ⟨⟨fun r hr => ?_, b8, b9⟩, U, lt, ?_⟩
  · cases r <;> first | exact b1 | exact b6 | exact b7 | exact absurd (by decide) hr
  · refine VG.Proof.Weierstrass.X86_64.Inv52.toM_of_dvd (invToM_of_prime hpr) hm2 hR hx z
      (fun h0 => (hpr.coprime_of_lt h0 hx).symm) fun h0 => ?_
    have hg := g (hpr.coprime_of_lt h0 hx)
    have hs' : (m : Int) ∣ 2 ^ 19 * (VG.Impl.Weierstrass.X86_64.Inv52W9.R576 : Int) ^ 2 - VG.Impl.Weierstrass.X86_64.Inv52W9.seed m := by
      refine ⟨(2 ^ 19 * VG.Impl.Weierstrass.X86_64.Inv52W9.R576 ^ 2 / m : Nat), ?_⟩
      have := Nat.mod_add_div (2 ^ 19 * VG.Impl.Weierstrass.X86_64.Inv52W9.R576 ^ 2) m
      unfold VG.Impl.Weierstrass.X86_64.Inv52W9.seed
      generalize VG.Impl.Weierstrass.X86_64.Inv52W9.R576 = R at this ⊢
      generalize 2 ^ 19 * R ^ 2 % m = r at this ⊢
      generalize 2 ^ 19 * R ^ 2 / m = q at this ⊢
      have h' : ((2 ^ 19 * R ^ 2 : Nat) : Int) = ((r + m * q : Nat) : Int) := by rw [this]
      push_cast at h' ⊢
      linear_combination h'
    have h2 : (m : Int) ∣ 2 ^ 19 * (((VG.Impl.Weierstrass.X86_64.Inv52W9.R576 : Nat) : Int) ^ 2 -
        (VG.Proof.Mont.wordsVal t.mem base C.out 9 : Int) * (VG.Proof.Mont.wordsVal s.mem base C.x 9 : Int)) := by
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hs'
      exact ⟨b - a, by push_cast; linear_combination hb - ha⟩
    have h3 := VG.Proof.Weierstrass.X86_64.Inv52.cancel_pow2' hpr hm2 h2
    rw [VG.Impl.Weierstrass.X86_64.Inv52W9.R576] at h3
    exact_mod_cast h3

end VG.Proof.Weierstrass.X86_64.Inv52W9
