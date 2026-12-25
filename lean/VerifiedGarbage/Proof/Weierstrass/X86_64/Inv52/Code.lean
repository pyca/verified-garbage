module

public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.InvToM
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.AddrArith
import Mathlib.Data.Int.ModEq
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Start
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Lanes
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.VecRun
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.X448.X86_64.Chain

/-!
# The P-384 IFMA inversion on x86-64: the whole code

The integer facts of the finish (the sign of `f`, the reduction by `2^19`, the result below `m`),
and the code from the start through the passes to the finish.
-/

@[expose] public section

/-!
# The P-384 IFMA inversion on x86-64: the finish

The last update, its limbs to the staging area, `d`'s limbs to words, negated if `f = -1`,
`32 m` added, one reduction by `2^19`, the conditional subtraction, and the registers restored.
-/

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Bignum.X86_64.Ifma (qv)

/-! ## The last update -/

theorem fupd_eq : updStart ++ (List.range 8).flatMap (updLimb true) =
    (updStart ++ updLimb true 0) ++ (updLimb true 1 ++ (updLimb true 2 ++ (updLimb true 3 ++ (updLimb true 4 ++
      (updLimb true 5 ++ (updLimb true 6 ++ updLimb true 7)))))) := by
  set_option linter.unusedSimpArgs false in
  simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, List.append_assoc, Nat.reduceAdd]

theorem VOut.frame {s t : State} (h : VOut s t) (hF : FrameOk s) : FrameOk t := by
  unfold FrameOk; rw [h.2.2.2.1, h.1]; exact hF

theorem limb_piece' (U : UIn) {j : Nat} (h0 : 0 < j) (hj : j < 7) {s : State} (hF : FrameOk s) (hB : Base U s)
    (hP : Prog U j s) :
    WP isa (.block (updLimb true j)) s fun s' => Base U s' ∧ Prog U (j + 1) s' ∧ VOut s s' :=
  limb_piece U hj hF hB hP fun k hk =>
    let a := (hP k hk).1 h0
    let b := (hP k hk).2.1 h0 (by omega)
    ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2⟩

/-- The last update: its limbs in `NX`. -/
theorem fupd_ok (U : UIn) {s : State} (hF : FrameOk s) (hB : Base U s) :
    WP isa (.block (updStart ++ (List.range 8).flatMap (updLimb true))) s fun s' =>
      Base U s' ∧ Prog U 8 s' ∧ VOut s s' := by
  rw [fupd_eq]
  refine WP.block_append_iff.mpr ((start_piece U hF hB).mono fun s1 ⟨b1, p1, v1⟩ => ?_)
  have f1 := v1.frame hF
  refine WP.block_append_iff.mpr ((limb_piece' U (j := 1) (by decide) (by decide) f1 b1 p1).mono
    fun s2 ⟨b2, p2, v2⟩ => ?_)
  have f2 := v2.frame f1
  refine WP.block_append_iff.mpr ((limb_piece' U (j := 2) (by decide) (by decide) f2 b2 p2).mono
    fun s3 ⟨b3, p3, v3⟩ => ?_)
  have f3 := v3.frame f2
  refine WP.block_append_iff.mpr ((limb_piece' U (j := 3) (by decide) (by decide) f3 b3 p3).mono
    fun s4 ⟨b4, p4, v4⟩ => ?_)
  have f4 := v4.frame f3
  refine WP.block_append_iff.mpr ((limb_piece' U (j := 4) (by decide) (by decide) f4 b4 p4).mono
    fun s5 ⟨b5, p5, v5⟩ => ?_)
  have f5 := v5.frame f4
  refine WP.block_append_iff.mpr ((limb_piece' U (j := 5) (by decide) (by decide) f5 b5 p5).mono
    fun s6 ⟨b6, p6, v6⟩ => ?_)
  have f6 := v6.frame f5
  refine WP.block_append_iff.mpr ((limb_piece' U (j := 6) (by decide) (by decide) f6 b6 p6).mono
    fun s7 ⟨b7, p7, v7⟩ => ?_)
  have f7 := v7.frame f6
  exact (top_piece U f7 b7 p7).mono fun s8 ⟨b8, p8, v8⟩ =>
    ⟨b8, p8, v1.trans (v2.trans (v3.trans (v4.trans (v5.trans (v6.trans (v7.trans v8))))))⟩

/-! ## The finish in pieces -/

def stg : List Instr := (List.range 8).map fun j => .evStore (fr (STG + 32 * j)) (nxr j)

def wdc : List Instr :=
  [.mov .r8 (.mem (dl 1)), .mov .r9 (.reg .r8), .shift .shl .r8 52, .alu .or .r8 (.mem (dl 0)),
    .shift .shr .r9 12, .mov .rax (.mem (dl 2)), .mov .r10 (.reg .rax), .shift .shl .rax 40, .alu .or .r9 (.reg .rax),
    .shift .shr .r10 24, .mov .rax (.mem (dl 3)), .mov .r11 (.reg .rax), .shift .shl .rax 28, .alu .or .r10 (.reg .rax),
    .shift .shr .r11 36, .mov .rax (.mem (dl 4)), .mov .r12 (.reg .rax), .shift .shl .rax 16, .alu .or .r11 (.reg .rax),
    .shift .shr .r12 48, .mov .rax (.mem (dl 5)), .shift .shl .rax 4, .alu .or .r12 (.reg .rax),
    .mov .rax (.mem (dl 6)), .mov .r13 (.reg .rax), .shift .shl .rax 56, .alu .or .r12 (.reg .rax),
    .shift .shr .r13 8, .mov .r14 (.mem (dl 7)), .alu .sub .r14 (.mem (fr BIASC)), .mov .rax (.reg .r14),
    .shift .shl .rax 44, .alu .or .r13 (.reg .rax), .shift .sar .r14 20]

def ngc : List Instr := ngcAt (fr STG)

def endc (C : Cfg) : List Instr :=
  [.mov .rbx (.mem (fr SAV)), .mov .r12 (.mem (fr (SAV + 8))),
    .mov .r13 (.mem (fr (SAV + 16))), .mov .r15 (.mem (fr (SAV + 24))),
    .alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb)), .mov32 .rax (.imm 0), .kmovwK .k1 .rax, .kmovwK .k2 .rax,
    .vop .vzeroupper]

theorem finish_eq (C : Cfg) : finish C = (updStart ++ (List.range 8).flatMap (updLimb true)) ++
    (stg ++ (wdc ++ (ngc ++ (a32 C ++ (rdc C ++ (csc C ++ endc C)))))) := by
  simp only [finish, stg, wdc, ngc, ngcAt, a32, rdc, csc, endc, List.append_assoc]

/-! ## The limbs to the staging area -/

theorem stg_ok {s : State} (hF : FrameOk s) : ∀ n, n ≤ 8 →
    WP isa (.block ((List.range n).map fun j => .evStore (fr (STG + 32 * j)) (nxr j))) s fun t =>
      t.gpr = s.gpr ∧ t.kreg = s.kreg ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ (∀ r, t.vy r = s.vy r) ∧
      (∀ j, j < n → sl t.mem (t.gpr .rdi) (STG + 32 * j) 256 = s.vy (nxr j)) ∧
      ∀ o m, m % 8 = 0 → o + m / 8 < 2 ^ 62 → (o + m / 8 ≤ STG ∨ STG + 32 * n ≤ o) →
        sl t.mem (t.gpr .rdi) o m = sl s.mem (s.gpr .rdi) o m
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ => rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine (stg_ok hF n (by omega)).mono fun t ⟨g, k, r, wr, v, hs, ho⟩ => ?_
    have hFt : FrameOk t := by unfold FrameOk; rw [wr, g]; exact hF
    have e := store256_fr hFt (o := STG + 32 * n) (by simp only [STG, FRAME]; omega) (t.vy (nxr n))
    refine VG.X86_64.Steps.WP.cons e (WP.block_nil ?_)
    refine ⟨g, k, r, wr, v, fun j hj => ?_, fun o m hm hl hlo => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · show sl (t.mem.writeW _ _) (t.gpr .rdi) _ 256 = _
        rw [sl_write _ _ _ (by decide) (by simp only [STG]; omega) (by simp only [STG]; omega) (Or.inl (by omega))]
        exact hs j h
      · show sl (t.mem.writeW _ _) (t.gpr .rdi) _ 256 = _
        rw [sl_write_self256, v]
    · show sl (t.mem.writeW _ _) (t.gpr .rdi) _ _ = _
      rw [sl_write _ _ _ hm (by omega) (by simp only [STG]; omega) (by omega)]
      exact ho o m hm hl (by omega)

/-! ## `d`'s limbs to seven words -/

/-- `d`'s seven words from its limbs, the top one signed. -/
def WV (L : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => L 1 <<< 52 ||| L 0
  | 1 => L 1 >>> 12 ||| L 2 <<< 40
  | 2 => L 2 >>> 24 ||| L 3 <<< 28
  | 3 => L 3 >>> 36 ||| L 4 <<< 16
  | 4 => (L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56
  | 5 => L 6 >>> 8 ||| (L 7 - 0x8000000000000) <<< 44
  | _ => (L 7 - 0x8000000000000).sshiftRight 20

theorem wdc_ok {s : State} (hF : FrameOk s) {L : Nat → BitVec 64}
    (hL : ∀ j, j < 8 → sl s.mem (s.gpr .rdi) (STG + 32 * j + 16) 64 = L j)
    (hb : sl s.mem (s.gpr .rdi) BIASC 64 = 0x8000000000000) :
    WP isa (.block wdc) s fun t => (∀ i, i < 7 → t.gpr (w i) = WV L i) ∧
      GKeep [.rax, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have q0 := fr_rw hF (o := STG + 32 * 0 + 16) (k := 8) (by decide)
  have q1 := fr_rw hF (o := STG + 32 * 1 + 16) (k := 8) (by decide)
  have q2 := fr_rw hF (o := STG + 32 * 2 + 16) (k := 8) (by decide)
  have q3 := fr_rw hF (o := STG + 32 * 3 + 16) (k := 8) (by decide)
  have q4 := fr_rw hF (o := STG + 32 * 4 + 16) (k := 8) (by decide)
  have q5 := fr_rw hF (o := STG + 32 * 5 + 16) (k := 8) (by decide)
  have q6 := fr_rw hF (o := STG + 32 * 6 + 16) (k := 8) (by decide)
  have q7 := fr_rw hF (o := STG + 32 * 7 + 16) (k := 8) (by decide)
  have qb := fr_rw hF (o := BIASC) (k := 8) (by decide)
  have e0 := hL 0 (by decide)
  have e1 := hL 1 (by decide)
  have e2 := hL 2 (by decide)
  have e3 := hL 3 (by decide)
  have e4 := hL 4 (by decide)
  have e5 := hL 5 (by decide)
  have e6 := hL 6 (by decide)
  have e7 := hL 7 (by decide)
  simp only [sl] at e0 e1 e2 e3 e4 e5 e6 e7 hb
  irun [wdc, dl, State.load64, ea_fr, q0, q1, q2, q3, q4, q5, q6, q7, qb, e0, e1, e2, e3, e4, e5, e6, e7, hb]
  refine ⟨fun i hi => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, WV]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h0, h1, h2, h3, h4, h5, h6, h7,
      ↓reduceIte]
  · simp only [restM_setReg, restM_arithFlags, restM_setFlags]

/-! ### The words' value -/

theorem WV_val (L : Nat → BitVec 64) (hL : ∀ j, j < 8 → (L j).toNat < 2 ^ 52) :
    (val7 fun i => (WV L i).toNat : Int) % (2 ^ 64) ^ 7 = V L % (2 ^ 64) ^ 7 := by
  have l0 := hL 0 (by decide); have l1 := hL 1 (by decide); have l2 := hL 2 (by decide)
  have l3 := hL 3 (by decide); have l4 := hL 4 (by decide); have l5 := hL 5 (by decide)
  have l6 := hL 6 (by decide); have l7 := hL 7 (by decide)
  have w0 : (WV L 0).toNat = (L 0).toNat + (L 1).toNat * 2 ^ 52 % 2 ^ 64 := by
    show (L 1 <<< 52 ||| L 0).toNat = _
    rw [or_disj _ _ 52 l0 (by rw [shl_toNat]; exact ⟨(L 1).toNat % 2 ^ 12, by omega⟩), shl_toNat]; omega
  have w1 : (WV L 1).toNat = (L 1).toNat / 2 ^ 12 + (L 2).toNat * 2 ^ 40 % 2 ^ 64 := by
    show (L 1 >>> 12 ||| L 2 <<< 40).toNat = _
    rw [or_disj' _ _ 40 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(L 2).toNat % 2 ^ 24, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w2 : (WV L 2).toNat = (L 2).toNat / 2 ^ 24 + (L 3).toNat * 2 ^ 28 % 2 ^ 64 := by
    show (L 2 >>> 24 ||| L 3 <<< 28).toNat = _
    rw [or_disj' _ _ 28 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(L 3).toNat % 2 ^ 36, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w3 : (WV L 3).toNat = (L 3).toNat / 2 ^ 36 + (L 4).toNat * 2 ^ 16 % 2 ^ 64 := by
    show (L 3 >>> 36 ||| L 4 <<< 16).toNat = _
    rw [or_disj' _ _ 16 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(L 4).toNat % 2 ^ 48, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w4 : (WV L 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 + (L 6).toNat * 2 ^ 56 % 2 ^ 64 := by
    show ((L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56).toNat = _
    have i : (L 4 >>> 48 ||| L 5 <<< 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 := by
      rw [or_disj' _ _ 4 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(L 5).toNat % 2 ^ 60, by omega⟩),
        shl_toNat, shr_toNat]; omega
    rw [or_disj' _ _ 56 (by rw [i]; omega) (by rw [shl_toNat]; exact ⟨(L 6).toNat % 2 ^ 8, by omega⟩), i, shl_toNat]
    omega
  have t7 : (L 7 - 0x8000000000000).toNat = ((L 7).toNat + 2 ^ 64 - 2 ^ 51) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, show (0x8000000000000 : BitVec 64).toNat = 2 ^ 51 from rfl]; omega
  have i7 : (L 7 - 0x8000000000000).toInt = (L 7).toNat - 2 ^ 51 := by
    rw [BitVec.toInt_eq_toNat_cond, t7]; split <;> omega
  have w5 : (WV L 5).toNat = (L 6).toNat / 2 ^ 8 + (L 7 - 0x8000000000000).toNat * 2 ^ 44 % 2 ^ 64 := by
    show (L 6 >>> 8 ||| (L 7 - 0x8000000000000) <<< 44).toNat = _
    rw [or_disj' _ _ 44 (by rw [shr_toNat]; omega)
      (by rw [shl_toNat]; exact ⟨(L 7 - 0x8000000000000).toNat % 2 ^ 20, by omega⟩), shl_toNat, shr_toNat]; omega
  have w6 : ((WV L 6).toNat : Int) % 2 ^ 64 = (((L 7).toNat : Int) - 2 ^ 51) / 2 ^ 20 % 2 ^ 64 := by
    show (((L 7 - 0x8000000000000).sshiftRight 20).toNat : Int) % 2 ^ 64 = _
    rw [sar_toNat, i7]
  rw [t7] at w5
  unfold val7 V
  simp only [LIn.val8]
  have := (WV L 6).isLt
  push_cast
  omega

/-! ## The end: the registers restored, `rdi` back at the working space -/

theorem endc_ok (C : Cfg) {s : State} (hF : FrameOk s) (hfb : C.fb < 2 ^ 31) :
    WP isa (.block (endc C)) s fun t =>
      t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      GKeep [.rbx, .r12, .r13, .r15, .rdi, .rax] s t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have q1 := fr_rw hF (o := SAV) (k := 8) (by decide)
  have q2 := fr_rw hF (o := SAV + 8) (k := 8) (by decide)
  have q3 := fr_rw hF (o := SAV + 16) (k := 8) (by decide)
  have q4 := fr_rw hF (o := SAV + 24) (k := 8) (by decide)
  irun [endc, State.load64, ea_fr, q1, q2, q3, q4, VOp.exec, State.setK]
  refine ⟨rfl, rfl, rfl, rfl, by rw [sx_fb hfb], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h1, h2, h3, h4, h5, h6, ↓reduceIte]

end VG.Proof.Weierstrass.X86_64.Inv52

/-!
# The P-384 IFMA inversion on x86-64: the start, whole

Each chunk of the start keeps what it does not write (`Fr`): the registers
outside a list, the slots, vector registers and masks outside a set. Chained
(`Fr.trans`), they carry each chunk's values to the end of the start, where
the first pass's precondition holds (`startW_ok`).
-/

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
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
    (hw : Frame [area s] s.mem t.mem) : SK base Z s t :=
  ⟨by rw [hg], by rw [hg], congrArg (fun x => x.2.2.2.2.2.2.2.1) hr, restM_wr hr, hw⟩

/-! ## Each chunk as a frame -/

/-- The slots `hdrA` writes. -/
def wA (o : Nat) : Bool :=
  decide (o = K60 ∨ o = CNT ∨ o = BIASC ∨ o = SAV ∨ o = SAV + 8 ∨ o = SAV + 16 ∨ o = SAV + 24)

def vV (r : VReg) : Bool := decide (r = MASKV ∨ r = BIASV ∨ r = MINVV ∨ r = ZERO)

def wD (o : Nat) : Bool := decide (STG ≤ o ∧ o < STG + 32)

def wM (o : Nat) : Bool := decide (MV ≤ o ∧ o < MV + 256)

def wL (l o : Nat) : Bool := (List.range 8).any fun j => decide (o = STG + 32 * j + 8 * l)

def vE (r : VReg) : Bool := (List.range 8).any fun j => decide (r = xr j)

def wC (o : Nat) : Bool := decide (ND ≤ o ∧ o < NC + 32)

def wW (o : Nat) : Bool := decide (o = FH ∨ o = G0 ∨ o = GH)

theorem wL_iff {l o : Nat} (h : wL l o = false) : ∀ j, j < 8 → o ≠ STG + 32 * j + 8 * l := by
  intro j hj e
  simp only [wL, List.any_eq_false, List.mem_range, decide_eq_true_eq] at h
  exact h j hj e

theorem vE_iff {r : VReg} (h : vE r = false) : ∀ j, j < 8 → r ≠ xr j := by
  intro j hj e
  simp only [vE, List.any_eq_false, List.mem_range, decide_eq_true_eq] at h
  exact h j hj e

theorem frD {base : Addr} {Z : Nat} {s t : State} (hg : t.gpr = s.gpr) (hd : t.rd = s.rd) (hw : t.wr = s.wr)
    (hk : t.kreg = s.kreg) (hws : Frame [area s] s.mem t.mem)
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
    (hW : ∀ j, j < 8 → ∀ k, k < 4 → W (MV + 32 * j + 8 * k) = false) :
    ∀ j k, j < 8 → k < 4 →
      sl t.mem (s.gpr .rdi) (MV + 32 * j + 8 * k) 64 = sl s.mem (s.gpr .rdi) (MV + 32 * j + 8 * k) 64 :=
  fun j k hj hk => h.ks _ (by simp only [MV]; omega) (by simp only [MV, FRAME]; omega) (hW j hj k hk)

theorem dj6_of {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {b : Nat} (hb : b + 48 ≤ Z)
    (h : b + 48 ≤ C.fb ∨ C.fb + FRAME ≤ b) : Dj6 (s.gpr .rdi) base b :=
  fun i hi => dj_of hs (by omega) (by omega)

/-! ## The first pass's words -/

/-- The lanes' limbs at the start: `m`, `x`, `0`, `st`. -/
def laneW (C : Cfg) (m : Mem) (base : Addr) (k j : Nat) : BitVec 64 :=
  if k = 0 then limbV (Wb m base C.mo) j else if k = 1 then limbV (Wb m base C.x) j
  else if k = 2 then 0 else limbV (Wb m base C.st) j

/-- The top limb biased by `2^51`. -/
def bl (j : Nat) (v : BitVec 64) : BitVec 64 := if j = 7 then v + 0x8000000000000 else v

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

theorem kmovw15 : ∀ k, k < 4 → (kmovw 15).getLsbD k = true := by decide
theorem kmovw0 : ∀ k, k < 4 → (kmovw 0).getLsbD k = false := by decide

/-- What the start leaves: the first pass's precondition, the count, the saved registers, and
the working space's words apart from the working area as they were. -/
def StartPost (C : Cfg) (base : Addr) (Z : Nat) (s0 t : State) : Prop :=
  WS C t base Z ∧ t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧ PassPre (P0 C s0.mem base) t ∧
    sl t.mem (t.gpr .rdi) CNT 64 = (BitVec.ofNat 32 C.passes).signExtend 64 ∧
    t.gpr .rbp = s0.gpr .rbp ∧ sl t.mem (t.gpr .rdi) SAV 64 = s0.gpr .rbx ∧
    sl t.mem (t.gpr .rdi) (SAV + 8) 64 = s0.gpr .r12 ∧ sl t.mem (t.gpr .rdi) (SAV + 16) 64 = s0.gpr .r13 ∧
    sl t.mem (t.gpr .rdi) (SAV + 24) 64 = s0.gpr .r15 ∧ sl t.mem (t.gpr .rdi) BIASC 64 = 0x8000000000000 ∧
    (∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) → wd t.mem base d = wd s0.mem base d) ∧
    Frame [area t] s0.mem t.mem

theorem add7_ok (t : State) :
    WP isa (.block [ebin .vpaddq (xr 7) (xr 7) BIASV]) t fun t' =>
      VSet t t' (xr 7) fun k => qv t (xr 7) k + qv t BIASV k := by
  apply WP.of_runBlock
  exact ⟨_, by simp only [ebin, runBlock_cons, runStep_some, runBlock_nil, ex_eop], vs_add t (xr 7) (xr 7) BIASV⟩

theorem frVSet {base : Addr} {Z : Nat} {s t : State} {d : VReg} {f : Nat → BitVec 64} (h : VSet s t d f) :
    Fr base Z [] (fun _ => false) (fun r => decide (r = d)) (fun _ => false) s t := by
  have vk := h.keep
  exact ⟨⟨by rw [vk.gpr], by rw [vk.gpr], vk.rd, vk.wr, fun _ _ => by rw [vk.mem]⟩, fun _ _ => by rw [vk.gpr],
    fun _ _ _ _ => by rw [vk.mem], fun r k hr hk => h.qv_other (of_decide_eq_false hr) hk, fun _ _ => by rw [vk.kreg]⟩

/-- The start: from `rdi` at the working space, the first pass's precondition. -/
theorem startW_ok (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi : C.minv + 8 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv) :
    WP isa (.block (start C)) s0 (StartPost C base Z s0) := by
  rw [start_eq, List.append_assoc, WP.block_append_iff]
  refine (adi_ok C hdi hw hn hZ hfb).mono fun t1 ⟨hs1, g1, r1, m1⟩ => ?_
  rw [WP.block_append_iff]
  refine (hdrA_ok C hs1).mono fun t2 ⟨k2, r2, g2, h15, sK60, sSAV, sS8, sS16, sS24, sBI, sCNT, kp2⟩ => ?_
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
  refine (mv_ok C hs4 h154 hmo (dj6_of hs4 hmo amo)).mono fun t5 ⟨k5, r5, g5, mv5, kp5⟩ => ?_
  have FM : Fr base Z [.rax, .rdx] wM (fun _ => false) (fun _ => false) t4 t5 :=
    Fr.ofRestM k5 g5 r5 fun o h8 ho hW => kp5 o h8 ho (by
      simp only [wM, decide_eq_false_iff_not, not_and, Nat.not_lt] at hW; simp only [MV] at hW ⊢; omega)
  have hs5 : WS C t5 base Z := k5.scr hs4
  have h155 : t5.gpr .r15 = MASK52 := (g5 .r15 (by decide)).trans h154
  rw [WP.block_append_iff]
  refine (ln_ok C hs5 h155 (l := 0) (by decide) hmo (dj6_of hs5 hmo amo)).mono fun t6 ⟨k6, r6, g6, ln6, kp6⟩ => ?_
  have FL0 : Fr base Z [.rax, .rdx] (wL 0) (fun _ => false) (fun _ => false) t5 t6 :=
    Fr.ofRestM k6 g6 r6 fun o h8 ho hW => kp6 o h8 ho (wL_iff hW)
  have hs6 : WS C t6 base Z := k6.scr hs5
  have h156 : t6.gpr .r15 = MASK52 := (g6 .r15 (by decide)).trans h155
  rw [WP.block_append_iff]
  refine (ln_ok C hs6 h156 (l := 1) (by decide) hx (dj6_of hs6 hx ax)).mono fun t7 ⟨k7, r7, g7, ln7, kp7⟩ => ?_
  have FL1 : Fr base Z [.rax, .rdx] (wL 1) (fun _ => false) (fun _ => false) t6 t7 :=
    Fr.ofRestM k7 g7 r7 fun o h8 ho hW => kp7 o h8 ho (wL_iff hW)
  have hs7 : WS C t7 base Z := k7.scr hs6
  have h157 : t7.gpr .r15 = MASK52 := (g7 .r15 (by decide)).trans h156
  rw [WP.block_append_iff]
  refine (ln_ok C hs7 h157 (l := 3) (by decide) hst (dj6_of hs7 hst ast)).mono fun t8 ⟨k8, r8, g8, ln8, kp8⟩ => ?_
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
  refine (add7_ok t10).mono fun t11 hv11 => ?_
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
  have W6 : ∀ (t : State) {G : List Reg} {W : Nat → Bool} {V : VReg → Bool} {K : KReg → Bool},
      Fr base Z G W V K t1 t → ∀ b, b + 48 ≤ Z → (b + 48 ≤ C.fb ∨ C.fb + FRAME ≤ b) →
        ∀ i, i < 6 → Wb t.mem base b i = Wb s0.mem base b i := fun t _ _ _ _ Q b hb h i _ =>
    wsT Q (b + 8 * i) (by omega) (by omega)
  have wmo12 := wsT Q12 C.mo (by omega) (by omega)
  have wx12 := wsT Q12 C.x (by omega) (by omega)
  have xne : ∀ j, j < 8 → j ≠ 7 → xr j ≠ xr 7 := by decide
  have lanes : ∀ j k, j < 8 → k < 4 →
      sl t9.mem (t9.gpr .rdi) (STG + 32 * j + 8 * k) 64 = laneW C s0.mem base k j := by
    intro j k hj hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · have P6 := FL1.trans (FL3.trans FZ)
      rw [P6.sk.rdi, P6.ksJ (b := STG) (c := 8 * 0) (by decide) j hj, FL0.sk.rdi, ln6 j hj,
        limbV_congr (W6 t5 Q5 C.mo hmo amo)]
      simp only [laneW, ↓reduceIte]
    · have P7 := FL3.trans FZ
      rw [P7.sk.rdi, P7.ksJ (b := STG) (c := 8 * 1) (by decide) j hj, FL1.sk.rdi, ln7 j hj,
        limbV_congr (W6 t6 Q6 C.x hx ax)]
      simp only [laneW, Nat.one_ne_zero, ↓reduceIte]
    · rw [FZ.sk.rdi]
      exact (zr9 j hj).trans (by simp only [laneW, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one])
    · rw [FZ.sk.rdi, FZ.ksJ (b := STG) (c := 8 * 3) (by decide) j hj, FL3.sk.rdi, ln8 j hj,
        limbV_congr (W6 t7 Q7 C.st hst ast)]
      simp only [laneW, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff]
  have e2 : t2.gpr .rdi = t1.gpr .rdi := FA.sk.rdi
  refine ⟨T1.sk.scr hs1, T1.sk.rsp.trans (g1 .rsp (by decide)),
    T1.sk.rd.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) r1),
    T1.sk.wr.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) r1), ⟨?_, fun k hk => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, fun d hd h => wsT T1 d hd h, frame_area T1.sk.rdi.symm (m1 ▸ T1.sk.fr)⟩
  · refine ⟨(T1.sk.scr hs1).frame, rfl, ?_, ?_, ?_, ?_, trivial⟩
    · rw [e12, wmo12]; rfl
    · rw [FW.sk.rdi, sG0, wx12]; rfl
    · rw [FW.sk.rdi, sFH, wmo12]; rfl
    · rw [FW.sk.rdi, sGH, wx12]; rfl
  · have biasV10 : qv t10 BIASV k = 0x8000000000000 := by
      rw [← T10.kv BIASV k (by decide) hk, T3.kv BIASV k (by decide) hk]; exact (cv3 k hk).2.1
    have wW8 : ∀ o, ND ≤ o → wW o = false := fun o h => by
      simp only [ND] at h
      exact decide_eq_false (by simp only [FH, G0, GH]; omega)
    refine ⟨by rw [T3.kv MASKV k (by decide) hk]; exact (cv3 k hk).1,
      by rw [T3.kv ZERO k (by decide) hk]; exact (cv3 k hk).2.2.2,
      by rw [T3.kv MINVV k (by decide) hk, (cv3 k hk).2.2.1, wsT FA C.minv hmi ami]; rfl,
      by rw [T4.kv DEV k (by decide) hk, dev4 k hk]; rfl,
      by rw [T3.kv BIASV k (by decide) hk]; exact (cv3 k hk).2.1,
      by rw [kr13, k1_12]; exact kmovw15 k hk,
      by rw [kr13, k2_12]; exact kmovw0 k hk, ?_, ?_, fun j hj => ⟨?_, ?_⟩⟩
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
    · have hx13 : qv t13 (xr j) k = qv t11 (xr j) k := T11.kv (xr j) k rfl hk
      by_cases hj7 : j = 7
      · subst hj7
        rw [hx13, hv11.qv_hit hk, xv10 7 k (by decide) hk, biasV10, lanes 7 k hj hk]
        rfl
      · rw [hx13, hv11.qv_other (xne j hj hj7) hk, xv10 j k hj hk, lanes j k hj hk]
        simp only [P0, U0, bl, hj7, ↓reduceIte]
    · rw [qword256, sl_quad _ _ _ hk, T5.sk.rdi, T5.ksM (by decide) j k hj hk, FM.sk.rdi, mv5 j k hj hk]
      show limbV (Wb t4.mem base C.mo) j = _
      rw [limbV_congr (W6 t4 Q4 C.mo hmo amo)]
      rfl
  · refine ⟨rotOkI, e10, ?_⟩
    have k60 : sl t13.mem (t13.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat) := by
      rw [T2.sk.rdi, T2.ks K60 (by decide) (by decide) (by decide), e2]; exact sK60
    show (⟨t13.gpr .r9, t13.gpr .rbx, t13.gpr .r11⟩ : Regs Word) = (P0 C s0.mem base).w
    rw [e9, ebx, ebp, wmo12, wx12, ← FW.ks K60 (by decide) (by decide) (by decide), ← FW.sk.rdi, k60]; rfl
  · rw [T2.sk.rdi, T2.ks K60 (by decide) (by decide) (by decide), e2]; exact sK60
  · rw [T2.sk.rdi, T2.ks CNT (by decide) (by decide) (by decide), e2]; exact sCNT
  · rw [T1.gk .rbp (by decide), g1 .rbp (by decide)]
  · rw [T2.sk.rdi, T2.ks SAV (by decide) (by decide) (by decide), e2, sSAV, g1 .rbx (by decide)]
  · rw [T2.sk.rdi, T2.ks (SAV + 8) (by decide) (by decide) (by decide), e2, sS8, g1 .r12 (by decide)]
  · rw [T2.sk.rdi, T2.ks (SAV + 16) (by decide) (by decide) (by decide), e2, sS16, g1 .r13 (by decide)]
  · rw [T2.sk.rdi, T2.ks (SAV + 24) (by decide) (by decide) (by decide), e2, sS24, g1 .r15 (by decide)]
  · rw [T2.sk.rdi, T2.ks BIASC (by decide) (by decide) (by decide), e2]; exact sBI

/-! ## The first pass's invariant -/

section Int
local notation "word" => VG.Proof.Divstep52.word

theorem val8_bias (a : Nat → Int) (c : Int) :
    LIn.val8 (fun j => a j + if j = 7 then c else 0) = LIn.val8 a + (2 ^ 52) ^ 7 * c := by
  simp only [LIn.val8, ↓reduceIte, add_zero, Nat.reduceEqDiff]
  ring

theorem bl_toNat (v : BitVec 64) (j : Nat) (h : j = 7 → v.toNat < 2 ^ 51) :
    (bl j v).toNat = v.toNat + if j = 7 then 2 ^ 51 else 0 := by
  unfold bl
  split
  · rename_i hj
    have := h hj
    rw [BitVec.toNat_add, show (0x8000000000000 : BitVec 64).toNat = 2 ^ 51 from rfl]; omega
  · rfl

theorem rep_limbV (w : Nat → BitVec 64) {X : Int} (h : (val6 fun i => (w i).toNat : Int) = X) :
    Rep (fun j => bl j (limbV w j)) X := by
  have e : ∀ j, ((bl j (limbV w j)).toNat : Int) = (limbV w j).toNat + if j = 7 then 2 ^ 51 else 0 := fun j => by
    rw [bl_toNat _ _ fun hj => hj ▸ by have := limbV7_lt w; omega]; push_cast; rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [bl_toNat _ _ fun hj => hj ▸ by have := limbV7_lt w; omega]
    have := limbV_lt w j
    have := limbV7_lt w
    split <;> rename_i h7 <;> [subst h7; skip] <;> omega
  · unfold V
    simp only [e]
    rw [limbV_val, h]

theorem rep_zero : Rep (fun j => bl j 0) 0 := by
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [bl_toNat _ _ fun _ => by decide]; split <;> decide
  · unfold V
    rw [show (fun j => ((bl j (0 : BitVec 64)).toNat : Int)) = fun j => (0 : Int) + if j = 7 then 2 ^ 51 else 0
      from funext fun j => by rw [bl_toNat _ _ fun _ => by decide]; push_cast; rfl, val8_bias]
    simp only [LIn.val8]; norm_num

theorem neg_word (w : BitVec 64) {M : Int} (h : (M - w.toNat) % 2 ^ 64 = 0) : 0 - w = word (-M) := by
  apply BitVec.eq_of_toNat_eq
  have := VG.Proof.Divstep52.word_toNat (-M)
  have := w.isLt
  rw [BitVec.toNat_sub]
  zify [show (0 : BitVec 64).toNat = 0 from rfl]
  omega

theorem val6_mod (w : Nat → BitVec 64) : ((val6 fun i => (w i).toNat : Int) - (w 0).toNat) % 2 ^ 64 = 0 := by
  unfold val6; push_cast; omega

theorem val6_nonneg (w : Nat → Nat) : (0 : Int) ≤ val6 w := Int.natCast_nonneg _

/-- The first pass's words hold `-m`, `-x` and the lanes `m`, `x`, `0`, `st`, with the matrix `-2^52`. -/
theorem P0_inv (C : Cfg) (m : Mem) (base : Addr) {M x st B : Int}
    (hM : (val6 fun i => (Wb m base C.mo i).toNat : Int) = M) (hx : (val6 fun i => (Wb m base C.x i).toNat : Int) = x)
    (hst : (val6 fun i => (Wb m base C.st i).toNat : Int) = st) (hxM : x ≤ M) (hB : st ≤ B)
    (hmi : (wd m base C.minv).toNat * (wd m base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1) :
    PInv M x st B (P0 C m base) (VG.Proof.Divstep52.start (-M) (-x)) := by
  have M0 : 0 ≤ M := hM ▸ val6_nonneg _
  have x0 : 0 ≤ x := hx ▸ val6_nonneg _
  have s0 : 0 ≤ st := hst ▸ val6_nonneg _
  have own_ : ∀ k, own ⟨-2 ^ 52, 0, 0, -2 ^ 52⟩ k = -2 ^ 52 := fun k => by unfold own; split <;> rfl
  have acr_ : ∀ k, across ⟨-2 ^ 52, 0, 0, -2 ^ 52⟩ k = 0 := fun k => by unfold across; split <;> rfl
  have nM : 0 - wd m base C.mo = word (-M) := neg_word _ (hM ▸ val6_mod (Wb m base C.mo))
  have nx : 0 - wd m base C.x = word (-x) := neg_word _ (hx ▸ val6_mod (Wb m base C.x))
  refine ⟨fun k => match k with | 0 => M | 1 => x | 2 => 0 | _ => st, ⟨-2 ^ 52, 0, 0, -2 ^ 52⟩,
    fun k hk => ⟨fun j _ => limbV_lt _ j, ?_, rfl, fun h2 => ?_, fun h2 => ⟨?_, ?_⟩⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨by norm_num, by norm_num⟩, fun k _ => ⟨by rw [own_]; rfl, by rw [acr_]; rfl, by rw [own_]; rfl,
        by rw [acr_]; rfl⟩⟩, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨-st, by show 0 * x - st * M = M * -st; ring⟩, ⟨0, by show st * x - st * x = M * 0; ring⟩, ?_,
    fun hx0 => ⟨hx0, dvd_zero _, rfl, rfl⟩⟩
  · have := limbV_val (Wb m base C.mo)
    rw [val8_bias] at this
    show LIn.val8 (fun j => ((limbV (Wb m base C.mo) j).toNat : Int)) = M
    linarith
  · simp only [P0, U0]; exact ite_eq_left_iff.mpr fun h => absurd h2 h
  · simp only [P0, U0]; exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
  · show (wd m base C.minv &&& MASK52).toNat % 2 ^ 52 * (limbV (Wb m base C.mo) 0).toNat % 2 ^ 52 = 2 ^ 52 - 1
    rw [MASK52, mask52_toNat, show limbV (Wb m base C.mo) 0 = wd m base (C.mo + 8 * 0) &&& 0xfffffffffffff from rfl,
      mask52_toNat, Nat.mul_zero, Nat.add_zero, Nat.mod_mod, ← Nat.mul_mod, hmi]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact rep_limbV _ hM
    · exact rep_limbV _ hx
    · exact rep_zero
    · exact rep_limbV _ hst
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

end VG.Proof.Weierstrass.X86_64.Inv52

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-! ## Integer facts of the finish -/

/-- The sign of `f = ±1` is bit 1 of its low limb. -/
theorem rep_bit {l : Nat → BitVec 64} {f : Int} (h : Rep l f) (hf : f = 1 ∨ f = -1) :
    ((l 0).toNat / 2 % 2 = 1 ↔ f = -1) := by
  obtain ⟨hl, hv⟩ := h
  have e : V l = ((l 0).toNat : Int) + 2 ^ 52 * (((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) +
      2 ^ 52 * (((l 3).toNat : Int) + 2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) +
      2 ^ 52 * (((l 6).toNat : Int) + 2 ^ 52 * ((l 7).toNat : Int))))))) - (2 ^ 52) ^ 7 * 2 ^ 51 := by
    simp only [V, LIn.val8]
  have h0 := hl 0 (by decide)
  rw [hv] at e
  generalize ((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) + 2 ^ 52 * (((l 3).toNat : Int) +
      2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) + 2 ^ 52 * (((l 6).toNat : Int) +
      2 ^ 52 * ((l 7).toNat : Int)))))) = K at e
  omega

/-! ## The finish's update and stores: the working area only -/

theorem qword_sl (m : Mem) (p : Addr) (o : Nat) {k : Nat} (hk : k < 4) :
    qword256 (sl m p o 256) k = sl m p (o + 8 * k) 64 := by
  rw [qword256, show 64 * k = 8 * (8 * k) by omega, sl, sl, ← Offset.add_add]
  exact readW_extract _ _ (k := 8 * k) (n := 8) (by omega)

/-- The last update and its limbs stored, writing only the working area. -/
theorem fs_ok (U : UIn) {s : State} (hF : FrameOk s) (hB : Base U s) :
    WP isa (.block ((updStart ++ (List.range 8).flatMap (updLimb true)) ++ stg)) s fun t =>
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Frame [area s] s.mem t.mem ∧
      (∀ j, j < 8 → ∀ k, k < 4 → sl t.mem (s.gpr .rdi) (STG + 32 * j + 8 * k) 64 = U.outW j k) ∧
      ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) → (o + n / 8 ≤ STG ∨ STG + 256 ≤ o) →
        sl t.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := by
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area s]) :=
    ⟨area s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area, FRAME]; omega⟩
  have hB' : Base U (s.withRegions (s.rd ++ s.wr) [area s]) := hB.of (fun _ => rfl) rfl fun _ _ _ => rfl
  have inner : WP isa (.block ((updStart ++ (List.range 8).flatMap (updLimb true)) ++ stg))
      (s.withRegions (s.rd ++ s.wr) [area s]) fun t =>
      t.gpr = s.gpr ∧ (∀ j, j < 8 → ∀ k, k < 4 → sl t.mem (s.gpr .rdi) (STG + 32 * j + 8 * k) 64 = U.outW j k) ∧
      ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) →
        (o + n / 8 ≤ STG ∨ STG + 256 ≤ o) → sl t.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := by
    rw [WP.block_append_iff]
    refine (fupd_ok U hF' hB').mono fun t1 ⟨_, p1, v1⟩ => ?_
    refine (stg_ok (v1.frame hF') 8 (by decide)).mono fun t ⟨g, _, _, _, hv, hs, hm⟩ => ?_
    have gt : t.gpr = s.gpr := by rw [g, v1.1]; rfl
    refine ⟨gt, fun j hj k hk => ?_, fun o n a b c d => ?_⟩
    · have e := hs j hj
      rw [gt] at e
      rw [← qword_sl _ _ _ hk, e, ← (p1 k hk).2.2.1 j hj]
      rfl
    · have e := hm o n a b (by simp only [STG] at d ⊢; omega)
      rw [gt, v1.1] at e
      rw [e]
      have e2 := v1.2.2.2.2 o n a b c
      rw [v1.1] at e2
      exact e2
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area s]) inner
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hg, hj, hm⟩ => ⟨hg, hr, hw, hf, hj, hm⟩

theorem Wb_frame {s : State} {m m' : Mem} (h : Frame [area s] m m') {base : Addr} {C : Cfg} {Z : Nat}
    (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (i : Nat) (hi : i < 6) :
    Wb m' base C.mo i = Wb m base C.mo i :=
  wd_frameA h (dj_of hs (by omega) (by omega))

theorem val6_frame {s : State} {m m' : Mem} (h : Frame [area s] m m') {base : Addr} {C : Cfg} {Z : Nat}
    (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) :
    val6 (fun i => (Wb m' base C.mo i).toNat) = val6 (fun i => (Wb m base C.mo i).toNat) := by
  simp only [val6, Wb_frame h hs hmo amo 0 (by decide), Wb_frame h hs hmo amo 1 (by decide),
    Wb_frame h hs hmo amo 2 (by decide), Wb_frame h hs hmo amo 3 (by decide), Wb_frame h hs hmo amo 4 (by decide),
    Wb_frame h hs hmo amo 5 (by decide)]

theorem finish_eq' (C : Cfg) : finish C = ((updStart ++ (List.range 8).flatMap (updLimb true)) ++ stg) ++
    (wdc ++ (ngc ++ (a32 C ++ (rdc C ++ (csc C ++ endc C))))) := by
  simp only [finish_eq, List.append_assoc]

/-- The finish: from the last pass's lanes, `±d / 2^19 mod m` to `[out]`. -/
theorem fin_ok (C : Cfg) {P : PIn} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hP : PassPre P s)
    (hb : sl s.mem (s.gpr .rdi) BIASC 64 = 0x8000000000000) {f D : Int} (hf : Rep (fun j => P.U.outW j 0) f)
    (hD : Rep (fun j => P.U.outW j 2) D) {M : Nat} (hMv : val6 (fun i => (Wb s.mem base C.mo i).toNat) = M)
    (hDb : |D| < 31 * M) (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6)
    (hmi : (wd s.mem base C.minv).toNat * (wd s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z) (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) :
    WP isa (.block (finish C)) s fun t =>
      t.gpr .rbp = s.gpr .rbp ∧ t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      t.gpr .rsp = s.gpr .rsp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ x, (∀ r ∈ [area s], ¬ r.Contains x 1) →
        (VG.Proof.Mont.ofs base x < C.out ∨ C.out + 48 ≤ VG.Proof.Mont.ofs base x) → t.mem x = s.mem x) ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      ((f = 1 ∨ f = -1) → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 - f * D) ∧
      ((M : Int) ∣ D → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) := by
  have hF : FrameOk s := hs.frame
  rw [finish_eq', WP.block_append_iff]
  refine (fs_ok P.U hF hP.2.1).mono fun t1 ⟨g1, rd1, wr1, fr1, sj1, so1⟩ => ?_
  have hs1 := hs.of (by rw [g1]) wr1
  have hF1 := hs1.frame
  have di1 : t1.gpr .rdi = s.gpr .rdi := by rw [g1]
  rw [WP.block_append_iff]
  refine (wdc_ok hF1 (L := fun j => P.U.outW j 2) (fun j hj => by rw [di1]; exact sj1 j hj 2 (by decide))
    (by rw [di1, so1 BIASC 64 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))]; exact hb)).mono
    fun t2 ⟨w2, g2, r2, m2⟩ => ?_
  have di2 : t2.gpr .rdi = s.gpr .rdi := by rw [g2 .rdi (by decide), di1]
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  have hF2 := hs2.frame
  rw [show ngc ++ (a32 C ++ (rdc C ++ (csc C ++ endc C))) =
      (ngcAt (fr STG) ++ (a32 C ++ (rdc C ++ csc C))) ++ endc C by simp only [ngc, List.append_assoc],
    WP.block_append_iff]
  have hl : t2.load64 (t2.ea (fr STG)) = some (P.U.outW 0 0) := by
    have q := fr_rw hF2 (o := STG) (k := 8) (by decide)
    have hf : sl t2.mem (t2.gpr .rdi) STG 64 = P.U.outW 0 0 := by
      rw [m2, di2, show STG = STG + 32 * 0 + 8 * 0 from rfl]; exact sj1 0 (by decide) 0 (by decide)
    simp only [sl] at hf
    simp only [State.load64, ea_fr, q, hf, ite_true]
  have hW2 : (W7 t2 : Int) % (2 ^ 64) ^ 7 = D % (2 ^ 64) ^ 7 := by
    have e : W7 t2 = val7 fun i => (WV (fun j => P.U.outW j 2) i).toNat := by
      simp only [W7, val7, w2 0 (by decide), w2 1 (by decide), w2 2 (by decide), w2 3 (by decide),
        w2 4 (by decide), w2 5 (by decide), w2 6 (by decide)]
    rw [e, WV_val _ hD.1, hD.2]
  have eM : val6 (fun i => (Wb t2.mem base C.mo i).toNat) = M := by
    rw [m2, val6_frame fr1 hs hmo amo, hMv]
  have eMi : wd t2.mem base C.minv = wd s.mem base C.minv := by
    rw [m2]; exact wd_frameA fr1 (dj_of hs hmi8 ami)
  have eM0 : wd t2.mem base C.mo = wd s.mem base C.mo := by
    rw [m2]; exact wd_frameA fr1 (dj_of hs (by omega) (by omega))
  refine (tail_ok C hs2.toWSB hl hW2 eM hDb hM0 hMo hM (by rw [eMi, eM0]; exact hmi) hmo hmi8 hout).mono
    fun t6 ⟨hR, hRv, hR0, o6, g6, r6⟩ => ?_
  have hs6 := hs2.of (g6 .rdi (by decide)) (restM_wr r6)
  refine (endc_ok C hs6.frame hfb).mono fun t ⟨b2, b3, b4, b5, b7, g7, m7, rd7, wr7⟩ => ?_
  have rr : ∀ {a b : State}, restM a = restM b → a.rd = b.rd := fun h => congrArg (fun x => x.2.2.2.2.2.2.2.1) h
  have di6 : t6.gpr .rdi = s.gpr .rdi := by rw [g6 .rdi (by decide), di2]
  have hz := hs.nowrap
  have hfZ := hs.fbZ
  have aout' : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out := aout
  have slk : ∀ o, (o + 8 ≤ X0 ∨ STG + 256 ≤ o) ∧ o + 8 ≤ FRAME →
      sl t6.mem (t6.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64 := fun o ho => by
    have ew : ∀ m : Mem, sl m (s.gpr .rdi) o 64 = VG.Proof.Mont.word m base (C.fb + o) := fun m => by
      rw [sl, hs.rdi, Offset.add_add]
    simp only [X0, STG, FRAME] at ho
    rw [di6, ew, o6.word (d := C.fb + o) (by simp only [FRAME] at aout' ⊢; omega)
      (by simp only [FRAME] at hfZ ⊢; omega), m2, ← ew,
      so1 o 64 (by decide) (by omega) (by simp only [X0]; omega) (by simp only [STG]; omega)]
  refine ⟨by rw [g7 .rbp (by decide), g6 .rbp (by decide), g2 .rbp (by decide), g1],
    by rw [b2, slk SAV (by decide)], by rw [b3, slk (SAV + 8) (by decide)],
    by rw [b4, slk (SAV + 16) (by decide)], by rw [b5, slk (SAV + 24) (by decide)], by rw [b7, di6], ?_, ?_, ?_,
    fun x hx ho => ?_, by rw [m7]; exact hR, fun h1 => ?_, fun hd => by rw [m7]; exact hR0 hd⟩
  · rw [g7 .rsp (by decide), g6 .rsp (by decide), g2 .rsp (by decide), g1]
  · rw [rd7, rr r6, rr r2, rd1]
  · rw [wr7, restM_wr r6, restM_wr r2, wr1]
  · rw [m7, o6 x ho, m2]
    exact fr1 x hx
  · rw [m7]
    have hb' := rep_bit hf h1
    rcases h1 with rfl | rfl
    · have : ¬ (P.U.outW 0 0).toNat / 2 % 2 = 1 := fun h => by have := hb'.mp h; omega
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv
    · have : (P.U.outW 0 0).toNat / 2 % 2 = 1 := hb'.mpr rfl
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv

/-! ## The whole code -/

/-- A byte apart from `[fb, fb + FRAME)` of the working space is apart from the working area. -/
theorem not_area {x base : Addr} {fb : Nat} (h : (x - base).toNat < fb ∨ fb + FRAME ≤ (x - base).toNat)
    (hfb : fb + FRAME ≤ 2 ^ 64) : ¬ (⟨base + BitVec.ofNat 64 fb, FRAME⟩ : Region).Contains x 1 := by
  simp only [Region.Contains, FRAME] at h hfb ⊢
  have := base.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- The code from `rdi` at the working space: `[out] = st / (x 2^19) mod m`, `0` for `x = 0`. -/
theorem val6_congr {m m' : Mem} {base : Addr} {o : Nat} (h : ∀ i, i < 6 → Wb m' base o i = Wb m base o i) :
    val6 (fun i => (Wb m' base o i).toNat) = val6 (fun i => (Wb m base o i).toNat) := by
  simp only [val6, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide)]

theorem code_ws (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) (hp1 : 18 ≤ C.passes) (hp2 : C.passes ≤ 28)
    {M x st : Nat} (hM : val6 (fun i => (Wb s0.mem base C.mo i).toNat) = M)
    (hxv : val6 (fun i => (Wb s0.mem base C.x i).toNat) = x)
    (hstv : val6 (fun i => (Wb s0.mem base C.st i).toNat) = st) (hxM : x < M) (hstM : st < M) (hMo : M % 2 = 1)
    (hMb : M < (2 ^ 64) ^ 6)
    (hmi : (wd s0.mem base C.minv).toNat * (wd s0.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1) :
    WP isa (code C) s0 fun t =>
      t.gpr .rbp = s0.gpr .rbp ∧ t.gpr .rbx = s0.gpr .rbx ∧ t.gpr .r12 = s0.gpr .r12 ∧
      t.gpr .r13 = s0.gpr .r13 ∧ t.gpr .r15 = s0.gpr .r15 ∧ t.gpr .rdi = s0.gpr .rdi ∧
      t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧
      Unch base [(C.fb, FRAME), (C.out, 48)] s0.mem t.mem ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      (x = 0 → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) ∧
      (Nat.gcd M x = 1 → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 * x - st) := by
  refine WP.seq ((startW_ok C hdi hw hn hZ hfb hmo hx hst hmi8 amo ax ast ami).mono fun t1 hp => ?_)
  obtain ⟨hs1, sp1, rd1, wr1, hP1, cnt1, bp1, sSAV, sS8, sS16, sS24, sBI, ws1, fs1⟩ := hp
  have hcnt : sl t1.mem (t1.gpr .rdi) CNT 64 = BitVec.ofNat 64 C.passes := by
    rw [cnt1]; exact sx_fb (by omega)
  refine WP.seq ((loop_frame _ (by omega) (by omega) hP1 hcnt).mono fun t2 ⟨hP2, k2, l2, rd2, wr2, fr2⟩ => ?_)
  have di21 : t2.gpr .rdi = t1.gpr .rdi := k2 .rdi pregs_rdi
  have hs2 : WS C t2 base Z := hs1.of di21 wr2
  have tw : ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) → wd t2.mem base d = wd s0.mem base d :=
    fun d hd h => by rw [wd_frameA fr2 (dj_of hs1 hd h)]; exact ws1 d hd h
  have twb : ∀ o, o + 48 ≤ Z → (o + 48 ≤ C.fb ∨ C.fb + FRAME ≤ o) → ∀ i, i < 6 →
      Wb t2.mem base o i = Wb s0.mem base o i := fun o ho h i hi => tw _ (by omega) (by omega)
  -- the integers
  have hM0 : 0 < M := by omega
  have I0 := P0_inv C s0.mem base (M := M) (x := x) (st := st) (B := M) (by exact_mod_cast hM)
    (by exact_mod_cast hxv) (by exact_mod_cast hstv) (by exact_mod_cast hxM.le) (by exact_mod_cast hstM.le) hmi
  have hM384 : (M : Int) < (2 ^ 64) ^ 6 := by exact_mod_cast hMb
  have c1 : ((2 : Int) ^ 64) ^ 6 * 64 ≤ (2 ^ 52) ^ 7 * 2 ^ 51 := by norm_num
  have hMM : (M : Int) + M < (2 ^ 52) ^ 7 * 2 ^ 51 := by linarith
  have hp : (C.passes : Int) * M ≤ 28 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hp2) (by positivity)
  obtain ⟨In, -, -⟩ := PInv.iter (M := M) (x := x) (c := st) (by positivity) (by exact_mod_cast hMo) hMM C.passes I0
    (by show (-(M : Int)) % 2 = 1; omega) (by simp only [VG.Proof.Divstep52.start, abs_zero]; omega)
    (by linarith)
  obtain ⟨D, E, hf, -, hD, -, -, -, hDb, -, td, -, hz⟩ := In.lanes (by positivity) (by exact_mod_cast hMo)
    (by linarith) hMM
  obtain ⟨-, hfa⟩ := final_state_neg (M := M) (x := x) (by exact_mod_cast hMo) (by positivity)
    (by exact_mod_cast hxM.le) (by rw [show (2 : Int) ^ 384 = (2 ^ 64) ^ 6 by rw [← pow_mul]]; exact hM384.le)
    (n := C.passes) (by omega)
  -- the finish
  have hb2 : sl t2.mem (t2.gpr .rdi) BIASC 64 = 0x8000000000000 := by
    rw [di21, l2 BIASC 64 (by decide) (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _, by decide⟩))]; exact sBI
  have hMv : val6 (fun i => (Wb t2.mem base C.mo i).toNat) = M := by rw [val6_congr (twb _ hmo amo), hM]
  have hmi2 : (wd t2.mem base C.minv).toNat * (wd t2.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    rw [tw _ hmi8 ami, tw _ (by omega) (by omega)]; exact hmi
  refine (fin_ok C hs2 hP2 hb2 hf hD hMv (by linarith) hM0 hMo hMb hmi2 hfb hmo hmi8 hout amo ami aout).mono
    fun t ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, v1, v2, v3⟩ => ?_
  have slt : ∀ o, (o + 8 ≤ CNT ∨ MV ≤ o) → o + 8 < 2 ^ 62 →
      sl t2.mem (t2.gpr .rdi) o 64 = sl t1.mem (t1.gpr .rdi) o 64 := fun o h h' => by
    rw [di21, l2 o 64 (by decide) (by omega) (by rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)])]
  refine ⟨by rw [b1, k2 .rbp (by decide), bp1], by rw [b2, slt SAV (by decide) (by decide), sSAV],
    by rw [b3, slt (SAV + 8) (by decide) (by decide), sS8], by rw [b4, slt (SAV + 16) (by decide) (by decide), sS16],
    by rw [b5, slt (SAV + 24) (by decide) (by decide), sS24], ?_, by rw [b7, k2 .rsp (by decide), sp1],
    by rw [b8, rd2, rd1], by rw [b9, wr2, wr1], fun y hy => ?_, v1, fun h0 => v3 ?_, fun hg => ?_⟩
  · rw [b6, di21, hs1.rdi, BitVec.add_sub_cancel, hdi]
  · have hA : ∀ r ∈ [area t1], ¬ r.Contains y 1 := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      unfold area
      rw [hs1.rdi]
      exact not_area (hy _ (List.mem_cons_self ..)) (by simp only [FRAME]; omega)
    have hA2 : ∀ r ∈ [area t2], ¬ r.Contains y 1 := by unfold area; rw [di21]; exact hA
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

theorem val6_wordsVal (m : Mem) (base : Addr) (o : Nat) :
    val6 (fun i => (Wb m base o i).toNat) = VG.Proof.Mont.wordsVal m base o 6 := by
  simp only [val6, Wb, wd, VG.Proof.Mont.wordsVal, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc,
    Nat.reduceMul, Nat.reduceAdd]

/-- An odd prime divides `2^k z` only through `z`. -/
theorem cancel_pow2' {m : Nat} (hpr : IsPrime m) (hm2 : 2 < m) {k : Nat} {z : Int} (h : (m : Int) ∣ 2 ^ k * z) :
    (m : Int) ∣ z := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 from rfl] at h
  rcases hpr.dvd_or_dvd h with h2 | hz
  · have := Nat.le_of_dvd (by decide) (hpr.dvd_of_dvd_pow h2)
    omega
  · exact Int.ofNat_dvd_left.mpr hz

/-- `acc x ≡ R²` (or `acc = 0` for `x = 0`) is `acc = x ^ (m - 2)` in Montgomery form. -/
theorem toM_of_dvd {m X acc R : Nat} [NeZero m] (hT : InvToM m) (hm2 : 2 < m) (hR : UnitMod m R)
    (hX : X < m) (h0 : X = 0 → acc = 0) (hcop : X ≠ 0 → Nat.Coprime X m)
    (hd : X ≠ 0 → (m : Int) ∣ (R : Int) ^ 2 - acc * X) :
    toM m R acc = toM m R X ^ (m - 2) := by
  by_cases hX0 : X = 0
  · subst hX0
    have hacc0 := h0 rfl
    exact hT (a := 0) (Cs := 0) (K := 0) (f := 0) hm2 hR (by omega) (fun _ => rfl)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (by rw [hacc0]; simp)
  · obtain ⟨k, hk⟩ := hd hX0
    obtain ⟨a0, -, ha0⟩ := Nat.exists_mul_mod_eq_one_of_coprime (k := m) (n := X) (hcop hX0) (by omega)
    obtain ⟨q, hq⟩ : ∃ q : Int, (X : Int) * a0 = 1 + m * q := ⟨(X * a0 / m : Nat), by
      have := Nat.mod_add_div (X * a0) m; rw [ha0] at this
      have h' : ((X * a0 : Nat) : Int) = ((1 + m * (X * a0 / m) : Nat) : Int) := by rw [this]
      push_cast at h'; exact h'⟩
    refine hT (a := a0) (Cs := R ^ 3) (K := 1) (f := 1) hm2 hR hX (fun h => absurd h hX0) (fun _ => ?_)
      (fun _ => ?_) ?_
    · have h' : (((X * a0 % m : Nat) : Int)) = 1 := by rw [ha0]; rfl
      push_cast at h' ⊢
      rw [Int.one_mul, Int.mul_one, h', Int.emod_eq_of_lt (by omega) (by omega)]
    · push_cast; rw [Int.one_mul, Int.one_mul]
    · have h' : ((acc * R : Nat) : Int) % m = ((a0 * R ^ 3 : Nat) : Int) % m := by
        refine Int.modEq_iff_dvd.mpr ⟨R * (acc * q + a0 * k), ?_⟩
        push_cast
        linear_combination ((R : Int) * a0) * hk + ((R : Int) * acc) * hq
      exact_mod_cast h'

/-- The IFMA inversion is sound for every prime modulus. -/
theorem invSoundsI : InvSoundsI := by
  intro m _ hpr C base size hL h364 hR s hs hmo hx hst hmi
  have hm2 : 2 < m := by omega
  have hodd : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  have hMb : m < (2 ^ 64) ^ 6 := by
    have key : ∀ k, VG.Proof.Mont.wordsVal s.mem base C.mo k < (2 ^ 64) ^ k := fun k =>
      (VG.Proof.Mont.wordsVal_lt _ _ _ k).trans_eq (Nat.pow_mul 2 64 k)
    exact hmo ▸ key 6
  have hsm : seed m < m := by unfold seed; exact Nat.mod_lt _ (by omega)
  have hmi52 : (wd s.mem base C.minv).toNat * (wd s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    show (VG.Proof.Mont.word s.mem base C.minv).toNat * (VG.Proof.Mont.word s.mem base C.mo).toNat % 2 ^ 52 = _
    rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ^ 52 ∣ 2 ^ 64), hmi]
    norm_num
  refine (code_ws C hs.rdi hs.wr hs.nowrap hL.fb hL.fb31 hL.mo hL.x hL.st hL.minv hL.out hL.amo hL.ax hL.ast hL.ami
    hL.aout hL.p1 hL.p2 (M := m) (x := VG.Proof.Mont.wordsVal s.mem base C.x 6) (st := seed m)
    (by rw [val6_wordsVal]; exact hmo) (val6_wordsVal _ _ _) (by rw [val6_wordsVal]; exact hst) hx hsm hodd hMb
    hmi52).mono fun t ⟨b1, _, _, _, _, b6, b7, b8, b9, U, lt, z, g⟩ => ⟨⟨fun r hr => ?_, b8, b9⟩, U, lt, ?_⟩
  · cases r <;> first | exact b1 | exact b6 | exact b7 | exact absurd (by decide) hr
  · refine toM_of_dvd (invToM_of_prime hpr) hm2 hR hx z
      (fun h0 => (hpr.coprime_of_lt h0 hx).symm) fun h0 => ?_
    have hg := g (hpr.coprime_of_lt h0 hx)
    have hs' : (m : Int) ∣ 2 ^ 19 * (R384 : Int) ^ 2 - seed m := by
      refine ⟨(2 ^ 19 * R384 ^ 2 / m : Nat), ?_⟩
      have := Nat.mod_add_div (2 ^ 19 * R384 ^ 2) m
      unfold seed
      generalize R384 = R at this ⊢
      generalize 2 ^ 19 * R ^ 2 % m = r at this ⊢
      generalize 2 ^ 19 * R ^ 2 / m = q at this ⊢
      have h' : ((2 ^ 19 * R ^ 2 : Nat) : Int) = ((r + m * q : Nat) : Int) := by rw [this]
      push_cast at h' ⊢
      linear_combination h'
    have h2 : (m : Int) ∣ 2 ^ 19 * (((R384 : Nat) : Int) ^ 2 -
        (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * (VG.Proof.Mont.wordsVal s.mem base C.x 6 : Int)) := by
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hs'
      exact ⟨b - a, by push_cast; linear_combination hb - ha⟩
    have h3 := cancel_pow2' hpr hm2 h2
    rw [R384] at h3
    exact_mod_cast h3

end VG.Proof.Weierstrass.X86_64.Inv52
