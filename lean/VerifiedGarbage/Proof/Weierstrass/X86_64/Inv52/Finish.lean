module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.VecRun
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Start
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.X448.X86_64.Chain
import VerifiedGarbage.Proof.Framework.Block

/-!
# The P-384 IFMA inversion on x86-64: the finish

The last update, its limbs to the staging area, `d`'s limbs to words, negated if `f = -1`,
`32 m` added, one reduction by `2^19`, the conditional subtraction, and the registers restored.
-/

@[expose] public section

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

def ngc : List Instr :=
  [.mov .rcx (.mem (fr STG)), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx] ++
  (List.range 7).map (fun i => .alu .xor (w i) (.reg .rdx)) ++
  [.alu .add .r8 (.reg .rcx)] ++ (List.range 6).map (fun i => .alu .adc (w (i + 1)) (.imm 0))

def a32 (C : Cfg) : List Instr :=
  [.mov .rax (.mem (wsm C C.mo)), .shift .shl .rax 5] ++
  ((List.range 5).flatMap fun i =>
    let r := [Reg.rbx, .rcx, .rdx, .rsi, .rbp].getD i .rbx
    [.mov r (.mem (wsm C (C.mo + 8 * (i + 1)))), .mov .r15 (.mem (wsm C (C.mo + 8 * i))), .shld r .r15 5]) ++
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .shift .shr .r15 59, .alu .add .r8 (.reg .rax)] ++
  ((List.range 6).map fun i =>
    .alu .adc (w (i + 1)) (.reg ([Reg.rbx, .rcx, .rdx, .rsi, .rbp, .r15].getD i .rbx)))

def rdc (C : Cfg) : List Instr :=
  [.mov .rdx (.mem (wsm C C.minv)), .imul .rdx .r8, .alu32 .and .rdx (.imm 0x7ffff), .alu32 .xor .r15 (.reg .r15)] ++
  ((List.range 6).flatMap fun i =>
    [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * i))), .adcx (w i) (.reg .rax), .adox (w (i + 1)) (.reg .rcx)]) ++
  [.mov32 .rax (.imm 0), .adcx .r14 (.reg .rax), .adox .r15 (.reg .rax), .adcx .r15 (.reg .rax)] ++
  (List.range 7).map (fun k => .shld (w (7 - k)) (w (6 - k)) 45)

def csc (C : Cfg) : List Instr :=
  ((List.range 6).flatMap fun i =>
    let r := [Reg.rax, .rbx, .rcx, .rdx, .rsi, .rbp].getD i .rax
    [.mov r (.reg (w (i + 1))), .alu (if i = 0 then .sub else .sbb) r (.mem (wsm C (C.mo + 8 * i)))]) ++
  [.alu .sbb .r15 (.imm 0)] ++
  ((List.range 6).flatMap fun i =>
    let r := [Reg.rax, .rbx, .rcx, .rdx, .rsi, .rbp].getD i .rax
    [.cmov .b r (.reg (w (i + 1))), .store (wsm C (C.out + 8 * i)) r])

def endc (C : Cfg) : List Instr :=
  [.mov .rbp (.mem (fr RBP)), .mov .rbx (.mem (fr SAV)), .mov .r12 (.mem (fr (SAV + 8))),
    .mov .r13 (.mem (fr (SAV + 16))), .mov .r15 (.mem (fr (SAV + 24))),
    .alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb)), .mov32 .rax (.imm 0), .kmovwK .k1 .rax, .kmovwK .k2 .rax,
    .vop .vzeroupper]

theorem finish_eq (C : Cfg) : finish C = (updStart ++ (List.range 8).flatMap (updLimb true)) ++
    (stg ++ (wdc ++ (ngc ++ (a32 C ++ (rdc C ++ (csc C ++ endc C)))))) := by
  simp only [finish, stg, wdc, ngc, a32, rdc, csc, endc, List.append_assoc]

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

theorem or_disj (hi lo : BitVec 64) (k : Nat) (hlo : lo.toNat < 2 ^ k) (hd : 2 ^ k ∣ hi.toNat) :
    (hi ||| lo).toNat = hi.toNat + lo.toNat := by
  rw [BitVec.toNat_or]
  obtain ⟨c, hc⟩ := hd
  rw [hc, ← Nat.two_pow_add_eq_or_of_lt hlo c]

theorem or_disj' (lo hi : BitVec 64) (k : Nat) (hlo : lo.toNat < 2 ^ k) (hd : 2 ^ k ∣ hi.toNat) :
    (lo ||| hi).toNat = hi.toNat + lo.toNat := by
  rw [BitVec.or_comm]; exact or_disj hi lo k hlo hd

theorem shl_toNat (x : BitVec 64) (n : Nat) : (x <<< n).toNat = x.toNat * 2 ^ n % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem shr_toNat (x : BitVec 64) (n : Nat) : (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem sar_toNat (x : BitVec 64) (n : Nat) :
    ((x.sshiftRight n).toNat : Int) % 2 ^ 64 = (x.toInt / 2 ^ n) % 2 ^ 64 := by
  have h := BitVec.toInt_sshiftRight (x := x) (n := n)
  rw [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← h, BitVec.toInt_eq_toNat_cond]
  have := (x.sshiftRight n).isLt
  split <;> push_cast <;> omega

/-- Seven words as a number. -/
def val7 (w : Nat → Nat) : Nat :=
  w 0 + 2 ^ 64 * (w 1 + 2 ^ 64 * (w 2 + 2 ^ 64 * (w 3 + 2 ^ 64 * (w 4 + 2 ^ 64 * (w 5 + 2 ^ 64 * w 6)))))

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

/-! ## Negated if `f = -1` -/

def ngA : List Instr :=
  [.mov .rcx (.mem (fr STG)), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx,
    .alu .xor .r8 (.reg .rdx), .alu .xor .r9 (.reg .rdx), .alu .xor .r10 (.reg .rdx), .alu .xor .r11 (.reg .rdx),
    .alu .xor .r12 (.reg .rdx), .alu .xor .r13 (.reg .rdx), .alu .xor .r14 (.reg .rdx)]

def ngB : List Instr :=
  [.alu .add .r8 (.reg .rcx), .alu .adc .r9 (.imm 0), .alu .adc .r10 (.imm 0), .alu .adc .r11 (.imm 0),
    .alu .adc .r12 (.imm 0), .alu .adc .r13 (.imm 0), .alu .adc .r14 (.imm 0)]

theorem ngc_eq : ngc = ngA ++ ngB := rfl

/-- Bit 1 of `f`'s low limb, `1` for `f = -1`. -/
def cbit (F0 : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 F0 >>> 1)) &&& 1)

theorem cbit_toNat (F0 : BitVec 64) : (cbit F0).toNat = F0.toNat / 2 % 2 := by
  simp only [cbit, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

theorem ngA_ok {s : State} (hF : FrameOk s) {F0 : BitVec 64} (hf : sl s.mem (s.gpr .rdi) STG 64 = F0) :
    WP isa (.block ngA) s fun t => t.gpr .rcx = cbit F0 ∧ (∀ i, i < 7 → t.gpr (w i) = s.gpr (w i) ^^^ (0 - cbit F0)) ∧
      GKeep [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have q := fr_rw hF (o := STG) (k := 8) (by decide)
  simp only [sl] at hf
  irun [ngA, State.load64, ea_fr, q, hf, execShift32, execAlu32, execNeg, readSrc32]
  refine ⟨rfl, fun i hi => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, cbit]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, State.setReg32, h0, h1, h2, h3, h4,
      h5, h6, h7, h8, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags, State.setReg32]

/-- The seven words of `r8`–`r14`. -/
def W7 (s : State) : Nat := val7 fun i => (s.gpr (w i)).toNat

private theorem rv_W7 (s : State) :
    VG.Proof.X448.X86_64.rv s [.r8, .r9, .r10, .r11, .r12, .r13, .r14] = W7 s := by
  simp only [VG.Proof.X448.X86_64.rv, W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero,
    Nat.add_zero]

private theorem stable_imm0 (X : List Reg) (s : State) : VG.Proof.X448.X86_64.Stable X s (.imm 0) 0 :=
  fun _ _ _ _ _ => rfl

private theorem ngB_eq : ngB = VG.Impl.X448.X86_64.chain .add .adc [.r8, .r9, .r10, .r11, .r12, .r13, .r14]
    [.reg .rcx, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0] := rfl

theorem ngB_ok {s : State} {c : BitVec 64} (hc : s.gpr .rcx = c) :
    WP isa (.block ngB) s fun t => (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + c.toNat) % (2 ^ 64) ^ 7 ∧
      GKeep [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block ngB) s fun t => restM t = restM s := by
    irun [ngB, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [ngB_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.add_chain_ok [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s .r8
    [.r9, .r10, .r11, .r12, .r13, .r14] (.reg .rcx) [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0] c
    [0, 0, 0, 0, 0, 0] (fun _ h => h) (by decide) rfl
    (fun t hg _ _ _ => by simp only [readSrc]; rw [hg .rcx (by decide), hc])
    (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _)
      (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) .nil))))))) A).mono fun t ⟨⟨c', _, hv, hk⟩, hr⟩ => ?_
  rw [rv_W7] at hv
  rw [rv_W7] at hv
  rw [Nat.pow_mul] at hv
  rw [show ([Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14] : List Reg).length = 7 from rfl] at hv
  refine ⟨?_, hk.1, hr, hk.2.1⟩
  simp only [VG.Proof.X448.X86_64.wv, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hv
  have hv' : (W7 t : Int) + (2 ^ 64) ^ 7 * c'.toNat = W7 s + c.toNat := by exact_mod_cast hv
  rw [← hv', Int.add_mul_emod_self_left]

theorem xor_toNat (x : BitVec 64) (c : BitVec 64) (hc : c.toNat < 2) :
    (x ^^^ (0 - c)).toNat = if c.toNat = 1 then 2 ^ 64 - 1 - x.toNat else x.toNat := by
  rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with h | h
  · obtain rfl : c = 0 := BitVec.eq_of_toNat_eq h
    simp
  · rw [show c = 1 from BitVec.eq_of_toNat_eq h, show (0 : BitVec 64) - 1 = BitVec.allOnes 64 from rfl,
      BitVec.xor_allOnes, BitVec.toNat_not]
    simp only [show (1 : BitVec 64).toNat = 1 from rfl, ↓reduceIte]

/-- The words negated modulo `2^448` if `f = -1` (bit 1 of `f`'s low limb). -/
theorem ngc_ok {s : State} (hF : FrameOk s) {F0 : BitVec 64} (hf : sl s.mem (s.gpr .rdi) STG 64 = F0) :
    WP isa (.block ngc) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (if F0.toNat / 2 % 2 = 1 then -(W7 s : Int) else W7 s) % (2 ^ 64) ^ 7 ∧
      GKeep [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  rw [ngc_eq, WP.block_append_iff]
  refine (ngA_ok hF hf).mono fun t1 ⟨c1, x1, g1, r1, m1⟩ => ?_
  refine (ngB_ok c1).mono fun t ⟨v, g, r, m⟩ => ⟨?_, fun x hx => ?_, r.trans r1, m.trans m1⟩
  · rw [v]
    have hc := cbit_toNat F0
    have hlt : (cbit F0).toNat < 2 := by omega
    have e : ∀ i, i < 7 → (t1.gpr (w i)).toNat =
        if (cbit F0).toNat = 1 then 2 ^ 64 - 1 - (s.gpr (w i)).toNat else (s.gpr (w i)).toNat := fun i hi => by
      rw [x1 i hi, xor_toNat _ _ hlt]
    have b0 := (s.gpr (w 0)).isLt; have b1 := (s.gpr (w 1)).isLt; have b2 := (s.gpr (w 2)).isLt
    have b3 := (s.gpr (w 3)).isLt; have b4 := (s.gpr (w 4)).isLt; have b5 := (s.gpr (w 5)).isLt
    have b6 := (s.gpr (w 6)).isLt
    simp only [W7, val7]
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide),
      e 6 (by decide), hc]
    by_cases h : F0.toNat / 2 % 2 = 1 <;> simp only [h, ↓reduceIte] <;> push_cast <;> omega
  · rw [g x fun h => hx (by simp only [List.mem_cons] at h ⊢; tauto), g1 x hx]

/-! ## `32 m` added -/

def a32A (C : Cfg) : List Instr :=
  [.mov .rax (.mem (wsm C C.mo)), .shift .shl .rax 5,
    .mov .rbx (.mem (wsm C (C.mo + 8))), .mov .r15 (.mem (wsm C C.mo)), .shld .rbx .r15 5,
    .mov .rcx (.mem (wsm C (C.mo + 16))), .mov .r15 (.mem (wsm C (C.mo + 8))), .shld .rcx .r15 5,
    .mov .rdx (.mem (wsm C (C.mo + 24))), .mov .r15 (.mem (wsm C (C.mo + 16))), .shld .rdx .r15 5,
    .mov .rsi (.mem (wsm C (C.mo + 32))), .mov .r15 (.mem (wsm C (C.mo + 24))), .shld .rsi .r15 5,
    .mov .rbp (.mem (wsm C (C.mo + 40))), .mov .r15 (.mem (wsm C (C.mo + 32))), .shld .rbp .r15 5,
    .mov .r15 (.mem (wsm C (C.mo + 40))), .shift .shr .r15 59]

def a32B : List Instr :=
  [.alu .add .r8 (.reg .rax), .alu .adc .r9 (.reg .rbx), .alu .adc .r10 (.reg .rcx), .alu .adc .r11 (.reg .rdx),
    .alu .adc .r12 (.reg .rsi), .alu .adc .r13 (.reg .rbp), .alu .adc .r14 (.reg .r15)]

theorem a32_eq (C : Cfg) : a32 C = a32A C ++ a32B := rfl

/-- `32 m`'s seven words from `m`'s six. -/
def S32 (m : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => m 0 <<< 5
  | 6 => m 5 >>> 59
  | i + 1 => m (i + 1) <<< 5 ||| m i >>> 59

def A32R : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r15]

theorem a32A_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32A C)) s fun t => (∀ i, i < 7 → t.gpr (A32R.getD i .rax) = S32 (Wb s.mem base C.mo) i) ∧
      GKeep A32R s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have l0 := ws_rw hs (o := C.mo) (by omega)
  have l1 := ws_rw hs (o := C.mo + 8) (by omega)
  have l2 := ws_rw hs (o := C.mo + 16) (by omega)
  have l3 := ws_rw hs (o := C.mo + 24) (by omega)
  have l4 := ws_rw hs (o := C.mo + 32) (by omega)
  have l5 := ws_rw hs (o := C.mo + 40) (by omega)
  have v := wsv hs s.mem
  irun [a32A, State.load64, ea_wsm, l0, l1, l2, l3, l4, l5, v, execShld]
  refine ⟨fun i hi => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [A32R, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, S32, Wb, Nat.mul_zero, Nat.add_zero, Nat.reduceMul,
        Nat.reduceSub]
  · simp only [A32R, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h0, h1, h2, h3, h4, h5, h6,
      ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]

theorem S32_mid (a b : BitVec 64) : (a <<< 5 ||| b >>> 59).toNat = a.toNat * 2 ^ 5 % 2 ^ 64 + b.toNat / 2 ^ 59 := by
  have := b.isLt
  rw [or_disj _ _ 5 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨a.toNat % 2 ^ 59, by omega⟩), shl_toNat,
    shr_toNat]

theorem S32_val (m : Nat → BitVec 64) :
    val7 (fun i => (S32 m i).toNat) = 32 * val6 (fun i => (m i).toNat) := by
  have e1 := S32_mid (m 1) (m 0); have e2 := S32_mid (m 2) (m 1); have e3 := S32_mid (m 3) (m 2)
  have e4 := S32_mid (m 4) (m 3); have e5 := S32_mid (m 5) (m 4)
  have b0 := (m 0).isLt; have b1 := (m 1).isLt; have b2 := (m 2).isLt; have b3 := (m 3).isLt
  have b4 := (m 4).isLt; have b5 := (m 5).isLt
  simp only [val7, val6, S32]
  rw [e1, e2, e3, e4, e5, shl_toNat, shr_toNat]
  omega

private theorem a32B_eq : a32B = VG.Impl.X448.X86_64.chain .add .adc [.r8, .r9, .r10, .r11, .r12, .r13, .r14]
    [.reg .rax, .reg .rbx, .reg .rcx, .reg .rdx, .reg .rsi, .reg .rbp, .reg .r15] := rfl

private theorem stable_reg (s : State) {r : Reg} (hr : r ∉ [Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14]) :
    VG.Proof.X448.X86_64.Stable [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s (.reg r) (s.gpr r) :=
  fun _ hg _ _ _ => by simp only [readSrc]; rw [hg r hr]

theorem a32B_ok (s : State) :
    WP isa (.block a32B) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + val7 fun i => (s.gpr (A32R.getD i .rax)).toNat) % (2 ^ 64) ^ 7 ∧
      GKeep [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block a32B) s fun t => restM t = restM s := by
    irun [a32B, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [a32B_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.add_chain_ok [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s .r8
    [.r9, .r10, .r11, .r12, .r13, .r14] (.reg .rax) [.reg .rbx, .reg .rcx, .reg .rdx, .reg .rsi, .reg .rbp, .reg .r15]
    (s.gpr .rax) [s.gpr .rbx, s.gpr .rcx, s.gpr .rdx, s.gpr .rsi, s.gpr .rbp, s.gpr .r15] (fun _ h => h) (by decide) rfl
    (stable_reg s (by decide))
    (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide))
      (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide))
        .nil))))))) A).mono fun t ⟨⟨c', _, hv, hk⟩, hr⟩ => ?_
  rw [rv_W7, rv_W7, Nat.pow_mul] at hv
  rw [show ([Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14] : List Reg).length = 7 from rfl] at hv
  refine ⟨?_, hk.1, hr, hk.2.1⟩
  have hv' : (W7 t : Int) + (2 ^ 64) ^ 7 * c'.toNat =
      W7 s + val7 fun i => (s.gpr (A32R.getD i .rax)).toNat := by
    simp only [VG.Proof.X448.X86_64.wv, Nat.mul_zero, Nat.add_zero] at hv
    simp only [val7, A32R, List.getD_cons_zero, List.getD_cons_succ]
    exact_mod_cast hv
  rw [← hv', Int.add_mul_emod_self_left]

/-- `32 m` added modulo `2^448`. -/
theorem a32_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32 C)) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + 32 * val6 fun i => (Wb s.mem base C.mo i).toNat) % (2 ^ 64) ^ 7 ∧
      GKeep (A32R ++ [.r8, .r9, .r10, .r11, .r12, .r13, .r14]) s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  rw [a32_eq, WP.block_append_iff]
  refine (a32A_ok C hs hmo).mono fun t1 ⟨v1, g1, r1, m1⟩ => (a32B_ok t1).mono fun t ⟨v, g, r, m⟩ =>
    ⟨?_, fun x hx => ?_, r.trans r1, m.trans m1⟩
  · rw [v]
    have e : (val7 fun i => (t1.gpr (A32R.getD i .rax)).toNat) = 32 * val6 fun i => (Wb s.mem base C.mo i).toNat := by
      rw [← S32_val]
      simp only [val7, v1 0 (by decide), v1 1 (by decide), v1 2 (by decide), v1 3 (by decide), v1 4 (by decide),
        v1 5 (by decide), v1 6 (by decide)]
    have w7 : W7 t1 = W7 s := by
      simp only [W7, val7]
      rw [g1 (w 0) (by decide), g1 (w 1) (by decide), g1 (w 2) (by decide), g1 (w 3) (by decide),
        g1 (w 4) (by decide), g1 (w 5) (by decide), g1 (w 6) (by decide)]
    rw [e, w7]; push_cast; rfl
  · rw [g x fun h => hx (List.mem_append_right _ h), g1 x fun h => hx (List.mem_append_left _ h)]

/-! ## One reduction by `2^19` -/

theorem of_setReg' (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).of = s.of := rfl
theorem of_setFlags' (s : State) (a b c d : Option Bool) : (s.setFlags a b c d).of = b := rfl
theorem of_arithFlags' (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).of = some o := rfl

def rdA (C : Cfg) : List Instr :=
  [.mov .rdx (.mem (wsm C C.minv)), .imul .rdx .r8, .alu32 .and .rdx (.imm 0x7ffff), .alu32 .xor .r15 (.reg .r15)]

theorem imul_low (a b : BitVec 64) :
    (BitVec.ofInt 64 (a.toInt * b.toInt)).toNat % 2 ^ 19 = a.toNat * b.toNat % 2 ^ 19 := by
  rw [BitVec.toNat_ofInt]
  rw [BitVec.toInt_eq_toNat_cond a, BitVec.toInt_eq_toNat_cond b]
  have := a.isLt; have := b.isLt
  have h : ∀ x y : Int, (x * y) % 2 ^ 64 % 2 ^ 19 = x * y % 2 ^ 19 := fun x y => by
    rw [Int.emod_emod_of_dvd _ (by norm_num)]
  zify
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), h]
  split <;> split <;> push_cast <;> ring_nf <;> omega

theorem rdA_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmi : C.minv + 8 ≤ Z) :
    WP isa (.block (rdA C)) s fun t => (t.gpr .rdx).toNat = (wd s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 ∧
      t.gpr .r15 = 0 ∧ t.cf = some false ∧ t.of = some false ∧ GKeep [.rdx, .r15] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  have l0 := ws_rw hs (o := C.minv) hmi
  have v := wsv hs s.mem
  irun [rdA, State.load64, ea_wsm, l0, v, execImul, execAlu32, readSrc32, RegUpd.cf_setReg, RegUpd.cf_arithFlags, of_setReg',
    of_arithFlags', of_setFlags']
  refine ⟨?_, by rw [BitVec.xor_self]; rfl, fun r hr => ?_, ?_⟩
  · set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_and, show (0x7ffff : BitVec 32).toNat = 2 ^ 19 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := imul_low (wd s.mem base C.minv) (s.gpr .r8)
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]

theorem ofNat_lo (p : Nat) : (BitVec.ofNat 64 p).toNat = p % 2 ^ 64 := BitVec.toNat_ofNat _ _

/-- One step of the row: `q m_i` added to `a` (by `CF`) and `b` (by `OF`). -/
theorem mrow_ok {s : State} {a b : Reg} (hab : a ≠ b) (ha0 : a ≠ .rax) (ha1 : a ≠ .rcx) (hb0 : b ≠ .rax)
    (hb1 : b ≠ .rcx) {mo : MemOp} {v : BitVec 64} (hv : s.load64 (s.ea mo) = some v) {c o : Bool}
    (hc : s.cf = some c) (ho : s.of = some o) :
    WP isa (.block [.mulx .rcx .rax (.mem mo), .adcx a (.reg .rax), .adox b (.reg .rcx)]) s fun t =>
      ∃ c' o' : Bool, t.cf = some c' ∧ t.of = some o' ∧
        (t.gpr a).toNat + 2 ^ 64 * c'.toNat = (s.gpr a).toNat + (s.gpr .rdx).toNat * v.toNat % 2 ^ 64 + c.toNat ∧
        (t.gpr b).toNat + 2 ^ 64 * o'.toNat = (s.gpr b).toNat + (s.gpr .rdx).toNat * v.toNat / 2 ^ 64 + o.toNat ∧
        GKeep [.rax, .rcx, a, b] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have hba : b ≠ a := Ne.symm hab
  irun [execMulx, execAdcx, execAdox, hv, hc, ho, RegUpd.cf_setReg, RegUpd.cf_setFlags, of_setReg', of_setFlags',
    ha0, ha1, hb0, hb1, hba]
  refine ⟨_, _, rfl, rfl, ?_, ?_, fun r hr => ?_, ?_⟩
  · have h := VG.Proof.X448.X86_64.adc_carry (s.gpr a) (BitVec.ofNat 64 ((s.gpr .rdx).toNat * v.toNat)) c
    rw [ofNat_lo] at h
    simp only [hab, ↓reduceIte, ofNat_lo]
    exact h
  · have h := VG.Proof.X448.X86_64.adc_carry (s.gpr b) (BitVec.ofNat 64 ((s.gpr .rdx).toNat * v.toNat / 2 ^ 64)) o
    have hp : (s.gpr .rdx).toNat * v.toNat / 2 ^ 64 < 2 ^ 64 := by
      have := (s.gpr .rdx).isLt; have := v.isLt
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ‹_› ‹_›)
    rw [ofNat_lo, Nat.mod_eq_of_lt hp] at h
    simp only [ha1.symm, ↓reduceIte, ofNat_lo, Nat.mod_eq_of_lt hp]
    exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags]

def rtail : List Instr := [.mov32 .rax (.imm 0), .adcx .r14 (.reg .rax), .adox .r15 (.reg .rax), .adcx .r15 (.reg .rax)]

theorem rtail_ok {s : State} {c o : Bool} (hc : s.cf = some c) (ho : s.of = some o) :
    WP isa (.block rtail) s fun t => ∃ c1 c2 o1 : Bool,
      (t.gpr .r14).toNat + 2 ^ 64 * c1.toNat = (s.gpr .r14).toNat + c.toNat ∧
      (t.gpr .r15).toNat + 2 ^ 64 * (o1.toNat + c2.toNat) = (s.gpr .r15).toNat + o.toNat + c1.toNat ∧
      GKeep [.rax, .r14, .r15] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  irun [rtail, execAdcx, execAdox, hc, ho, RegUpd.cf_setReg, RegUpd.cf_setFlags, of_setReg', of_setFlags']
  have h1 := VG.Proof.X448.X86_64.adc_carry (s.gpr .r14) 0 c
  have h2 := VG.Proof.X448.X86_64.adc_carry (s.gpr .r15) 0 o
  have h3 := VG.Proof.X448.X86_64.adc_carry (s.gpr .r15 + 0 + (BitVec.ofBool o).setWidth 64) 0
    (decide (2 ^ 64 ≤ (s.gpr .r14).toNat + (0 : BitVec 64).toNat + c.toNat))
  refine ⟨decide (2 ^ 64 ≤ (s.gpr .r14).toNat + (0 : BitVec 64).toNat + c.toNat),
    decide (2 ^ 64 ≤ (s.gpr .r15 + 0 + (BitVec.ofBool o).setWidth 64).toNat + (0 : BitVec 64).toNat +
      (decide (2 ^ 64 ≤ (s.gpr .r14).toNat + (0 : BitVec 64).toNat + c.toNat)).toNat),
    decide (2 ^ 64 ≤ (s.gpr .r15).toNat + (0 : BitVec 64).toNat + o.toNat), ?_, ?_, fun r hr => ?_, ?_⟩
  · simp only [show (0 : BitVec 64).toNat = 0 from rfl] at h1 ⊢
    omega
  · simp only [show (0 : BitVec 64).toNat = 0 from rfl] at h1 h2 h3 ⊢
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, State.setReg32, hr.1, hr.2.1, hr.2.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags, State.setReg32]

end VG.Proof.Weierstrass.X86_64.Inv52
