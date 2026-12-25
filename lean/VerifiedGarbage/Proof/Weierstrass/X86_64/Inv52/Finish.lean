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
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .mov .rsi (.mem (wsm C (C.mo + 32))), .shld .r15 .rsi 5,
    .mov .rdx (.mem (wsm C (C.mo + 24))), .shld .rsi .rdx 5, .mov .rcx (.mem (wsm C (C.mo + 16))), .shld .rdx .rcx 5,
    .mov .rbx (.mem (wsm C (C.mo + 8))), .shld .rcx .rbx 5, .mov .rax (.mem (wsm C C.mo)), .shld .rbx .rax 5,
    .shift .shl .rax 5,
    .alu .add .r8 (.reg .rax), .alu .adc .r9 (.reg .rbx), .alu .adc .r10 (.reg .rcx), .alu .adc .r11 (.reg .rdx),
    .alu .adc .r12 (.reg .rsi), .alu .adc .r13 (.reg .r15), .alu .adc .r14 (.imm 0),
    .mov .r15 (.mem (wsm C (C.mo + 40))), .shift .shr .r15 59, .alu .add .r14 (.reg .r15)]

def rdc (C : Cfg) : List Instr :=
  [.mov .rdx (.mem (wsm C C.minv)), .imul .rdx .r8, .alu32 .and .rdx (.imm 0x7ffff), .alu32 .xor .r15 (.reg .r15)] ++
  ((List.range 6).flatMap fun i =>
    [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * i))), .adcx (w i) (.reg .rax), .adox (w (i + 1)) (.reg .rcx)]) ++
  [.mov32 .rax (.imm 0), .adcx .r14 (.reg .rax), .adox .r15 (.reg .rax), .adcx .r15 (.reg .rax)] ++
  (List.range 7).map (fun k => .shld (w (7 - k)) (w (6 - k)) 45)

def csc (C : Cfg) : List Instr :=
  ((List.range 6).map fun i => .mov ([Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax) (.reg (w (i + 1)))) ++
  ((List.range 6).map fun i =>
    .alu (if i = 0 then .sub else .sbb) ([Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax)
      (.mem (wsm C (C.mo + 8 * i)))) ++
  [.alu .sbb .r15 (.imm 0)] ++
  ((List.range 6).flatMap fun i =>
    let r := [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax
    [.cmov .b r (.reg (w (i + 1))), .store (wsm C (C.out + 8 * i)) r])

def endc (C : Cfg) : List Instr :=
  [.mov .rbx (.mem (fr SAV)), .mov .r12 (.mem (fr (SAV + 8))),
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

theorem WS.of {C : Cfg} {s t : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hg : t.gpr .rdi = s.gpr .rdi)
    (hw : t.wr = s.wr) : WS C t base Z := ⟨hg ▸ hs.rdi, hw ▸ hs.wr, hs.nowrap, hs.fbZ⟩


def a32A (C : Cfg) : List Instr :=
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .mov .rsi (.mem (wsm C (C.mo + 32))), .shld .r15 .rsi 5,
    .mov .rdx (.mem (wsm C (C.mo + 24))), .shld .rsi .rdx 5, .mov .rcx (.mem (wsm C (C.mo + 16))), .shld .rdx .rcx 5,
    .mov .rbx (.mem (wsm C (C.mo + 8))), .shld .rcx .rbx 5, .mov .rax (.mem (wsm C C.mo)), .shld .rbx .rax 5,
    .shift .shl .rax 5]

def a32B : List Instr :=
  [.alu .add .r8 (.reg .rax), .alu .adc .r9 (.reg .rbx), .alu .adc .r10 (.reg .rcx), .alu .adc .r11 (.reg .rdx),
    .alu .adc .r12 (.reg .rsi), .alu .adc .r13 (.reg .r15), .alu .adc .r14 (.imm 0)]

def a32C (C : Cfg) : List Instr :=
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .shift .shr .r15 59, .alu .add .r14 (.reg .r15)]

theorem a32_eq (C : Cfg) : a32 C = a32A C ++ (a32B ++ a32C C) := rfl

/-- `32 m`'s seven words from `m`'s six. -/
def S32 (m : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => m 0 <<< 5
  | 6 => m 5 >>> 59
  | i + 1 => m (i + 1) <<< 5 ||| m i >>> 59

def A32R : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r15]

theorem a32A_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32A C)) s fun t => (∀ i, i < 6 → t.gpr (A32R.getD i .rax) = S32 (Wb s.mem base C.mo) i) ∧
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
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [A32R, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, S32, Wb, Nat.mul_zero, Nat.add_zero, Nat.reduceMul,
        Nat.reduceSub]
  · simp only [A32R, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h0, h1, h2, h3, h4, h5,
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

/-- The first six words of `32 m`, as a number. -/
def S6v (s : State) : Nat := val7 fun i => if i < 6 then (s.gpr (A32R.getD i .rax)).toNat else 0

private theorem a32B_eq : a32B = VG.Impl.X448.X86_64.chain .add .adc [.r8, .r9, .r10, .r11, .r12, .r13, .r14]
    [.reg .rax, .reg .rbx, .reg .rcx, .reg .rdx, .reg .rsi, .reg .r15, .imm 0] := rfl

private theorem stable_reg (s : State) {r : Reg} (hr : r ∉ [Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14]) :
    VG.Proof.X448.X86_64.Stable [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s (.reg r) (s.gpr r) :=
  fun _ hg _ _ _ => by simp only [readSrc]; rw [hg r hr]

theorem a32B_ok (s : State) :
    WP isa (.block a32B) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + S6v s) % (2 ^ 64) ^ 7 ∧
      GKeep [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block a32B) s fun t => restM t = restM s := by
    irun [a32B, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [a32B_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.add_chain_ok [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s .r8
    [.r9, .r10, .r11, .r12, .r13, .r14] (.reg .rax) [.reg .rbx, .reg .rcx, .reg .rdx, .reg .rsi, .reg .r15, .imm 0]
    (s.gpr .rax) [s.gpr .rbx, s.gpr .rcx, s.gpr .rdx, s.gpr .rsi, s.gpr .r15, 0] (fun _ h => h) (by decide) rfl
    (stable_reg s (by decide))
    (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide))
      (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide)) (.cons (stable_imm0 _ _)
        .nil))))))) A).mono fun t ⟨⟨c', _, hv, hk⟩, hr⟩ => ?_
  rw [rv_W7, rv_W7, Nat.pow_mul] at hv
  rw [show ([Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14] : List Reg).length = 7 from rfl] at hv
  refine ⟨?_, hk.1, hr, hk.2.1⟩
  have hv' : (W7 t : Int) + (2 ^ 64) ^ 7 * c'.toNat = W7 s + S6v s := by
    simp only [VG.Proof.X448.X86_64.wv, Nat.mul_zero, Nat.add_zero] at hv
    set_option linter.unusedSimpArgs false in
    simp only [S6v, val7, A32R, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, ↓reduceIte,
      Nat.lt_irrefl, BitVec.toNat_zero] at hv ⊢
    exact_mod_cast hv
  rw [← hv', Int.add_mul_emod_self_left]

theorem a32C_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32C C)) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + (2 ^ 64) ^ 6 * (S32 (Wb s.mem base C.mo) 6).toNat) % (2 ^ 64) ^ 7 ∧
      GKeep [.r14, .r15] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have l5 := ws_rw hs (o := C.mo + 40) (by omega)
  have v := wsv hs s.mem
  irun [a32C, State.load64, ea_wsm, l5, v]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · set_option linter.unusedSimpArgs false in
    simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, S32, Wb, BitVec.toNat_add, shr_toNat]
    have := (s.gpr .r14).isLt
    push_cast
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]

/-- `32 m` added modulo `2^448`. -/
theorem a32_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32 C)) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + 32 * val6 fun i => (Wb s.mem base C.mo i).toNat) % (2 ^ 64) ^ 7 ∧
      GKeep (A32R ++ [.r8, .r9, .r10, .r11, .r12, .r13, .r14]) s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  rw [a32_eq, WP.block_append_iff]
  refine (a32A_ok C hs hmo).mono fun t1 ⟨v1, g1, r1, m1⟩ => ?_
  rw [WP.block_append_iff]
  refine (a32B_ok t1).mono fun t2 ⟨v2, g2, r2, m2⟩ => ?_
  have hs2 : WS C t2 base Z := hs.of (by rw [g2 .rdi (by decide), g1 .rdi (by decide)]) (restM_wr (r2.trans r1))
  refine (a32C_ok C hs2 hmo).mono fun t ⟨v, g, r, m⟩ => ⟨?_, fun x hx => ?_, r.trans (r2.trans r1), m.trans (m2.trans m1)⟩
  · have e : (S6v t1 : Int) + (2 ^ 64) ^ 6 * (S32 (Wb t2.mem base C.mo) 6).toNat =
        32 * val6 fun i => (Wb s.mem base C.mo i).toNat := by
      rw [m2, m1]
      have h := S32_val (Wb s.mem base C.mo)
      have v1' : ∀ i, i < 6 → (t1.gpr (A32R.getD i .rax)).toNat = (S32 (Wb s.mem base C.mo) i).toNat :=
        fun i hi => by rw [v1 i hi]
      simp only [S6v, val7, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl] at h ⊢
      rw [v1' 0 (by decide), v1' 1 (by decide), v1' 2 (by decide), v1' 3 (by decide), v1' 4 (by decide),
        v1' 5 (by decide)]
      have h2 := congrArg (Nat.cast (R := Int)) h
      push_cast at h2 ⊢
      rw [← h2]; ring
    have w7 : W7 t1 = W7 s := by
      simp only [W7, val7]
      rw [g1 (w 0) (by decide), g1 (w 1) (by decide), g1 (w 2) (by decide), g1 (w 3) (by decide),
        g1 (w 4) (by decide), g1 (w 5) (by decide), g1 (w 6) (by decide)]
    rw [v, ← e, ← w7, Int.add_emod, v2, ← Int.add_emod, add_assoc]
  · rw [g x fun h => hx (by simp only [A32R, List.mem_append, List.mem_cons] at h ⊢; tauto),
      g2 x fun h => hx (List.mem_append_right _ h), g1 x fun h => hx (List.mem_append_left _ h)]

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

theorem ld_wsm {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {o : Nat} (ho : o + 8 ≤ Z) :
    s.load64 (s.ea (wsm C o)) = some (wd s.mem base o) := by
  rw [ea_wsm]; simp only [State.load64, ws_rw hs ho, ite_true, wsv hs]

def rrow (C : Cfg) (i : Nat) (a b : Reg) : List Instr :=
  [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * i))), .adcx a (.reg .rax), .adox b (.reg .rcx)]

def rows (C : Cfg) : List Instr :=
  rrow C 0 .r8 .r9 ++ (rrow C 1 .r9 .r10 ++ (rrow C 2 .r10 .r11 ++ (rrow C 3 .r11 .r12 ++ (rrow C 4 .r12 .r13 ++
    rrow C 5 .r13 .r14))))

theorem restM_gk {s t : State} (hr : restM t = restM s) : t.wr = s.wr := restM_wr hr

/-- The row: `q m` added to the seven words, its carries `CF` at word 6 and `OF` at word 7. -/
theorem rows_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z)
    (hcf : s.cf = some false) (hof : s.of = some false) :
    WP isa (.block (rows C)) s fun t => ∃ c o : Bool, t.cf = some c ∧ t.of = some o ∧
      W7 t + (2 ^ 64) ^ 6 * c.toNat + (2 ^ 64) ^ 7 * o.toNat =
        W7 s + (s.gpr .rdx).toNat * val6 (fun i => (Wb s.mem base C.mo i).toNat) ∧
      GKeep [.rax, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  simp only [rows]
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r8) (b := .r9) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs (by omega)) hcf hof).mono fun t1 ⟨c1, o1, f1, g1, e1a, e1b, k1, r1, m1⟩ => ?_
  have hs1 := hs.of (k1 .rdi (by decide)) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r9) (b := .r10) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs1 (o := C.mo + 8 * 1) (by omega)) f1 g1).mono fun t2 ⟨c2, o2, f2, g2, e2a, e2b, k2, r2, m2⟩ => ?_
  have hs2 := hs1.of (k2 .rdi (by decide)) (restM_wr r2)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r10) (b := .r11) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs2 (o := C.mo + 8 * 2) (by omega)) f2 g2).mono fun t3 ⟨c3, o3, f3, g3, e3a, e3b, k3, r3, m3⟩ => ?_
  have hs3 := hs2.of (k3 .rdi (by decide)) (restM_wr r3)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r11) (b := .r12) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs3 (o := C.mo + 8 * 3) (by omega)) f3 g3).mono fun t4 ⟨c4, o4, f4, g4, e4a, e4b, k4, r4, m4⟩ => ?_
  have hs4 := hs3.of (k4 .rdi (by decide)) (restM_wr r4)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r12) (b := .r13) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs4 (o := C.mo + 8 * 4) (by omega)) f4 g4).mono fun t5 ⟨c5, o5, f5, g5, e5a, e5b, k5, r5, m5⟩ => ?_
  have hs5 := hs4.of (k5 .rdi (by decide)) (restM_wr r5)
  refine (mrow_ok (a := .r13) (b := .r14) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs5 (o := C.mo + 8 * 5) (by omega)) f5 g5).mono fun t ⟨c6, o6, f6, g6, e6a, e6b, k6, r6, m6⟩ => ?_
  refine ⟨c6, o6, f6, g6, ?_, fun r hr => ?_, r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1)))),
    m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))⟩
  · -- the memory and `rdx` along the row
    have em : ∀ o, wd t5.mem base o = wd s.mem base o := fun o => by rw [m5, m4, m3, m2, m1]
    have q5 : t5.gpr .rdx = s.gpr .rdx := by
      rw [k5 .rdx (by decide), k4 .rdx (by decide), k3 .rdx (by decide), k2 .rdx (by decide), k1 .rdx (by decide)]
    have q4 : t4.gpr .rdx = s.gpr .rdx := by
      rw [k4 .rdx (by decide), k3 .rdx (by decide), k2 .rdx (by decide), k1 .rdx (by decide)]
    have q3 : t3.gpr .rdx = s.gpr .rdx := by rw [k3 .rdx (by decide), k2 .rdx (by decide), k1 .rdx (by decide)]
    have q2 : t2.gpr .rdx = s.gpr .rdx := by rw [k2 .rdx (by decide), k1 .rdx (by decide)]
    have q1 : t1.gpr .rdx = s.gpr .rdx := k1 .rdx (by decide)
    rw [q1, m1] at e2a e2b
    rw [q2, m2, m1] at e3a e3b
    rw [q3, m3, m2, m1] at e4a e4b
    rw [q4, m4, m3, m2, m1] at e5a e5b
    rw [q5, m5, m4, m3, m2, m1] at e6a e6b
    -- the registers each row leaves
    have x8 : t.gpr .r8 = t1.gpr .r8 := by
      rw [k6 .r8 (by decide), k5 .r8 (by decide), k4 .r8 (by decide), k3 .r8 (by decide), k2 .r8 (by decide)]
    have x9 : t.gpr .r9 = t2.gpr .r9 := by
      rw [k6 .r9 (by decide), k5 .r9 (by decide), k4 .r9 (by decide), k3 .r9 (by decide)]
    have x10 : t.gpr .r10 = t3.gpr .r10 := by rw [k6 .r10 (by decide), k5 .r10 (by decide), k4 .r10 (by decide)]
    have x11 : t.gpr .r11 = t4.gpr .r11 := by rw [k6 .r11 (by decide), k5 .r11 (by decide)]
    have x12 : t.gpr .r12 = t5.gpr .r12 := k6 .r12 (by decide)
    have z10 : t1.gpr .r10 = s.gpr .r10 := k1 .r10 (by decide)
    have z11 : t2.gpr .r11 = s.gpr .r11 := by rw [k2 .r11 (by decide), k1 .r11 (by decide)]
    have z12 : t3.gpr .r12 = s.gpr .r12 := by rw [k3 .r12 (by decide), k2 .r12 (by decide), k1 .r12 (by decide)]
    have z13 : t4.gpr .r13 = s.gpr .r13 := by
      rw [k4 .r13 (by decide), k3 .r13 (by decide), k2 .r13 (by decide), k1 .r13 (by decide)]
    have z14 : t5.gpr .r14 = s.gpr .r14 := by
      rw [k5 .r14 (by decide), k4 .r14 (by decide), k3 .r14 (by decide), k2 .r14 (by decide), k1 .r14 (by decide)]
    rw [z10] at e2b
    rw [z11] at e3b
    rw [z12] at e4b
    rw [z13] at e5b
    rw [z14] at e6b
    have hq : (s.gpr .rdx).toNat * val6 (fun i => (Wb s.mem base C.mo i).toNat) =
        (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 0)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 1)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 2)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 3)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 4)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 5)).toNat))))) := by
      simp only [val6, Wb]; ring
    rw [hq]
    simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, x8, x9, x10, x11, x12]
    generalize (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 0)).toNat = P0 at *
    generalize (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 1)).toNat = P1 at *
    generalize (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 2)).toNat = P2 at *
    generalize (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 3)).toNat = P3 at *
    generalize (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 4)).toNat = P4 at *
    generalize (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 5)).toNat = P5 at *
    simp only [Bool.toNat_false] at e1a e1b
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
    rw [k6 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h7, h8⟩),
      k5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h6, h7⟩),
      k4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h5, h6⟩),
      k3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h4, h5⟩),
      k2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h3, h4⟩),
      k1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h2, h3⟩)]

def shl7 : List Instr :=
  [.shld .r15 .r14 45, .shld .r14 .r13 45, .shld .r13 .r12 45, .shld .r12 .r11 45, .shld .r11 .r10 45,
    .shld .r10 .r9 45, .shld .r9 .r8 45]

theorem rdc_eq (C : Cfg) : rdc C = rdA C ++ (rows C ++ (rtail ++ shl7)) := rfl

/-- The seven words of `r9`–`r15`. -/
def W7h (s : State) : Nat := val7 fun i => (s.gpr (w (i + 1))).toNat

/-- Eight words as a number. -/
def W8v (s : State) : Nat := W7 s + (2 ^ 64) ^ 7 * (s.gpr .r15).toNat

theorem shl7_ok (s : State) :
    WP isa (.block shl7) s fun t => W7h t = W8v s / 2 ^ 19 % (2 ^ 64) ^ 7 ∧
      GKeep [.r9, .r10, .r11, .r12, .r13, .r14, .r15] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  irun [shl7, execShld]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have e : ∀ a b : BitVec 64, (a <<< 45 ||| b >>> (64 - 45)).toNat = a.toNat * 2 ^ 45 % 2 ^ 64 + b.toNat / 2 ^ 19 :=
      fun a b => by
        have := b.isLt
        rw [or_disj _ _ 45 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨a.toNat % 2 ^ 19, by omega⟩),
          shl_toNat, shr_toNat]
    set_option linter.unusedSimpArgs false in
    simp only [W7h, W8v, W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg,
      RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, Nat.reduceAdd, e]
    have := (s.gpr .r8).isLt; have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
    have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt; have := (s.gpr .r15).isLt
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags]

theorem W7_lt (s : State) : W7 s < (2 ^ 64) ^ 7 := by
  have := (s.gpr .r8).isLt; have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
  have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt
  simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem val6_lt (m : Nat → BitVec 64) : val6 (fun i => (m i).toNat) < (2 ^ 64) ^ 6 := by
  have := (m 0).isLt; have := (m 1).isLt; have := (m 2).isLt; have := (m 3).isLt; have := (m 4).isLt
  have := (m 5).isLt
  simp only [val6]
  omega

/-- One reduction by `2^19`: `(T + q m) / 2^19`, `q = minv T mod 2^19`, into `r9`–`r15`. -/
theorem rdc_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z)
    (hmi : C.minv + 8 ≤ Z) :
    WP isa (.block (rdc C)) s fun t =>
      W7h t = (W7 s + (wd s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 *
        val6 (fun i => (Wb s.mem base C.mo i).toNat)) / 2 ^ 19 ∧
      GKeep [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  rw [rdc_eq, WP.block_append_iff]
  refine (rdA_ok C hs hmi).mono fun t1 ⟨q1, z1, cf1, of1, g1, r1, m1⟩ => ?_
  have hs1 := hs.of (g1 .rdi (by decide)) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (rows_ok C hs1 hmo cf1 of1).mono fun t2 ⟨c, o, cf2, of2, e2, g2, r2, m2⟩ => ?_
  rw [WP.block_append_iff]
  refine (rtail_ok cf2 of2).mono fun t3 ⟨c1, c2, o1, e3a, e3b, g3, r3, m3⟩ => ?_
  refine (shl7_ok t3).mono fun t ⟨e4, g4, r4, m4⟩ => ⟨?_, fun r hr => ?_, r4.trans (r3.trans (r2.trans r1)),
    m4.trans (m3.trans (m2.trans m1))⟩
  · rw [e4]
    have w1 : W7 t1 = W7 s := by
      simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
      rw [g1 .r8 (by decide), g1 .r9 (by decide), g1 .r10 (by decide), g1 .r11 (by decide), g1 .r12 (by decide),
        g1 .r13 (by decide), g1 .r14 (by decide)]
    rw [w1, m1, q1] at e2
    have z15 : t2.gpr .r15 = 0 := by rw [g2 .r15 (by decide), z1]
    rw [z15, show (0 : BitVec 64).toNat = 0 from rfl] at e3b
    have w3 : W7 t3 + (2 ^ 64) ^ 6 * (t2.gpr .r14).toNat = W7 t2 + (2 ^ 64) ^ 6 * (t3.gpr .r14).toNat := by
      simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
      rw [g3 .r8 (by decide), g3 .r9 (by decide), g3 .r10 (by decide), g3 .r11 (by decide), g3 .r12 (by decide),
        g3 .r13 (by decide)]
      ring
    have hT := W7_lt s
    have hM := val6_lt (Wb s.mem base C.mo)
    have hq : (wd s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by norm_num)
    have hP := Nat.mul_lt_mul'' hq hM
    have h8 := W7_lt t3
    have h15 := (t3.gpr .r15).isLt
    simp only [W8v]
    generalize (wd s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 *
      val6 (fun i => (Wb s.mem base C.mo i).toNat) = P at *
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
    rw [g4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h4, h5, h6, h7, h8, h9, h10⟩),
      g3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h9, h10⟩),
      g2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩),
      g1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h2, h10⟩)]

/-! ## The conditional subtraction and the result's stores -/

theorem ws_wr {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : InRegions s.wr (s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int))) 8 := by
  rw [hs.rdi, wsa]
  exact ⟨_, hs.wr, Offset.contains_base base ho (by have := hs.nowrap; omega)⟩

theorem ea_ws {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (o : Nat) :
    s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int)) = VG.Proof.Mont.off base o := by
  rw [hs.rdi, wsa]

/-- One word of the result: `r` (or `a`, when `CF`) to `[o]`. -/
theorem cst_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {r a : Reg} {o : Nat}
    (hr : Reg.rdi ≠ r) (ho : o + 8 ≤ Z) {c : Bool} (hc : s.cf = some c) :
    WP isa (.block [.cmov .b r (.reg a), .store (wsm C o) r]) s fun t =>
      t.gpr r = (if c then s.gpr a else s.gpr r) ∧
      t.mem = s.mem.writeW (VG.Proof.Mont.off base o) (if c then s.gpr a else s.gpr r) ∧
      GKeep [r] s t ∧ t.cf = s.cf ∧ restM t = restM s := by
  have hw := ws_wr hs ho
  cases c
  · irun [execCmov, eval, readSrc, hc, State.store64, ea_wsm, hw]
    exact ⟨by rw [ea_ws hs], fun _ _ => rfl, rfl⟩
  · irun [execCmov, eval, readSrc, hc, State.store64, ea_wsm, RegUpd.gpr_setReg, hr, hw]
    refine ⟨by rw [ea_ws hs], fun r' hr' => ?_, hc, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    exact RegUpd.gpr_setReg_of_ne (s := s) _ hr'

def R7 : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r15]

/-- The seven words of `rax`, `rbx`, `rcx`, `rdx`, `rsi`, `r8`, `r15`. -/
def D7 (s : State) : Nat := val7 fun i => (s.gpr (R7.getD i .rax)).toNat

def csA : List Instr :=
  [.mov .rax (.reg .r9), .mov .rbx (.reg .r10), .mov .rcx (.reg .r11), .mov .rdx (.reg .r12),
    .mov .rsi (.reg .r13), .mov .r8 (.reg .r14)]

def csB (C : Cfg) : List Instr :=
  [.alu .sub .rax (.mem (wsm C (C.mo + 8 * 0))), .alu .sbb .rbx (.mem (wsm C (C.mo + 8 * 1))),
    .alu .sbb .rcx (.mem (wsm C (C.mo + 8 * 2))), .alu .sbb .rdx (.mem (wsm C (C.mo + 8 * 3))),
    .alu .sbb .rsi (.mem (wsm C (C.mo + 8 * 4))), .alu .sbb .r8 (.mem (wsm C (C.mo + 8 * 5))),
    .alu .sbb .r15 (.imm 0)]

def csC (C : Cfg) : List Instr :=
  [.cmov .b .rax (.reg .r9), .store (wsm C (C.out + 8 * 0)) .rax,
    .cmov .b .rbx (.reg .r10), .store (wsm C (C.out + 8 * 1)) .rbx,
    .cmov .b .rcx (.reg .r11), .store (wsm C (C.out + 8 * 2)) .rcx,
    .cmov .b .rdx (.reg .r12), .store (wsm C (C.out + 8 * 3)) .rdx,
    .cmov .b .rsi (.reg .r13), .store (wsm C (C.out + 8 * 4)) .rsi,
    .cmov .b .r8 (.reg .r14), .store (wsm C (C.out + 8 * 5)) .r8]

theorem csc_eq (C : Cfg) : csc C = csA ++ (csB C ++ csC C) := rfl

theorem csA_ok (s : State) :
    WP isa (.block csA) s fun t => D7 t = W7h s ∧ GKeep [.rax, .rbx, .rcx, .rdx, .rsi, .r8] s t ∧
      restM t = restM s ∧ t.mem = s.mem := by
  irun [csA]
  refine ⟨?_, fun r hr => ?_, rfl⟩
  · simp only [D7, W7h, val7, R7, w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg,
      reduceCtorEq, ↓reduceIte]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    simp only [RegUpd.gpr_setReg, h0, h1, h2, h3, h4, h5, ↓reduceIte]

private theorem stable_ws (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : VG.Proof.X448.X86_64.Stable R7 s (.mem (wsm C o)) (wd s.mem base o) :=
  fun t hg hm _ hw => by
    have ht := hs.of (hg .rdi (by decide)) hw
    simp only [readSrc]
    rw [ld_wsm ht ho, hm]

private theorem rv_D7 (s : State) :
    VG.Proof.X448.X86_64.rv s [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r15] = D7 s := by
  simp only [VG.Proof.X448.X86_64.rv, D7, val7, R7, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero,
    Nat.add_zero]

private theorem csB_eq (C : Cfg) : csB C = VG.Impl.X448.X86_64.chain .sub .sbb R7
    [.mem (wsm C (C.mo + 8 * 0)), .mem (wsm C (C.mo + 8 * 1)), .mem (wsm C (C.mo + 8 * 2)),
      .mem (wsm C (C.mo + 8 * 3)), .mem (wsm C (C.mo + 8 * 4)), .mem (wsm C (C.mo + 8 * 5)), .imm 0] := rfl

theorem csB_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (csB C)) s fun t => ∃ c : Bool, t.cf = some c ∧
      D7 t + val6 (fun i => (Wb s.mem base C.mo i).toNat) = D7 s + (2 ^ 64) ^ 7 * c.toNat ∧
      GKeep R7 s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block (csB C)) s fun t => restM t = restM s := by
    have l0 := ws_rw hs (o := C.mo + 8 * 0) (by omega)
    have l1 := ws_rw hs (o := C.mo + 8 * 1) (by omega)
    have l2 := ws_rw hs (o := C.mo + 8 * 2) (by omega)
    have l3 := ws_rw hs (o := C.mo + 8 * 3) (by omega)
    have l4 := ws_rw hs (o := C.mo + 8 * 4) (by omega)
    have l5 := ws_rw hs (o := C.mo + 8 * 5) (by omega)
    irun [csB, State.load64, ea_wsm, l0, l1, l2, l3, l4, l5, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [csB_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.sub_chain_ok R7 s .rax [.rbx, .rcx, .rdx, .rsi, .r8, .r15]
    (.mem (wsm C (C.mo + 8 * 0))) [.mem (wsm C (C.mo + 8 * 1)), .mem (wsm C (C.mo + 8 * 2)),
      .mem (wsm C (C.mo + 8 * 3)), .mem (wsm C (C.mo + 8 * 4)), .mem (wsm C (C.mo + 8 * 5)), .imm 0]
    (wd s.mem base (C.mo + 8 * 0)) [wd s.mem base (C.mo + 8 * 1), wd s.mem base (C.mo + 8 * 2),
      wd s.mem base (C.mo + 8 * 3), wd s.mem base (C.mo + 8 * 4), wd s.mem base (C.mo + 8 * 5), 0]
    (fun _ h => h) (by decide) rfl (stable_ws C hs (by omega))
    (.cons (stable_ws C hs (by omega)) (.cons (stable_ws C hs (by omega)) (.cons (stable_ws C hs (by omega))
      (.cons (stable_ws C hs (by omega)) (.cons (stable_ws C hs (by omega)) (.cons (stable_imm0 _ _) .nil)))))))
    A).mono fun t ⟨⟨c', hc, hv, hk⟩, hr⟩ => ?_
  rw [rv_D7, rv_D7, Nat.pow_mul] at hv
  rw [show (Reg.rax :: [Reg.rbx, .rcx, .rdx, .rsi, .r8, .r15]).length = 7 from rfl] at hv
  refine ⟨c', hc, ?_, hk.1, hr, hk.2.1⟩
  simp only [VG.Proof.X448.X86_64.wv, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hv
  simp only [val6, Wb]
  omega

/-- Words `vs` written from `o` on. -/
def wrs (m : Mem) (base : Addr) (o : Nat) : List (BitVec 64) → Mem
  | [] => m
  | v :: vs => wrs (m.writeW (VG.Proof.Mont.off base o) v) base (o + 8) vs

/-- The value of words, lowest first. -/
def lv : List (BitVec 64) → Nat
  | [] => 0
  | v :: vs => v.toNat + 2 ^ 64 * lv vs

theorem wrs_outside (base : Addr) : ∀ (vs : List (BitVec 64)) (m : Mem) (o : Nat), o + 8 * vs.length ≤ 2 ^ 64 →
    VG.Proof.Mont.Outside base o (8 * vs.length) m (wrs m base o vs)
  | [], m, o, _ => VG.Proof.Mont.Outside.refl base o _ m
  | v :: vs, m, o, h => by
    simp only [List.length_cons] at h
    have h1 := VG.Proof.Mont.writeW_outside m base v (d := o) (by omega)
    have h2 := wrs_outside base vs (m.writeW (VG.Proof.Mont.off base o) v) (o + 8) (by omega)
    simp only [wrs, List.length_cons]
    exact (h1.mono (by omega) (by omega)).trans (h2.mono (by omega) (by omega))

theorem wrs_val (base : Addr) : ∀ (vs : List (BitVec 64)) (m : Mem) (o : Nat), o + 8 * vs.length ≤ 2 ^ 64 →
    VG.Proof.Mont.wordsVal (wrs m base o vs) base o vs.length = lv vs
  | [], _, _, _ => rfl
  | v :: vs, m, o, h => by
    simp only [List.length_cons] at h
    simp only [wrs, List.length_cons, VG.Proof.Mont.wordsVal, lv]
    rw [wrs_val base vs _ (o + 8) (by omega),
      (wrs_outside base vs (m.writeW (VG.Proof.Mont.off base o) v) (o + 8) (by omega)).word (d := o)
        (Or.inl (by omega)) (by omega), VG.Proof.Mont.word_writeW_self]

/-- The six words of the result stored: `r9`–`r14` if `CF`, else `rax`–`r8`. -/
def sel (s : State) (c : Bool) : List (BitVec 64) :=
  [if c then s.gpr .r9 else s.gpr .rax, if c then s.gpr .r10 else s.gpr .rbx,
    if c then s.gpr .r11 else s.gpr .rcx, if c then s.gpr .r12 else s.gpr .rdx,
    if c then s.gpr .r13 else s.gpr .rsi, if c then s.gpr .r14 else s.gpr .r8]

theorem csC_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hout : C.out + 48 ≤ Z)
    {c : Bool} (hc : s.cf = some c) :
    WP isa (.block (csC C)) s fun t => t.mem = wrs s.mem base C.out (sel s c) ∧
      GKeep [.rax, .rbx, .rcx, .rdx, .rsi, .r8] s t ∧ restM t = restM s := by
  simp only [csC]
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs (r := .rax) (a := .r9) (by decide) (by omega) hc).mono fun t1 ⟨e1, m1, g1, c1, r1⟩ => ?_
  have hs1 := hs.of (g1 .rdi (by decide)) (restM_wr r1)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs1 (r := .rbx) (a := .r10) (by decide) (by omega) (c1.trans hc)).mono
    fun t2 ⟨e2, m2, g2, c2, r2⟩ => ?_
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs2 (r := .rcx) (a := .r11) (by decide) (by omega) (c2.trans (c1.trans hc))).mono
    fun t3 ⟨e3, m3, g3, c3, r3⟩ => ?_
  have hs3 := hs2.of (g3 .rdi (by decide)) (restM_wr r3)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs3 (r := .rdx) (a := .r12) (by decide) (by omega) (c3.trans (c2.trans (c1.trans hc)))).mono
    fun t4 ⟨e4, m4, g4, c4, r4⟩ => ?_
  have hs4 := hs3.of (g4 .rdi (by decide)) (restM_wr r4)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs4 (r := .rsi) (a := .r13) (by decide) (by omega)
    (c4.trans (c3.trans (c2.trans (c1.trans hc))))).mono fun t5 ⟨e5, m5, g5, c5, r5⟩ => ?_
  have hs5 := hs4.of (g5 .rdi (by decide)) (restM_wr r5)
  refine (cst_ok C hs5 (r := .r8) (a := .r14) (by decide) (by omega)
    (c5.trans (c4.trans (c3.trans (c2.trans (c1.trans hc)))))).mono fun t ⟨e6, m6, g6, c6, r6⟩ => ?_
  have k1 : ∀ r, r ∉ [Reg.rax] → t1.gpr r = s.gpr r := g1
  have k2 : ∀ r, r ∉ [Reg.rax, .rbx] → t2.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2), k1 r (by simp [hr.1])]
  have k3 : ∀ r, r ∉ [Reg.rax, .rbx, .rcx] → t3.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2),
      k2 r (by simp [hr.1, hr.2.1])]
  have k4 : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx] → t4.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2.2),
      k3 r (by simp [hr.1, hr.2.1, hr.2.2.1])]
  have k5 : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi] → t5.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2.2.2),
      k4 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1])]
  refine ⟨?_, fun r hr => ?_, r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1))))⟩
  · rw [m6, m5, m4, m3, m2, m1, k5 .r14 (by decide), k5 .r8 (by decide), k4 .r13 (by decide),
      k4 .rsi (by decide), k3 .r12 (by decide), k3 .rdx (by decide), k2 .r11 (by decide), k2 .rcx (by decide),
      k1 .r10 (by decide), k1 .rbx (by decide)]
    simp only [sel, wrs]
    rw [show C.out + 8 * 0 = C.out by omega, show C.out + 8 * 1 = C.out + 8 by omega,
      show C.out + 8 * 2 = C.out + 8 + 8 by omega, show C.out + 8 * 3 = C.out + 8 + 8 + 8 by omega,
      show C.out + 8 * 4 = C.out + 8 + 8 + 8 + 8 by omega, show C.out + 8 * 5 = C.out + 8 + 8 + 8 + 8 + 8 by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g6 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2.2.2.2),
      k5 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1])]

theorem D7_split (s : State) : D7 s = lv (sel s false) + (2 ^ 64) ^ 6 * (s.gpr .r15).toNat := by
  simp only [D7, val7, lv, sel, R7, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte]
  ring

theorem W7h_split (s : State) : W7h s = lv (sel s true) + (2 ^ 64) ^ 6 * (s.gpr .r15).toNat := by
  simp only [W7h, val7, lv, sel, w, W8, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte]
  ring

theorem lv_lt6 (s : State) (c : Bool) : lv (sel s c) < (2 ^ 64) ^ 6 := by
  have := (s.gpr .rax).isLt; have := (s.gpr .rbx).isLt; have := (s.gpr .rcx).isLt
  have := (s.gpr .rdx).isLt; have := (s.gpr .rsi).isLt; have := (s.gpr .r8).isLt
  have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
  have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt
  cases c <;> simp only [lv, sel, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The conditional subtraction: `W mod m` to `[out]`, for `W < 2 m`. -/
theorem csc_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z)
    (hout : C.out + 48 ≤ Z) (hW : W7h s < 2 * val6 (fun i => (Wb s.mem base C.mo i).toNat)) :
    WP isa (.block (csc C)) s fun t =>
      VG.Proof.Mont.wordsVal t.mem base C.out 6 = W7h s % val6 (fun i => (Wb s.mem base C.mo i).toNat) ∧
      VG.Proof.Mont.Outside base C.out 48 s.mem t.mem ∧
      GKeep [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r15] s t ∧ restM t = restM s := by
  have hz : C.out + 48 ≤ 2 ^ 64 := by have := hs.nowrap; omega
  rw [csc_eq, WP.block_append_iff]
  refine (csA_ok s).mono fun t1 ⟨d1, g1, r1, m1⟩ => ?_
  have hs1 := hs.of (g1 .rdi (by decide)) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (csB_ok C hs1 hmo).mono fun t2 ⟨c, hc, d2, g2, r2, m2⟩ => ?_
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  refine (csC_ok C hs2 hout hc).mono fun t ⟨m3, g3, r3⟩ => ⟨?_, ?_, fun r hr => ?_, r3.trans (r2.trans r1)⟩
  · have hl : C.out + 8 * (sel t2 c).length ≤ 2 ^ 64 := by
      simp only [sel, List.length_cons, List.length_nil]; omega
    rw [m3, show (6 : Nat) = (sel t2 c).length from rfl, wrs_val base _ _ _ hl]
    rw [m1] at d2
    have hM := val6_lt (Wb s.mem base C.mo)
    have e9 : ∀ r, r ∈ [Reg.r9, .r10, .r11, .r12, .r13, .r14] → t2.gpr r = s.gpr r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [g2 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide),
        g1 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)]
    have hs9 : sel t2 true = sel s true := by
      simp only [sel, ↓reduceIte, e9 .r9 (by decide), e9 .r10 (by decide), e9 .r11 (by decide),
        e9 .r12 (by decide), e9 .r13 (by decide), e9 .r14 (by decide)]
    have hsp := W7h_split s
    have hdp := D7_split t2
    have l1 := lv_lt6 t2 false
    have l2 := lv_lt6 s true
    rw [d1] at d2
    generalize val6 (fun i => (Wb s.mem base C.mo i).toNat) = M at *
    cases c
    · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at d2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hs9, Nat.mod_eq_of_lt (by simp only [Bool.toNat_true] at d2; omega)]
      simp only [Bool.toNat_true] at d2
      omega
  · have hl : C.out + 8 * (sel t2 c).length ≤ 2 ^ 64 := by
      simp only [sel, List.length_cons, List.length_nil]; omega
    rw [m3, m2, m1]
    exact (wrs_outside base _ _ _ hl).mono (by omega) (by simp only [sel, List.length_cons, List.length_nil]; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
    rw [g3 r (by simp [h0, h1, h2, h3, h4, h5]), g2 r (by simp [R7, h0, h1, h2, h3, h4, h5, h6]),
      g1 r (by simp [h0, h1, h2, h3, h4, h5])]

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
