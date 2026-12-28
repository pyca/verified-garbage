module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfOps
public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombStep
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HalfSel
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfVal
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfChk
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfPts
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb8
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Mont.WordsCanonical

-- separate module: the comb's whole proof, built in parallel with the signature's other modules

/-!
# P-384's comb of eight lanes on x86-64 with AVX512_IFMA: its selections, and `[k]G`
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.CombSel.Half

/-!
## The selections (`HalfSel.sel`)

The registers' eight quadwords are followed through the code as in `P384CombSel.lean`. Quadword `4 h + t` of leaf `i` is
entry `colEnt` of comb `i + 8 h` for the digit of round `t`, its `y` negated where the digit's top tooth is set (`selV`):
minus the digit's multiple of the point (`selV_pt`).
-/

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384.CombSel (tl twoP)
open VG.Impl.Fe48.X86_64.P384.HalfSel
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-! ## Broadcasts to eight quadwords -/

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- `vpbroadcastq zmm d, [b + o]`. -/
theorem bc_ok {d : Nat} (hd : d < 32) {b : Reg} {o : Nat}
    (hr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr b + BitVec.ofNat 64 o) 8) {x : BitVec 64}
    (hx : s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 o) 64 = x) (h0 : Same s₀ s) (h : RegsAre s E)
    (kk : ∀ t, Same s₀ t → RegsAre t (upd E d fun _ => x) → WP isa (.block is) t P) :
    WP isa (.block (bc d b o :: is)) s P := by
  have ea : s.ea (at_ b o) = s₀.gpr b + BitVec.ofNat 64 o := by rw [ea_at, h0.gpr]
  refine step_ok (f := fun _ => x ++ x) hd ?_ (fun q _ => ?_) h0 h kk
  · show (if (s.ea (at_ b o)).toNat % 1 = 0 then (s.loadZ (s.ea (at_ b o)) 8).map _ else none) = _
    rw [ite_eq_left (Nat.mod_one _), State.loadZ, ea, h0.rd, h0.wr, ite_eq_left hr, h0.mem]
    have e : ((s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 o) (8 * 8)).setWidth 512).setWidth 64 = x :=
      ((BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)).trans hx
    simp only [Option.map_some, EMemOp.lane, e]
  · rw [qword_r10 _ _ (Nat.mod_lt _ (by decide))]; split <;> rfl

/-- A step's result with the registers as an opaque function: register `d` holds `v`, the others what they held. -/
theorem absk {d : Nat} {v : Nat → BitVec 64}
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, n ≠ d → E' n = E n) → (∀ q, E' d q = v q) → WP isa (.block is) t P) :
    ∀ t, Same s₀ t → RegsAre t (upd E d v) → WP isa (.block is) t P :=
  fun t h r => k t _ h r (fun n hn => upd_ne E v hn) (fun q => by rw [upd_eq])

end

/-! ## The digits -/

/-- The scalar's bits of quadword `q`: comb `i`'s (`XA`) in the low four, comb `i + 8`'s (`XB`) in the high ones. -/
def X8 (XA XB : BitVec 64) (q : Nat) : BitVec 64 := if q < 4 then XA else XB

theorem k240 : ∀ q < 8, (BitVec.ofNat 64 240).getLsbD q = !decide (q < 4) := by decide

theorem consts_get (p : Nat) {i : Nat} (hi : i < 13) : (consts p).getD i 0 =
    [0, 63, 62, 61, 0, 63, 62, 61, 0x11111, 0x1111, 0x1E + 0x1E * 2 ^ 32, 2 ^ 32, 2 ^ 48 - 1].getD i 0 := by
  rw [consts, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi), ← List.getD_eq_getElem?_getD]

theorem consts_lo (p : Nat) : (consts p).getD 8 0 = 0x11111 ∧ (consts p).getD 9 0 = 0x1111 ∧
    (consts p).getD 10 0 = 0x1E + 0x1E * 2 ^ 32 ∧ (consts p).getD 11 0 = 2 ^ 32 ∧ (consts p).getD 12 0 = 2 ^ 48 - 1 := by
  rw [consts_get p (by decide), consts_get p (by decide), consts_get p (by decide), consts_get p (by decide),
    consts_get p (by decide)]
  decide

theorem consts_rot (p : Nat) : ∀ q < 8, BitVec.ofNat 64 ((consts p).getD q 0) = BitVec.ofNat 64 ((64 - q % 4) % 64) := by
  intro q hq
  rw [consts_get p (by omega)]
  revert q; decide

/-- The constants of `HalfSel` at `K + SC`. -/
def CstOk (m : Mem) (K : Addr) (p : Nat) : Prop :=
  ∀ i < 21, m.readW (K + BitVec.ofNat 64 (SC + 8 * i)) 64 = BitVec.ofNat 64 ((consts p).getD i 0)

section
variable {s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

theorem digits_ok {p : Nat} {A K : Addr} (hbx : s.gpr .rbx = A) (h10 : s.gpr .r10 = K)
    (hA : InRegions (s.rd ++ s.wr) A 32) (hKr : InRegions (s.rd ++ s.wr) (K + BitVec.ofNat 64 SC) 168)
    (hK : CstOk s.mem K p) (hE : RegsAre s E)
    (k : ∀ t E', (∀ x, x ≠ .rax → t.gpr x = s.gpr x) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      (∀ k, k ≠ .k7 → t.kreg k = s.kreg k) → t.kreg .k7 = BitVec.ofNat 64 240 → RegsAre t E' →
      (∀ q < 8, E' 4 q = qI (Ld (X8 (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64) q) (q % 4))) →
      (∀ q < 8, E' 16 q = mask (eb (X8 (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64) q) (q % 4) 4)) →
      (∀ q < 8, E' 17 q = mask (top (X8 (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64) q) (q % 4))) →
      WP isa (.block is) t P) :
    WP isa (.block (digits ++ is)) s P := by
  generalize hXA : s.mem.readW A 64 = XA at k
  generalize hXB : s.mem.readW (A + BitVec.ofNat 64 24) 64 = XB at k
  simp only [digits, List.cons_append, List.nil_append]
  refine kmov_ok (k := .k7) (c := 240) (by decide) hE fun s2 g2 m2 rd2 wr2 kk2 ko2 r2 => ?_
  have kr : ∀ o n, SC ≤ o → o + n ≤ SC + 168 → InRegions (s2.rd ++ s2.wr) (s2.gpr .r10 + BitVec.ofNat 64 o) n := fun o n ho hn => by
    rw [g2 _ (by decide), h10, rd2, wr2]
    have := sub_in (o := o - SC) (k := n) hKr (by omega)
    rwa [ofNat_add_ofNat, show SC + (o - SC) = o by omega] at this
  have kv : ∀ i < 21, s2.mem.readW (s2.gpr .r10 + BitVec.ofNat 64 (SC + 8 * i)) 64 = BitVec.ofNat 64 ((consts p).getD i 0) :=
    fun i hi => by rw [g2 _ (by decide), h10, m2]; exact hK i hi
  refine bc_ok (s₀ := s2) (d := 5) (b := .rbx) (o := 0) (by decide)
    (by rw [g2 _ (by decide), hbx, rd2, wr2]; exact sub_in hA (by omega))
    (x := XA) (by rw [g2 _ (by decide), hbx, m2, ← hXA, show A + BitVec.ofNat 64 0 = A from BitVec.add_zero A])
    (Same.refl s2) r2 (absk fun t3 E3 h3 r3 o3 n3 => ?_)
  refine bc_ok (d := 7) (b := .rbx) (o := 24) (by decide)
    (by rw [g2 _ (by decide), hbx, rd2, wr2]; exact sub_in hA (by omega)) (x := XB)
    (by rw [g2 _ (by decide), hbx, m2, hXB]) h3 r3 (absk fun t4 E4 h4 r4 o4 n4 => ?_)
  refine blend_ok (d := 5) (a := 5) (b := 7) (by decide) (by decide) (by decide) (k := .k7) (by decide) h4 r4
    (absk fun t5 E5 h5 r5 o5 n5 => ?_)
  refine load_ok (d := 6) (o := SC) (by decide) (kr _ _ (Nat.le_refl _) (by omega))
    (V := fun q => BitVec.ofNat 64 ((consts p).getD q 0))
    (fun q hq => by rw [ofNat_add_ofNat]; exact kv q (by omega)) h5 r5 (absk fun t6 E6 h6 r6 o6 n6 => ?_)
  refine rolv_ok (d := 5) (a := 5) (b := 6) (by decide) (by decide) (by decide) h6 r6 (absk fun t7 E7 h7 r7 o7 n7 => ?_)
  have Y7 : ∀ q < 8, E7 5 q = Yv (X8 XA XB q) (q % 4) := fun q hq => by
    rw [n7, n6, o6 5 (by decide), n5, kk2, k240 q hq, n4, o4 5 (by decide), n3, consts_rot p q hq]
    unfold X8 Yv
    by_cases e : q < 4 <;> simp [e]
  refine sll_ok (d := 17) (a := 5) (by decide) (by decide) (by decide) h7 r7 (absk fun t8 E8 h8 r8 o8 n8 => ?_)
  refine sra_ok (d := 17) (a := 17) (by decide) (by decide) _ h8 r8 (absk fun t9 E9 h9 r9 o9 n9 => ?_)
  refine bc_ok (d := 8) (b := .r10) (o := K01) (by decide) (kr _ _ (by decide) (by decide)) (x := BitVec.ofNat 64 0x11111)
    ((kv 8 (by decide)).trans (congrArg _ (consts_lo p).1)) h9 r9 (absk fun t10 E10 h10 r10 o10 n10 => ?_)
  refine tern_ok (d := 5) (a := 17) (b := 8) (by decide) (by decide) (by decide) _ h10 r10
    (absk fun t11 E11 h11 r11 o11 n11 => ?_)
  refine sll_ok (d := 16) (a := 5) (by decide) (by decide) (by decide) h11 r11 (absk fun t12 E12 h12 r12 o12 n12 => ?_)
  refine sra_ok (d := 16) (a := 16) (by decide) (by decide) _ h12 r12 (absk fun t14 E14 h14 r14 o14 n14 => ?_)
  refine bc_ok (d := 9) (b := .r10) (o := K4) (by decide) (kr _ _ (by decide) (by decide)) (x := BitVec.ofNat 64 0x1111)
    ((kv 9 (by decide)).trans (congrArg _ (consts_lo p).2.1)) h14 r14 (absk fun t15 E15 h15 r15 o15 n15 => ?_)
  refine and_ok (d := 11) (a := 5) (b := 9) (by decide) (by decide) (by decide) h15 r15
    (absk fun t16 E16 h16 r16 o16 n16 => ?_)
  refine srl_ok (d := 12) (a := 11) (by decide) (by decide) (by decide) h16 r16 (absk fun t17 E17 h17 r17 o17 n17 => ?_)
  refine srl_ok (d := 13) (a := 11) (by decide) (by decide) (by decide) h17 r17 (absk fun t18 E18 h18 r18 o18 n18 => ?_)
  refine srl_ok (d := 14) (a := 11) (by decide) (by decide) (by decide) h18 r18 (absk fun t19 E19 h19 r19 o19 n19 => ?_)
  refine tern_ok (d := 11) (a := 12) (b := 13) (by decide) (by decide) (by decide) _ h19 r19
    (absk fun t20 E20 h20 r20 o20 n20 => ?_)
  refine or_ok (d := 11) (a := 11) (b := 14) (by decide) (by decide) (by decide) h20 r20
    (absk fun t21 E21 h21 r21 o21 n21 => ?_)
  refine sll_ok (d := 12) (a := 11) (by decide) (by decide) (by decide) h21 r21 (absk fun t22 E22 h22 r22 o22 n22 => ?_)
  refine sll_ok (d := 13) (a := 11) (by decide) (by decide) (by decide) h22 r22 (absk fun t23 E23 h23 r23 o23 n23 => ?_)
  refine bc_ok (d := 4) (b := .r10) (o := CIDX) (by decide) (kr _ _ (by decide) (by decide)) (x := BitVec.ofNat 64 (0x1E + 0x1E * 2 ^ 32))
    ((kv 10 (by decide)).trans (congrArg _ (consts_lo p).2.2.1)) h23 r23 (absk fun t24 E24 h24 r24 o24 n24 => ?_)
  refine tern_ok (d := 4) (a := 12) (b := 13) (by decide) (by decide) (by decide) _ h24 r24
    (absk fun t25 E25 h25 r25 o25 n25 => ?_)
  refine bc_ok (d := 15) (b := .r10) (o := ONE32) (by decide) (kr _ _ (by decide) (by decide)) (x := BitVec.ofNat 64 (2 ^ 32))
    ((kv 11 (by decide)).trans (congrArg _ (consts_lo p).2.2.2.1)) h25 r25 (absk fun t26 E26 h26 r26 o26 n26 => ?_)
  refine or_ok (d := 4) (a := 4) (b := 15) (by decide) (by decide) (by decide) h26 r26
    (absk fun t27 E27 h27 r27 o27 n27 => ?_)
  have hT : ∀ q, q % 4 < 4 := fun q => Nat.mod_lt _ (by decide)
  have M9 : ∀ q < 8, E9 17 q = Mv (X8 XA XB q) (q % 4) := fun q hq => by rw [n9, n8, Y7 q hq]; rfl
  have Y11 : ∀ q < 8, E11 5 q = Y5 (X8 XA XB q) (q % 4) := fun q hq => by
    rw [n11, o10 5 (by decide), o9 5 (by decide), o8 5 (by decide), Y7 q hq, n10, o10 17 (by decide), M9 q hq]; rfl
  refine k t27 E27 (fun x hx => by rw [h27.gpr, g2 x hx]) (by rw [h27.mem, m2]) (by rw [h27.rd, rd2])
    (by rw [h27.wr, wr2]) (fun k hk => by rw [h27.kreg, ko2 k hk]) (by rw [h27.kreg, kk2]) r27
    (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
  · have Y15 : E15 5 q = Y5 (X8 XA XB q) (q % 4) := by
      rw [o15 5 (by decide), o14 5 (by decide), o12 5 (by decide), Y11 q hq]
    have z16 : E16 11 q = Y5 (X8 XA XB q) (q % 4) &&& BitVec.ofNat 64 0x1111 := by rw [n16, Y15, n15]
    have z21 : E21 11 q = ternW (Y5 (X8 XA XB q) (q % 4) &&& BitVec.ofNat 64 0x1111)
        ((Y5 (X8 XA XB q) (q % 4) &&& BitVec.ofNat 64 0x1111) >>> (3 : BitVec 8).toNat)
        ((Y5 (X8 XA XB q) (q % 4) &&& BitVec.ofNat 64 0x1111) >>> (6 : BitVec 8).toNat)
        (tl fun a b c => a || b || c) ||| (Y5 (X8 XA XB q) (q % 4) &&& BitVec.ofNat 64 0x1111) >>> (9 : BitVec 8).toNat := by
      simp (disch := decide) only [n21, n20, n19, n18, n17, o20, o19, o18, o17]
      rw [z16]
    simp (disch := decide) only [n27, n26, n25, n24, n23, n22, o26, o24, o23, o22]
    rw [z21]
    exact idx_eq _ (hT q)
  · simp (disch := decide) only [o27, o26, o25, o24, o23, o22, o21, o20, o19, o18, o17, o16, o15]
    rw [n14, n12, Y11 q hq]
    exact hi_eq _ (hT q)
  · simp (disch := decide) only [o27, o26, o25, o24, o23, o22, o21, o20, o19, o18, o17, o16, o15, o14, o12, o11, o10]
    rw [M9 q hq]; exact Mv_eq _ (hT q)
end

/-! ## A column of both combs -/

/-- The table of quadword `q`'s comb: `T` for the low four, eight combs on for the high ones. -/
def T8 (T : Addr) (q : Nat) : Addr := if q < 4 then T else T + BitVec.ofNat 64 24576

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- Column `l` of the combs at `rdx = T` and `T + 24576`, chosen into `zmm r`: in quadword `q`, word `l` of entry
`L q + 16 H q` of quadword `q`'s comb. -/
theorem col_ok {l r : Nat} (hl : l < 12) (hr : 20 ≤ r) (hr' : r < 32) {T : Addr} (hdx : s₀.gpr .rdx = T)
    (hT : InRegions (s₀.rd ++ s₀.wr) T 27648) (h0 : Same s₀ s) (hE : RegsAre s E) {L : Nat → Nat}
    (hL : ∀ q < 8, L q < 16) (h4 : ∀ q < 8, E 4 q = qI (L q)) {H : Nat → Bool} (h16 : ∀ q < 8, E 16 q = mask (H q))
    (hk7 : s₀.kreg .k7 = BitVec.ofNat 64 240)
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, (n = 4 ∨ 9 ≤ n) → n ≠ r → E' n = E n) →
      (∀ q < 8, E' r q = s₀.mem.readW (T8 T q + BitVec.ofNat 64 (256 * l + 8 * (L q + 16 * (H q).toNat))) 64) →
      WP isa (.block is) t P) :
    WP isa (.block (column l r ++ is)) s P := by
  have ld : ∀ o, o + 64 ≤ 27648 → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdx + BitVec.ofNat 64 o) 64 := fun o ho => by
    rw [hdx]; exact sub_in hT ho
  have lA : ∀ c, ∀ q < 8, s₀.mem.readW (s₀.gpr .rdx + BitVec.ofNat 64 (256 * l + c) + BitVec.ofNat 64 (8 * q)) 64 =
      s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + c + 8 * q)) 64 := fun c q _ => by rw [hdx, ofNat_add_ofNat]
  have lB : ∀ c, ∀ q < 8, s₀.mem.readW (s₀.gpr .rdx + BitVec.ofNat 64 (24576 + 256 * l + c) + BitVec.ofNat 64 (8 * q)) 64 =
      s₀.mem.readW (T + BitVec.ofNat 64 24576 + BitVec.ofNat 64 (256 * l + c + 8 * q)) 64 := fun c q _ => by
    rw [hdx, ofNat_add_ofNat, ofNat_add_ofNat, show 24576 + 256 * l + c + 8 * q = 24576 + (256 * l + c + 8 * q) by omega]
  have lA0 := lA 0; have lB0 := lB 0
  simp only [Nat.add_zero] at lA0 lB0
  unfold column
  simp only [List.cons_append, List.nil_append]
  refine load_ok (d := 0) (o := 256 * l) (by decide) (ld _ (by omega)) lA0 h0 hE (absk fun t1 E1 h1 r1 o1 n1 => ?_)
  refine load_ok (d := 1) (o := 256 * l + 64) (by decide) (ld _ (by omega)) (lA 64) h1 r1 (absk fun t2 E2 h2 r2 o2 n2 => ?_)
  refine load_ok (d := 2) (o := 256 * l + 128) (by decide) (ld _ (by omega)) (lA 128) h2 r2 (absk fun t3 E3 h3 r3 o3 n3 => ?_)
  refine load_ok (d := 3) (o := 256 * l + 192) (by decide) (ld _ (by omega)) (lA 192) h3 r3 (absk fun t4 E4 h4' r4 o4 n4 => ?_)
  refine load_ok (d := 5) (o := 24576 + 256 * l) (by decide) (ld _ (by omega)) lB0 h4' r4 (absk fun t5 E5 h5 r5 o5 n5 => ?_)
  refine load_ok (d := 6) (o := 24576 + 256 * l + 64) (by decide) (ld _ (by omega)) (lB 64) h5 r5
    (absk fun t6 E6 h6 r6 o6 n6 => ?_)
  refine load_ok (d := 7) (o := 24576 + 256 * l + 128) (by decide) (ld _ (by omega)) (lB 128) h6 r6
    (absk fun t7 E7 h7 r7 o7 n7 => ?_)
  refine load_ok (d := 8) (o := 24576 + 256 * l + 192) (by decide) (ld _ (by omega)) (lB 192) h7 r7
    (absk fun t8 E8 h8 r8 o8 n8 => ?_)
  have i8 : ∀ q < 8, E8 4 q = qI (L q) := fun q hq => by
    simp (disch := decide) only [o8, o7, o6, o5, o4, o3, o2, o1]; exact h4 q hq
  refine perm_ok (d := 0) (b := 1) (by decide) (by decide) hL h8 r8 i8 (absk fun t9 E9 h9 r9 o9 n9 => ?_)
  have i9 : ∀ q < 8, E9 4 q = qI (L q) := fun q hq => by rw [o9 4 (by decide)]; exact i8 q hq
  refine perm_ok (d := 2) (b := 3) (by decide) (by decide) hL h9 r9 i9 (absk fun t10 E10 h10 r10 o10 n10 => ?_)
  refine tern_ok (d := 0) (a := 2) (b := 16) (by decide) (by decide) (by decide) _ h10 r10
    (absk fun t11 E11 h11 r11 o11 n11 => ?_)
  have i11 : ∀ q < 8, E11 4 q = qI (L q) := fun q hq => by rw [o11 4 (by decide), o10 4 (by decide)]; exact i9 q hq
  refine perm_ok (d := 5) (b := 6) (by decide) (by decide) hL h11 r11 i11 (absk fun t12 E12 h12 r12 o12 n12 => ?_)
  have i12 : ∀ q < 8, E12 4 q = qI (L q) := fun q hq => by rw [o12 4 (by decide)]; exact i11 q hq
  refine perm_ok (d := 7) (b := 8) (by decide) (by decide) hL h12 r12 i12 (absk fun t13 E13 h13 r13 o13 n13 => ?_)
  refine tern_ok (d := 5) (a := 7) (b := 16) (by decide) (by decide) (by decide) _ h13 r13
    (absk fun t14 E14 h14 r14 o14 n14 => ?_)
  refine blend_ok (d := r) (a := 0) (b := 5) (by omega) (by decide) (by decide) (k := .k7) (by decide) h14 r14
    (absk fun t15 E15 h15 r15 o15 n15 => ?_)
  refine k t15 E15 h15 r15 (fun n hn hnr => ?_) (fun q hq => ?_)
  · rw [o15 n hnr]
    simp (disch := omega) only [o14, o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]
  · have hLq := hL q hq
    have e16 : E10 16 q = mask (H q) := by
      simp (disch := decide) only [o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]; exact h16 q hq
    have e16' : E13 16 q = mask (H q) := by
      simp (disch := decide) only [o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]; exact h16 q hq
    have a9 : E9 0 q = s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + 8 * L q)) 64 := by
      rw [n9]
      simp (disch := decide) only [o8, o7, o6, o5, o4, o3, o2]
      rw [n1, n2]; exact perm_val _ _ _ hLq
    have a10 : E10 2 q = s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + 128 + 8 * L q)) 64 := by
      rw [n10]
      simp (disch := decide) only [o9, o8, o7, o6, o5, o4]
      rw [n3, n4]; exact perm_val2 _ _ _ hLq
    have a11 : E11 0 q = s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + 8 * (L q + 16 * (H q).toNat))) 64 := by
      rw [n11, o10 0 (by decide), a9, a10, e16, tern_sel, sel_val]
    have b12 : E12 5 q = s₀.mem.readW (T + BitVec.ofNat 64 24576 + BitVec.ofNat 64 (256 * l + 8 * L q)) 64 := by
      rw [n12]
      simp (disch := decide) only [o11, o10, o9, o8, o7, o6]
      rw [n5, n6]; exact perm_val _ _ _ hLq
    have b13 : E13 7 q = s₀.mem.readW (T + BitVec.ofNat 64 24576 + BitVec.ofNat 64 (256 * l + 128 + 8 * L q)) 64 := by
      rw [n13]
      simp (disch := decide) only [o12, o11, o10, o9, o8]
      rw [n7, n8]; exact perm_val2 _ _ _ hLq
    have b14 : E14 5 q = s₀.mem.readW (T + BitVec.ofNat 64 24576 +
        BitVec.ofNat 64 (256 * l + 8 * (L q + 16 * (H q).toNat))) 64 := by
      rw [n14, o13 5 (by decide), b12, b13, e16', tern_sel, sel_val]
    rw [n15, hk7, k240 q hq, o14 0 (by decide), o13 0 (by decide), o12 0 (by decide), a11, b14]
    unfold T8
    by_cases e : q < 4 <;> simp [e]
end

/-- After the first `n` columns of coordinate `a` from `s₀`. -/
structure CK (s₀ : State) (T : Addr) (a : Nat) (L : Nat → Nat) (H N : Nat → Bool) (n : Nat) (t : State) : Prop where
  same : Same s₀ t
  regs : ∃ E, RegsAre t E ∧ (∀ q < 8, E 4 q = qI (L q)) ∧ (∀ q < 8, E 16 q = mask (H q)) ∧ (∀ q < 8, E 17 q = mask (N q)) ∧
    ∀ w < n, ∀ q < 8, E (20 + w) q =
      s₀.mem.readW (T8 T q + BitVec.ofNat 64 (256 * (6 * a + w) + 8 * (L q + 16 * (H q).toNat))) 64

theorem cols_ok {s₀ : State} {T : Addr} {a : Nat} (ha : a < 2) (hdx : s₀.gpr .rdx = T)
    (hT : InRegions (s₀.rd ++ s₀.wr) T 27648) (hk7 : s₀.kreg .k7 = BitVec.ofNat 64 240) {E : Nat → Nat → BitVec 64}
    (hE : RegsAre s₀ E) {L : Nat → Nat} (hL : ∀ q < 8, L q < 16) (h4 : ∀ q < 8, E 4 q = qI (L q)) {H N : Nat → Bool}
    (h16 : ∀ q < 8, E 16 q = mask (H q)) (h17 : ∀ q < 8, E 17 q = mask (N q)) :
    ∀ n ≤ 6, WP isa (.block ((List.range n).flatMap fun w => column (6 * a + w) (20 + w))) s₀ (CK s₀ T a L H N n)
  | 0, _ => WP.block_nil ⟨Same.refl _, ⟨E, hE, h4, h16, h17, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (cols_ok ha hdx hT hk7 hE hL h4 h16 h17 n (by omega)) fun t ck => ?_
    obtain ⟨E1, r1, i1, g1, f1, w1⟩ := ck.regs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_nil (column (6 * a + n) (20 + n))]
    refine col_ok (l := 6 * a + n) (r := 20 + n) (by omega) (by omega) (by omega) hdx hT ck.same r1 hL i1 g1 hk7
      fun t2 E2 h2 r2 o2 v2 => WP.block_nil ⟨h2, ⟨E2, r2, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun w hw q hq => ?_⟩⟩
    · rw [o2 4 (Or.inl rfl) (by omega)]; exact i1 q hq
    · rw [o2 16 (Or.inr (by decide)) (by omega)]; exact g1 q hq
    · rw [o2 17 (Or.inr (by decide)) (by omega)]; exact f1 q hq
    · by_cases e : w = n
      · subst e; exact v2 q hq
      · rw [o2 (20 + w) (Or.inr (by omega)) (by omega)]; exact w1 w (by omega) q hq

/-! ## The limbs -/

/-- `limb`'s code: limb `m` of the three words from `zmm w`, into `zmm d`. -/
def limbAt (d m w : Nat) : List Instr :=
  match m with
  | 0 => [.e5op (.bin .vpandq (vreg d) (vreg w) (vreg 15))]
  | 1 => [.e5op (.shift .vpsrlq (vreg d) (vreg w) 48), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 1)) 16),
      .e5op (.vpternlogq (vreg d) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | 2 => [.e5op (.shift .vpsrlq (vreg d) (vreg (w + 1)) 32), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 2)) 32),
      .e5op (.vpternlogq (vreg d) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | _ => [.e5op (.shift .vpsrlq (vreg d) (vreg (w + 2)) 16)]

theorem limb_at (j : Nat) : limb j = limbAt j (j % 4) (20 + 3 * (j / 4)) := rfl

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- Limb `m` of the three words from `zmm w` into `zmm d`, with the mask of 48 bits in `zmm15`. -/
theorem limbm_ok {d m w : Nat} (hd : d < 8) (hm : m < 4) (hw : 20 ≤ w) (hw' : w + 2 < 26) (h0 : Same s₀ s) (hE : RegsAre s E)
    {Z : Nat → Nat} (hW : ∀ i < 3, ∀ q < 8, E (w + i) q = wd (Z q) i)
    (h15 : ∀ q < 8, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1))
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, n ≠ d → n ≠ 27 → E' n = E n) →
      (∀ q < 8, E' d q = BitVec.ofNat 64 (lmb (Z q) m)) → WP isa (.block is) t P) :
    WP isa (.block (limbAt d m w ++ is)) s P := by
  have w0 : ∀ q < 8, E w q = wd (Z q) 0 := fun q hq => hW 0 (by decide) q hq
  have w1 : ∀ q < 8, E (w + 1) q = wd (Z q) 1 := fun q hq => hW 1 (by decide) q hq
  have w2 : ∀ q < 8, E (w + 2) q = wd (Z q) 2 := fun q hq => hW 2 (by decide) q hq
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> simp only [limbAt]
  · refine and_ok (d := d) (a := w) (b := 15) (by omega) (by omega) (by decide) h0 hE
      (absk fun t E' ht hr o n => k t E' ht hr (fun x h1 _ => o x h1) fun q hq => ?_)
    rw [n, w0 q hq, h15 q hq, limb0]
  · simp only [List.cons_append, List.nil_append]
    refine srl_ok (d := d) (a := w) (by omega) (by omega) (by decide) h0 hE (absk fun t1 E1 h1 r1 o1 n1 => ?_)
    refine sll_ok (d := 27) (a := w + 1) (by decide) (by omega) (by decide) h1 r1 (absk fun t2 E2 h2 r2 o2 n2 => ?_)
    refine tern_ok (d := d) (a := 27) (b := 15) (by omega) (by decide) (by decide) _ h2 r2
      (absk fun t3 E3 h3 r3 o3 n3 => k t3 E3 h3 r3 (fun x a b => by rw [o3 x a, o2 x b, o1 x a]) fun q hq => ?_)
    rw [n3, o2 d (by omega), n1, n2, o2 15 (by decide), o1 15 (by omega), o1 (w + 1) (by omega), w0 q hq, w1 q hq,
      h15 q hq, tern_or_and]
    exact limb1 _
  · simp only [List.cons_append, List.nil_append]
    refine srl_ok (d := d) (a := w + 1) (by omega) (by omega) (by decide) h0 hE (absk fun t1 E1 h1 r1 o1 n1 => ?_)
    refine sll_ok (d := 27) (a := w + 2) (by decide) (by omega) (by decide) h1 r1 (absk fun t2 E2 h2 r2 o2 n2 => ?_)
    refine tern_ok (d := d) (a := 27) (b := 15) (by omega) (by decide) (by decide) _ h2 r2
      (absk fun t3 E3 h3 r3 o3 n3 => k t3 E3 h3 r3 (fun x a b => by rw [o3 x a, o2 x b, o1 x a]) fun q hq => ?_)
    rw [n3, o2 d (by omega), n1, n2, o2 15 (by decide), o1 15 (by omega), o1 (w + 2) (by omega), w1 q hq, w2 q hq,
      h15 q hq, tern_or_and]
    exact limb2 _
  · refine srl_ok (d := d) (a := w + 2) (by omega) (by omega) (by decide) h0 hE
      (absk fun t E' ht hr o n => k t E' ht hr (fun x h1 _ => o x h1) fun q hq => ?_)
    rw [n, w2 q hq]; exact limb3 _

/-- Limb `j` of the coordinate's six words in `zmm20`–`zmm25` into `zmm j`. -/
theorem limb_ok {j : Nat} (hj : j < 8) (h0 : Same s₀ s) (hE : RegsAre s E) {Z : Nat → Nat}
    (hW : ∀ i < 6, ∀ q < 8, E (20 + i) q = wd (Z q) i) (h15 : ∀ q < 8, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1))
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, n ≠ j → n ≠ 27 → E' n = E n) →
      (∀ q < 8, E' j q = BitVec.ofNat 64 (lmb (Z q) j)) → WP isa (.block is) t P) :
    WP isa (.block (limb j ++ is)) s P := by
  have hg : j / 4 = 0 ∨ j / 4 = 1 := by omega
  rw [limb_at]
  rcases hg with hg | hg <;> rw [hg]
  · refine limbm_ok (m := j % 4) (w := 20 + 3 * 0) hj (Nat.mod_lt _ (by decide)) (by decide) (by decide) h0 hE
      (fun i hi q hq => by rw [show 20 + 3 * 0 + i = 20 + i by omega]; exact hW i (by omega) q hq) h15
      fun t E' ht hr o n => k t E' ht hr o fun q hq => ?_
    rw [n q hq, show j % 4 = j by omega]
  · refine limbm_ok (m := j % 4) (w := 20 + 3 * 1) (Z := fun q => Z q / 2 ^ 192) hj (Nat.mod_lt _ (by decide)) (by decide)
      (by decide) h0 hE (fun i hi q hq => by
        rw [show 20 + 3 * 1 + i = 20 + (3 + i) by omega, hW _ (by omega) q hq, wd_hi]) h15
      fun t E' ht hr o n => k t E' ht hr o fun q hq => ?_
    rw [n q hq, ← lmb_hi, show 4 + j % 4 = j by omega]
end

theorem consts_tp8 (p j : Nat) : (consts p).getD (13 + j) 0 = (twoP p).getD j 0 := by
  rw [consts, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD]
  simp

/-- After the first `n` limbs of coordinate `a` from `s`. -/
structure LK (s : State) (p a : Nat) (Z : Nat → Nat) (N : Nat → Bool) (n : Nat) (t : State) : Prop where
  same : Same s t
  regs : ∃ E, RegsAre t E ∧ (∀ i < 6, ∀ q < 8, E (20 + i) q = wd (Z q) i) ∧
    (∀ q < 8, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1)) ∧ (∀ q < 8, E 17 q = mask (N q)) ∧
    ∀ j < n, ∀ q < 8, E j q = outV p a (Z q) (N q) j

theorem limbs_ok {s : State} {K : Addr} {p a : Nat} {Z : Nat → Nat} {N : Nat → Bool} (ha : a < 2) (h10 : s.gpr .r10 = K)
    (hKr : InRegions (s.rd ++ s.wr) (K + BitVec.ofNat 64 SC) 168) (hK : CstOk s.mem K p)
    {E : Nat → Nat → BitVec 64} (hE : RegsAre s E) (hZ : ∀ i < 6, ∀ q < 8, E (20 + i) q = wd (Z q) i)
    (h15 : ∀ q < 8, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1)) (h17 : ∀ q < 8, E 17 q = mask (N q)) :
    ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap (limbN a))) s (LK s p a Z N n)
  | 0, _ => WP.block_nil ⟨.refl _, E, hE, hZ, h15, h17, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (limbs_ok ha h10 hKr hK hE hZ h15 h17 n (by omega)) fun t ck => ?_
    obtain ⟨E1, r1, z1, f1, n1, v1⟩ := ck.regs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold limbN
    refine limb_ok (j := n) (by omega) ck.same r1 z1 f1 fun t2 E2 h2 r2 o2 n2 => ?_
    have fin : ∀ t3 E3, Same s t3 → RegsAre t3 E3 → (∀ x, x ≠ n → x ≠ 27 → E3 x = E1 x) →
        (∀ q < 8, E3 n q = outV p a (Z q) (N q) n) → LK s p a Z N (n + 1) t3 := fun t3 E3 h3 r3 o3 n3 =>
      ⟨h3, E3, r3, fun i hi q hq => by rw [o3 _ (by omega) (by omega)]; exact z1 i hi q hq,
        fun q hq => by rw [o3 15 (by omega) (by decide)]; exact f1 q hq,
        fun q hq => by rw [o3 17 (by omega) (by decide)]; exact n1 q hq, fun j hj q hq => by
          by_cases e : j = n
          · subst e; exact n3 q hq
          · rw [o3 j e (by omega)]; exact v1 j (by omega) q hq⟩
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · rw [ite_eq_left rfl]
      exact WP.block_nil (fin t2 E2 h2 r2 o2 fun q hq => by rw [n2 q hq]; rfl)
    · rw [ite_eq_right (by decide)]
      refine bc_ok (d := 27) (b := .r10) (o := TWOP n) (by decide)
        (by
          have := sub_in (o := 104 + 8 * n) (k := 8) hKr (by omega)
          rwa [ofNat_add_ofNat, ← Nat.add_assoc, ← h10] at this)
        (x := tpv p n) (by rw [h10, show TWOP n = SC + 8 * (13 + n) by unfold TWOP; omega, hK _ (by omega), consts_tp8]; rfl) h2 r2
        (absk fun t3 E3 h3 r3 o3 n3 => ?_)
      refine sub_ok (d := 27) (a := 27) (b := n) (by decide) (by decide) (by omega) h3 r3 (absk fun t4 E4 h4 r4 o4 n4 => ?_)
      refine tern_ok (d := n) (a := 27) (b := 17) (by omega) (by decide) (by decide) _ h4 r4
        (absk fun t5 E5 h5 r5 o5 n5 => WP.block_nil ?_)
      refine fin t5 E5 h5 r5 (fun x a b => by rw [o5 x a, o4 x b, o3 x b, o2 x a b]) fun q hq => ?_
      rw [n5, n4, o4 n (by omega), o3 n (by omega), n3, n2 q hq, o4 17 (by decide), o3 17 (by decide),
        o2 17 (by omega) (by decide), n1 q hq, tern_sel]
      unfold outV; rw [ite_eq_right (show ¬ (1 : Nat) = 0 by decide)]

/-! ## A selection -/

/-- Coordinate `a` of quadword `q`'s entry of leaf `i`, from the scalar's bits `XA` and `XB`. -/
def coord8 (ent : Nat → Nat → Nat × Nat) (i a : Nat) (XA XB : BitVec 64) (q : Nat) : Nat :=
  if a = 0 then (ent (i + 8 * (q / 4)) (colEnt (X8 XA XB q) (q % 4))).1
  else (ent (i + 8 * (q / 4)) (colEnt (X8 XA XB q) (q % 4))).2

theorem t8_addr (T : Addr) (c x : Nat) {q : Nat} (hq : q < 8) :
    T8 (T + BitVec.ofNat 64 (3072 * c)) q + BitVec.ofNat 64 x = T + BitVec.ofNat 64 (3072 * (c + 8 * (q / 4)) + x) := by
  unfold T8
  by_cases e : q < 4
  · rw [ite_eq_left e, ofNat_add_ofNat, show q / 4 = 0 by omega]; rfl
  · rw [ite_eq_right e, ofNat_add_ofNat, ofNat_add_ofNat, show q / 4 = 1 by omega,
      show 3072 * c + (24576 + x) = 3072 * (c + 8 * 1) + x by omega]

/-- What a selection leaves. -/
structure SelPost (s : State) (p a : Nat) (Z : Nat → Nat) (N : Nat → Bool) (t : State) : Prop where
  gpr : ∀ r, r ≠ .rbx → r ≠ .rdx → r ≠ .rax → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  kreg : ∀ k, k ≠ .k7 → t.kreg k = s.kreg k
  out : ∀ j < 8, ∀ q < 8, Q t (vreg j) q = outV p a (Z q) (N q) j

theorem sel_ok {s : State} {p a i : Nat} {D A T K : Addr} {ent : Nat → Nat → Nat × Nat} (ha : a < 2) (hi : i < 8)
    (hdi : s.gpr .rdi = D) (h9 : s.gpr .r9 = T) (h10 : s.gpr .r10 = K) (hA' : A = D + BitVec.ofNat 64 (BOFF + 3 * i))
    (hA : InRegions (s.rd ++ s.wr) A 32)
    (hKr : InRegions (s.rd ++ s.wr) (K + BitVec.ofNat 64 SC) 168) (hK : CstOk s.mem K p)
    (hT : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (3072 * i)) 27648) (hTab : TabOk s.mem T ent) :
    WP isa (sel a i).inlineAll s (SelPost s p a (coord8 ent i a (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64))
      fun q => top (X8 (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64) q) (q % 4)) := by
  show WP isa (.seq (.block _) (.block (selBody a))) s _
  refine WP.seq (WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩)
  generalize hs1 : (s.setReg .rbx (s.ea (at_ .rdi (BOFF + 3 * i)))).setReg .rdx
    ((s.setReg .rbx (s.ea (at_ .rdi (BOFF + 3 * i)))).ea (at_ .r9 (3072 * i))) = s1
  have g1 : ∀ r, s1.gpr r = if r = .rdx then T + BitVec.ofNat 64 (3072 * i) else if r = .rbx then A else s.gpr r := fun r => by
    have e9 : (s.setReg .rbx (s.ea (at_ .rdi (BOFF + 3 * i)))).gpr .r9 = T := h9
    rw [← hs1, RegUpd.gpr_setReg, RegUpd.gpr_setReg, ea_at _ .r9, e9, ea_at, hdi, hA']
  have m1 : s1.mem = s.mem := by rw [← hs1]; rfl
  have rd1 : s1.rd = s.rd := by rw [← hs1]; rfl
  have wr1 : s1.wr = s.wr := by rw [← hs1]; rfl
  have k1 : s1.kreg = s.kreg := by rw [← hs1]; rfl
  clear hs1
  generalize hXA : s.mem.readW A 64 = XA
  generalize hXB : s.mem.readW (A + BitVec.ofNat 64 24) 64 = XB
  unfold selBody
  simp only [List.append_assoc]
  refine digits_ok (s := s1) (p := p) (A := A) (K := K) (E := fun n q => Q s1 (vreg n) q) (by rw [g1]; rfl)
    (by rw [g1, ← h10]; rfl) (by rw [rd1, wr1]; exact hA) (by rw [rd1, wr1]; exact hKr) (by rw [m1]; exact hK) (fun _ _ _ _ => rfl)
    fun t9 E9 g9 m9 rd9 wr9 ko9 kk9 r9 h4 h16 h17 => ?_
  rw [m1, hXA, hXB] at h4 h16 h17
  rw [WP.block_append_iff]
  refine WP.mono (cols_ok (s₀ := t9) (a := a) (T := T + BitVec.ofNat 64 (3072 * i)) ha
    (by rw [g9 _ (by decide), g1]; rfl) (by rw [rd9, wr9, rd1, wr1]; exact hT) kk9 r9 (fun q _ => Ld_lt _ _) h4 h16 h17 6
    (Nat.le_refl _)) fun t10 ck => ?_
  obtain ⟨E10, r10, -, -, f10, w10⟩ := ck.regs
  have m10 : t10.mem = s.mem := by rw [ck.same.mem, m9, m1]
  have d10 : t10.gpr .r10 = K := by rw [ck.same.gpr, g9 _ (by decide), g1, ← h10]; rfl
  have rd10 : t10.rd = s.rd := by rw [ck.same.rd, rd9, rd1]
  have wr10 : t10.wr = s.wr := by rw [ck.same.wr, wr9, wr1]
  simp only [List.cons_append, List.nil_append]
  refine bc_ok (s₀ := t10) (d := 15) (b := .r10) (o := M48) (by decide)
    (by
      have := sub_in (o := 96) (k := 8) hKr (by omega)
      rw [ofNat_add_ofNat, ← rd10, ← wr10, ← d10] at this; exact this)
    (x := BitVec.ofNat 64 (2 ^ 48 - 1)) (by rw [d10, m10]; exact (hK 12 (by decide)).trans (congrArg _ (consts_lo p).2.2.2.2)) (Same.refl t10) r10
    (absk fun t11 E11 h11 r11 o11 n11 => ?_)
  refine WP.mono (limbs_ok (s := t11) (K := K) (p := p) (a := a) (Z := coord8 ent i a XA XB)
    (N := fun q => top (X8 XA XB q) (q % 4)) ha (by rw [h11.gpr, d10]) (by rw [h11.rd, h11.wr, rd10, wr10]; exact hKr)
    (by rw [h11.mem, m10]; exact hK) r11 (fun w hw q hq => ?_) (fun q _ => n11 q)
    (fun q hq => by rw [o11 17 (by decide)]; exact f10 q hq) 8 (Nat.le_refl _)) fun u sk => ?_
  · rw [o11 (20 + w) (by omega), w10 w hw q hq, m9, m1, t8_addr _ _ _ hq]
    have hcq : i + 8 * (q / 4) < 16 := by omega
    have he := colEnt_lt (X8 XA XB q) (q % 4)
    unfold coord8
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · rw [ite_eq_left rfl, show 6 * 0 + w = w by omega]
      exact (hTab _ hcq _ he w hw).1
    · rw [ite_eq_right (by decide), show 6 * 1 + w = 6 + w by omega]
      exact (hTab _ hcq _ he w hw).2
  obtain ⟨Eu, ru, -, -, -, vu⟩ := sk.regs
  refine ⟨fun r a1 a2 a3 => ?_, by rw [sk.same.mem, h11.mem, m10], by rw [sk.same.rd, h11.rd, rd10],
    by rw [sk.same.wr, h11.wr, wr10], fun k hk => by rw [sk.same.kreg, h11.kreg, ck.same.kreg, ko9 k hk, k1],
    fun j hj q hq => (ru j (by omega) q hq).trans (vu j hj q hq)⟩
  rw [sk.same.gpr, h11.gpr, ck.same.gpr, g9 r a3, g1]; simp [a1, a2]

/-! ## The selected coordinates as field elements -/

open VG.Proof.Fe48.X86_64.HalfC (zv zv_vy)
open VG.Proof.Fe48.X86_64.P384.CombStep
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Weierstrass
open VG.Proof.Fe48.X86_64.P384N (U)
open VG.Spec.P384 (p)
open VG.Proof.Mont (off)

/-- What limbs as a selection leaves them are: the coordinate `z`, or `-z` where `n` for a `y`. -/
theorem hdS_out {t : State} {a z : Nat} {n : Bool} {k : Nat} (ha : a < 2) (hz : z < p)
    (hpl : ∀ j < 8, pl 0 t (0 + j) k = (outV p a z n j).toInt) :
    HdS U 0 8 t ⟨0, k, if a = 0 then 1 else 2, 0⟩ (if a = 0 then Fin.ofNat p z else if n then -Fin.ofNat p z else Fin.ofNat p z) := by
  have hd := hd_of_out (t := t) (al := 0) (P := 0) ha hz hpl
  refine ⟨fun j hj => ?_, hd.val⟩
  have hsm : (BitVec.ofNat 64 (lmb z j)).toNat = lmb z j := Nat.mod_eq_of_lt (Nat.lt_trans (lmb_lt z j) (by decide))
  have h2 := lmb_lt z j
  dsimp only
  rw [Int.zero_mul, Int.neg_zero, hpl j hj]
  unfold outV
  have small : (BitVec.ofNat 64 (lmb z j)).toInt = (lmb z j : Int) := by
    rw [toInt_small (by rw [hsm]; exact Nat.lt_trans h2 (by decide)), hsm]
  have hU : (U : Int) = 2 ^ 48 + 2 ^ 45 := rfl
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, small, hU]; constructor <;> omega
  · rw [ite_eq_right (show ¬ (1 : Nat) = 0 by decide), ite_eq_right (show ¬ (1 : Nat) = 0 by decide), hU]
    cases n
    · rw [ite_eq_right Bool.false_ne_true, small]; constructor <;> omega
    · have h1 := tp_bd j hj
      have htp : (tpv p j).toNat = (twoP p).getD j 0 := Nat.mod_eq_of_lt (Nat.lt_trans h1.2 (by decide))
      rw [ite_eq_left rfl, toInt_small (by rw [BitVec.toNat_sub, htp, hsm]; omega), BitVec.toNat_sub, htp, hsm]
      constructor <;> omega

theorem pl_zv {base kb : Addr} {h k j : Nat} (hh : h < 2) (hk : k < 4) (hj : j < 32) (t : State) :
    pl 0 (zv base kb h t) j k = (Q t (vreg j) (4 * h + k)).toInt := by
  rw [pl_reg' 0 _ hj]
  congr 1
  show ((zv base kb h t).vy (vreg j)).extractLsb' (64 * k) 64 = _
  rw [zv_vy]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · rw [show 4 * 0 + k = k by omega, ← vy_ext t _ hk, vz_lo t _ (i := 2 * 0 + 1) (by decide), vz_lo t _ (i := 2 * 0) (by decide)]
    exact congrArg (BitVec.extractLsb' (64 * k) 64) (VG.Proof.Bignum.X86_64.Ifma.extract_cat (t.vy (vreg j)))
  · exact hi_ext t _ hk

/-- Coordinate `a` of leaf `i` in lane `l`, from the scalar's bits in memory at `A`. -/
def selV (m : Mem) (A : Addr) (tbl : List (List (Nat × Nat))) (a i l : Nat) : Fin p :=
  let X := X8 (m.readW (A + BitVec.ofNat 64 (3 * i)) 64) (m.readW (A + BitVec.ofNat 64 (3 * i) + BitVec.ofNat 64 24) 64) l
  let e := combAt tbl (i + 8 * (l / 4)) (colEnt X (l % 4))
  if a = 0 then Fin.ofNat p e.1 else if top X (l % 4) then -Fin.ofNat p e.2 else Fin.ofNat p e.2

open VG.Proof.Weierstrass.Terms VG.Spec.Weierstrass in
/-- A leaf's point: minus the digit's multiple of `P`. -/
theorem leaf_pt8 {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} (hO : HambOk C P 16 6 4 tbl)
    {x y : Fe C} {X : BitVec 64} {B c t : Nat} (hc : c < 16) (ht : t < 4)
    (hX : ∀ b < 24, X.getLsbD b = B.testBit (24 * c + b)) (hx : x = Fin.ofNat C.p (combAt tbl c (colEnt X t)).1)
    (hy : y = if top X t then -Fin.ofNat C.p (combAt tbl c (colEnt X t)).2 else Fin.ofNat C.p (combAt tbl c (colEnt X t)).2) :
    (.affine x y : Point C) = zmul (-1 * hDig B 6 4 c t) P := by
  have he := hO.entry c hc (colEnt X t) (colEnt_lt X t : colEnt X _ < 2 ^ (6 - 1))
  obtain ⟨ec, etop⟩ := colEnt_eq ht hX
  rw [hDig_eq (by decide), ← ec, ← etop, hx, hy]
  cases top X t
  · simp only [Bool.false_eq_true, ↓reduceIte, ← Int.mul_assoc, show (-1 : Int) * -1 = 1 from rfl, Int.one_mul, he]; rfl
  · simp only [↓reduceIte, ← Int.mul_assoc, Int.mul_one, Int.neg_one_mul, zmul_neg, he]; rfl

end VG.Proof.Fe48.X86_64.P384.CombSel.Half

namespace VG.Proof.Fe48.X86_64.P384Half

/-!
## `[k]G`

`Impl/Fe48/X86_64/P384HalfComb.lean`'s `comb`: the set-up (`init_ok`), its steps from the selections' leaves
(`steps_ok`), and the result into registers (`fin_ok`) and to Montgomery's form.
-/

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.HalfC
open VG.Impl.Fe48.X86_64.HalfC
open VG.Impl.Fe48.X86_64.P384Half
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)
open VG.Proof.Fe48.X86_64.P384N (U kwLitN)
open VG.Proof.Fe48.X86_64.P384.Comb8 (words_of c0_lt7 k_c0 Tab8 tab_ok tab_lt words_len toR8_ok half8 c0_eq fW8)
open VG.Proof.Fe48.X86_64.P384.CombSel (kmov_ok)
open VG.Proof.Fe48.X86_64.P384.CombSel.Half (CstOk selV sel_ok hdS_out pl_zv leaf_pt8 X8 coord8)
open VG.Proof.Fe48.X86_64.P384.Comb (MP CR)
open VG.Impl.Fe48.X86_64.P384.HalfSel (SC BOFF)

variable {base kb : Addr}

attribute [local irreducible] VG.Spec.P384.p

/-! ## The set-up -/

theorem masks_ok (s : State) : WP isa (.block (masks.flatMap fun p => [.mov32 .rax (.imm (BitVec.ofNat 32 (17 * p.2))), .kmovwK p.1 .rax])) s
    fun t => (∀ k m, kmOf masks k = some m → t.kreg k = BitVec.ofNat 64 (17 * m)) ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have hE : P384.CombSel.RegsAre s fun n q => P384.CombSel.Q s (vreg n) q := fun _ _ _ _ => rfl
  simp only [masks, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
  refine kmov_ok (c := 17 * 1) (by decide) hE fun t1 g1 m1 rd1 wr1 k1 o1 r1 => ?_
  refine kmov_ok (c := 17 * 2) (by decide) r1 fun t2 g2 m2 rd2 wr2 k2 o2 r2 => ?_
  refine kmov_ok (c := 17 * 4) (by decide) r2 fun t3 g3 m3 rd3 wr3 k3 o3 r3 => ?_
  refine kmov_ok (c := 17 * 8) (by decide) r3 fun t4 g4 m4 rd4 wr4 k4 o4 r4 => ?_
  refine kmov_ok (c := 17 * 3) (by decide) r4 fun t5 g5 m5 rd5 wr5 k5 o5 r5 => ?_
  refine kmov_ok (c := 17 * 12) (by decide) r5 fun t6 g6 m6 rd6 wr6 k6 o6 r6 => WP.block_nil ⟨fun k m h => ?_,
    fun r hr => by rw [g6 r hr, g5 r hr, g4 r hr, g3 r hr, g2 r hr, g1 r hr], by rw [m6, m5, m4, m3, m2, m1],
    by rw [rd6, rd5, rd4, rd3, rd2, rd1], by rw [wr6, wr5, wr4, wr3, wr2, wr1]⟩
  cases k <;> simp only [kmOf, reduceCtorEq, ↓reduceIte, Option.some.injEq] at h <;> subst h
  · rw [o6 _ (by decide), o5 _ (by decide), o4 _ (by decide), o3 _ (by decide), o2 _ (by decide), k1]
  · rw [o6 _ (by decide), o5 _ (by decide), o4 _ (by decide), o3 _ (by decide), k2]
  · rw [o6 _ (by decide), o5 _ (by decide), o4 _ (by decide), k3]
  · rw [o6 _ (by decide), o5 _ (by decide), k4]
  · rw [o6 _ (by decide), k5]
  · exact k6

theorem mask_bits : ∀ q ∈ masks, (∀ j < 4, (BitVec.ofNat 64 (17 * q.2)).getLsbD (4 + j) = (BitVec.ofNat 64 (17 * q.2)).getLsbD j) ∧
    ∀ j < 4, (BitVec.ofNat 64 (17 * q.2) &&& 15).getLsbD j = q.2.testBit j := by decide

theorem km_mem : ∀ {l : List (KReg × Nat)} {k : KReg} {m : Nat}, kmOf l k = some m → (k, m) ∈ l
  | [], _, _, h => nomatch h
  | (k', m') :: l, k, m, h => by
    unfold kmOf at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (km_mem h)

theorem km_all : ∀ k : KReg, k ≠ .k0 → k ≠ .k7 → ∃ m, kmOf masks k = some m := by
  intro k h h'
  cases k <;> first | exact absurd rfl h | exact absurd rfl h' | exact ⟨_, rfl⟩

/-- What the set-up writes. -/
def initW : List (Nat × Nat) := [(736, 56)]

theorem cwords_len : cwords.length = 69 := by decide +kernel

/-- The word at `8 i` of the constants. -/
theorem cw_get : ∀ i < 34, cwords.getD i 0 = BitVec.ofNat 64 (kwLitN.getD (4 * i) 0) := by decide +kernel
theorem cw_kp : ∀ i < 4, cwords.getD (34 + i) 0 = BitVec.ofNat 64 (kwLitN.getD (136 + i) 0) := by decide +kernel
theorem cw_kb : ∀ i < 8, cwords.getD (38 + i) 0 = BitVec.ofNat 64 ((biasN Spec.P384.p).getD i 0) := by decide +kernel
theorem cw_sel : ∀ i < 21, cwords.getD (48 + i) 0 =
    BitVec.ofNat 64 ((Impl.Fe48.X86_64.P384.HalfSel.consts Spec.P384.p).getD i 0) := by decide +kernel

/-- The constants (`VG_P384_COMB_IFMA`) at `kb`, readable and apart from the working space at `base`. -/
structure CTab (base kb : Addr) (s : State) : Prop where
  sym : s.syms "VG_P384_COMB_IFMA" = kb
  rd : ∀ i n, i + n ≤ 552 → InRegions s.rd (off kb i) n
  val : ∀ i < 69, s.mem.readW (off kb (8 * i)) 64 = cwords.getD i 0
  far : ∀ i < 552, 6784 ≤ ofs base (off kb i)

/-- A word of the constants after a write to the working space. -/
theorem CTab.word {s : State} (h : CTab base kb s) {W : List (Nat × Nat)} {m : Mem} (hu : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 6784)
    {i : Nat} (hi : i < 69) : m.readW (off kb (8 * i)) 64 = cwords.getD i 0 :=
  (Mem.readW_congr fun j hj => hu _ fun w hw => by
    rw [off_add]; exact .inr (Nat.le_trans (hW w hw) (h.far _ (by omega)))).trans (h.val i hi)

/-- The constants survive a change of the working space. -/
theorem CTab.of_unch {s t : State} (h : CTab base kb s) (hy : t.syms = s.syms) (hrd : t.rd = s.rd) {W : List (Nat × Nat)}
    (hu : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 6784) : CTab base kb t :=
  ⟨by rw [hy]; exact h.sym, by rw [hrd]; exact h.rd, fun _ hi => h.word hu hW hi, h.far⟩

/-- The constants, from the facts of a table at their static. -/
theorem CTab.of_tbl {s : State} (hr : (⟨s.syms "VG_P384_COMB_IFMA", 8 * cwords.length⟩ : Region) ∈ s.rd)
    (hT : TblMem s (s.syms "VG_P384_COMB_IFMA") cwords)
    (hf : ∀ i < cwords.length, ∀ b < 8, 6784 ≤ ofs base (s.syms "VG_P384_COMB_IFMA" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    CTab base (s.syms "VG_P384_COMB_IFMA") s where
  sym := rfl
  rd i n h := ⟨_, hr, Offset.contains_base _ (by rw [cwords_len]; omega) (by omega)⟩
  val i h := hT.val i (by rw [cwords_len]; exact h)
  far i h := by
    have := hf (i / 8) (by rw [cwords_len]; omega) (i % 8) (by omega)
    rwa [Offset.add_add, Nat.div_add_mod] at this

/-- What the set-up from `s` leaves. -/
structure Ini (base kb : Addr) (s t : State) : Prop where
  b : wordsVal t.mem base 736 7 = wordsVal s.mem base 1552 6 + Impl.Fe48.X86_64.P384.HComb.c0
  rdy : R8 base kb t
  cst : CstOk t.mem kb Spec.P384.p
  r9 : t.gpr .r9 = s.syms "VG_P384_HCOMB64"
  keep : KeepRegs [.rax, .r8, .r10, .r9] s t
  mem : Unch base initW s.mem t.mem

theorem init_ok {s : State} (hs : Scr s base 6784) (hT : CTab base kb s) : WP isa (.block init) s (Ini base kb s) := by
  unfold init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (addConst_ok hs (n := 6) (src := 1552) (dst := 736) (c := Impl.Fe48.X86_64.P384.HComb.c0) (by decide) (by decide)
    (by decide) (Or.inr (by decide)) c0_lt7 (k_c0 (wordsVal_lt s.mem base 1552 6))) fun c ⟨av, ka, Oa⟩ sa => ?_
  have hc := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  refine WP.mono (masks_ok _) fun t ⟨tk, tg, tm, trd, twr⟩ => ?_
  have g : ∀ r, r ≠ .rax → t.gpr r = if r = .r9 then c.syms "VG_P384_HCOMB64" else if r = .r10 then c.syms "VG_P384_COMB_IFMA" else c.gpr r :=
    fun r hr => (tg r hr).trans rfl
  have tm : t.mem = c.mem := tm
  have trd : t.rd = c.rd := trd
  have twr : t.wr = c.wr := twr
  have K : KeepRegs [.rax, .r8, .r10, .r9] c t := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g r hr.1, ite_eq_right hr.2.2.2, ite_eq_right hr.2.2.1], trd, twr⟩
  have hU : Unch base initW s.mem t.mem := by rw [tm]; exact Oa.unch
  have hw : ∀ i < 69, t.mem.readW (off kb (8 * i)) 64 = cwords.getD i 0 := fun i hi => hT.word hU (by decide) hi
  refine ⟨?_, ⟨⟨hc.of_keepRegs K (by decide), ?_, fun i n hi => ?_, fun i hi => hT.far i (by omega), fun _ _ e => (nomatch e), fun k h0 h7 => ?_⟩,
    ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    fun h k m hm => ?_⟩, fun i hi => ?_, ?_, (ka.mono (by decide)).trans K, hU⟩
  · rw [tm]; exact av
  · rw [g _ (by decide), ite_eq_right (by decide), ite_eq_left rfl, sa]; exact hT.sym
  · rw [trd, ka.rd]; exact hT.rd i n (by omega)
  · obtain ⟨m, hm⟩ := km_all k h0 h7
    rw [tk k m hm]; exact (mask_bits _ (km_mem hm)).1
  · rw [hw i (by omega), cw_get i hi]
  · rw [show 272 + 8 * i = 8 * (34 + i) by omega, hw _ (by omega), cw_kp i hi]
  · rw [show 304 + 8 * i = 8 * (38 + i) by omega, hw _ (by omega), cw_kb i hi]
  · refine ⟨fun e => by subst e; exact (nomatch hm), ?_⟩
    show ∀ j < 4, (t.kreg k &&& 15).getLsbD j = _
    rw [tk k m hm]; exact (mask_bits _ (km_mem hm)).2
  · rw [show SC + 8 * i = 8 * (48 + i) by unfold SC; omega]; exact (hw _ (by omega)).trans (cw_sel i hi)
  · rw [g _ (by decide), ite_eq_left rfl, sa]

/-! ## The multiple of the prime -/

theorem bias_bd : ∀ j < 8, 3 * U ≤ (biasN Spec.P384.p).getD j 0 ∧ (biasN Spec.P384.p).getD j 0 ≤ 5 * U := by decide +kernel
theorem bias_num : numL (fun j => ((biasN Spec.P384.p).getD j 0 : Int)) 8 = ((4 * Spec.P384.p : Nat) : Int) := by
  rw [P384.CombStep.numL8]; decide +kernel

theorem row_ext (x : BitVec 64) {k : Nat} (hk : k < 4) : ((x ++ x) ++ (x ++ x)).extractLsb' (64 * k) 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [show i < 128 by omega, show 64 + i < 128 by omega, show ¬ 128 + i < 128 by omega, show ¬ 192 + i < 128 by omega,
      show 128 + i - 128 = i by omega, show 192 + i - 128 = 64 + i by omega, hi]

theorem pl_bias {s : State} (hc : Cst kb (biasN Spec.P384.p) s.mem) {h j k : Nat} (hj : j < 8) (hk : k < 4) :
    pl 0 (zv base kb h s) (121 + j) k = ((biasN Spec.P384.p).getD j 0 : Int) := by
  rw [pl_slotA 0 _ (by omega)]
  show (((zmem base kb h s.mem).readW (off base 1088 + BitVec.ofNat 64 (0 + 32 * (121 + j - 32) + 8 * k)) 64).toInt : Int) = _
  have := readW_extract (zmem base kb h s.mem) (off (off base 1088) (2848 + 32 * j)) (w := 256) (k := 8 * k) (n := 8) (by omega)
  rw [zmem_bias hj, hc.kb j hj, ← Nat.mul_assoc, row_ext _ hk] at this
  have e : off base 1088 + BitVec.ofNat 64 (0 + 32 * (121 + j - 32) + 8 * k) = off (off base 1088) (2848 + 32 * j) + BitVec.ofNat 64 (8 * k) := by
    simp only [off, Offset.add_add]; congr 2; omega
  have b := (bias_bd j hj).2
  have hU : U = 2 ^ 48 + 2 ^ 45 := rfl
  have hv : (BitVec.ofNat 64 ((biasN Spec.P384.p).getD j 0)).toNat = (biasN Spec.P384.p).getD j 0 := Nat.mod_eq_of_lt (by omega)
  rw [e]
  exact (congrArg BitVec.toInt this.symm).trans ((P384.CombStep.toInt_small (by rw [hv]; omega)).trans (by rw [hv]))

theorem bias_rel {s : State} (hs : R8 base kb s) : Rel8 base kb K0 (fun _ _ => (0 : Fin p)) s := by
  have key : ∀ h, ∀ k < 4, HdS U 0 8 (zv base kb h s) ⟨121, k, 5, -3⟩ (0 : Fin p) := fun h k hk => by
    refine ⟨fun j hj => ?_, ?_⟩
    · have := bias_bd j hj
      dsimp only
      rw [pl_bias hs.cst hj hk]; omega
    · refine (congrArg (ofI p) ((P384.CombStep.numL_congr8 fun j hj => pl_bias hs.cst hj hk).trans bias_num)).trans ?_
      rw [ofI_natCast]
      exact Fin.ext (Nat.mul_mod_left 4 _)
  refine rel_iff.2 fun h _ e he => ?_
  simp only [K0, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact key h _ (by decide)

/-! ## The steps -/

theorem rd_low {m m' : Mem} (hu : Unch base [(1088, 5696)] m m') {o : Nat} (ho : o + 8 ≤ 1088) :
    m'.readW (base + BitVec.ofNat 64 o) 64 = m.readW (base + BitVec.ofNat 64 o) 64 :=
  Mem.readW_congr fun i hi => hu _ fun w hw => by
    simp only [List.mem_singleton] at hw
    subst hw
    rw [Offset.add_add, VG.Proof.Fe48.X86_64.Wide.ofs_off' _ (by omega)]
    dsimp only; omega

/-- The selections do what `SelOk` asks, with the leaves of the scalar's bits at `BOFF`. -/
theorem sels_ok {s₀ : State} {T : Addr} (hs : Scr s₀ base 6784) (h9 : s₀.gpr .r9 = T) (h10 : s₀.gpr .r10 = kb)
    (hKr : InRegions s₀.rd (off kb SC) 168) (hK : CstOk s₀.mem kb Spec.P384.p) (hKf : ∀ i < 552, 6784 ≤ ofs base (off kb i))
    (hT : TblMem s₀ T Impl.Fe48.X86_64.P384.Comb8.words)
    (hfar : ∀ i < Impl.Fe48.X86_64.P384.Comb8.words.length, ∀ b < 8, 6784 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hL : Law Spec.P384.curve) : SelOk (selV s₀.mem (base + BitVec.ofNat 64 736) Impl.P384.hcomb64) base kb s₀ := by
  intro a ha i hi s hk
  have hn := hs.nowrap
  have hsc : Scr s base 6784 := ⟨(hk.keep.gpr _ (by decide)).trans hs.rdi, hk.keep.wr ▸ hs.wr, hn⟩
  have hTs : TblMem s T Impl.Fe48.X86_64.P384.Comb8.words := hT.of_unch (by rw [hk.keep.rd, hk.keep.wr]) hk.mem (by decide) hfar
  have hin : ∀ o n, o + n ≤ 6784 → InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 o) n := fun o n h =>
    (hsc.wr.append _).inRegions (Offset.contains_base base h (by omega))
  have hTr : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (3072 * i)) 27648 := by
    obtain ⟨r, hr, hc⟩ := CallLay.inRegions_sub hTs.rd (off := 3072 * i) (l := 27648) (by rw [words_len]; omega) (by rw [words_len]; decide)
    exact ⟨r, hr, hc⟩
  have hd := sel_ok (s := s) (p := Spec.P384.p) (a := a) (i := i) (D := base) (T := T) (A := base + BitVec.ofNat 64 (BOFF + 3 * i))
    (ent := combAt Impl.P384.hcomb64) (by omega) (by omega) hsc.rdi ((hk.keep.gpr _ (by decide)).trans h9)
    ((hk.keep.gpr _ (by decide)).trans h10) rfl (hin _ _ (by unfold BOFF; omega))
    (by obtain ⟨r, hr, hc⟩ := hKr; exact ⟨r, List.mem_append_left _ (hk.keep.rd ▸ hr), hc⟩) (by
      intro j hj
      refine (Mem.readW_congr fun i hi => hk.mem _ fun w hw => ?_).trans (hK j hj)
      simp only [List.mem_singleton] at hw
      subst hw
      rw [show kb + BitVec.ofNat 64 (SC + 8 * j) = off kb (SC + 8 * j) from rfl, off_add]
      exact .inr (hKf _ (by unfold SC; omega))) hTr
    (tab_ok hL hTs.val)
  have eA : s.mem.readW (base + BitVec.ofNat 64 (BOFF + 3 * i)) 64 = s₀.mem.readW (base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (3 * i)) 64 := by
    rw [Offset.add_add]; exact rd_low hk.mem (by unfold BOFF; omega)
  have eB : s.mem.readW (base + BitVec.ofNat 64 (BOFF + 3 * i) + BitVec.ofNat 64 24) 64 =
      s₀.mem.readW (base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (3 * i) + BitVec.ofNat 64 24) 64 := by
    rw [Offset.add_add, Offset.add_add, Offset.add_add]; exact rd_low hk.mem (by unfold BOFF; omega)
  rw [eA, eB] at hd
  refine WP.mono hd fun t ht => ⟨⟨⟨fun r hr => ht.gpr r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide))
    (fun e => hr (by rw [e]; decide)), ht.rd, ht.wr⟩, fun k _ h7 => ht.kreg k h7, by rw [ht.mem]; exact Unch.refl _ _ _⟩, ht.mem, fun h hh k hk' => ?_⟩
  unfold selV
  generalize s₀.mem.readW (base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (3 * i)) 64 = XA at ht ⊢
  generalize s₀.mem.readW (base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (3 * i) + BitVec.ofNat 64 24) 64 = XB at ht ⊢
  have hl := tab_lt hL (i + 8 * ((4 * h + k) / 4)) (by omega) _ (P384.CombSel.colEnt_lt (X8 XA XB (4 * h + k)) ((4 * h + k) % 4))
  have r := hdS_out (t := zv base kb h t) (a := a) (z := coord8 (combAt Impl.P384.hcomb64) i a XA XB (4 * h + k))
    (n := P384.CombSel.top (X8 XA XB (4 * h + k)) ((4 * h + k) % 4)) (k := k) (by omega)
    (by unfold coord8; split
        · exact hl.1
        · exact hl.2)
    fun j hj => by rw [Nat.zero_add, pl_zv hh hk' (by omega), ht.out j hj _ (by omega)]
  unfold coord8 at r
  dsimp only
  by_cases e : a = 0
  · simp only [e, ↓reduceIte] at r ⊢; exact r
  · simp only [e, ↓reduceIte] at r ⊢; exact r

/-- The steps: the result's elements in the low half of slot `RES`. -/
theorem steps_ok {V : Nat → Nat → Nat → Fin p} {s : State} (hs : R8 base kb s) (hV : SelOk V base kb s) :
    WP isa (opsC ops).inlineAll s fun t => Keep base s t ∧ ∀ k < 4, ∃ e : EntS, e.b = pS RES ∧ e.k = k ∧ e.hi ≤ 1 ∧ e.lo ≤ 0 ∧
      HdS U 0 8 (zv base kb 0 t) e (runS V ops (fun _ _ => 0) (fun _ => 0) RES k) := by
  refine WP.mono (ops_wp hV ops_chk (.refl s) hs (bias_rel hs)) fun t ⟨K, hK, hk, hR⟩ => ⟨hk, fun k hk4 => ?_⟩
  have := List.all_eq_true.1 hK k (List.mem_range.2 hk4)
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨e, h1, h2, h3, h4, ?_⟩
  have r := rel_iff.1 hR 0 (by decide) e he
  rw [h1, h2, run_sees (V := V) (S := fun _ _ => 0) (R := fun _ => 0) (f := false) wf_ops ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun e => nomatch e⟩
    RES (by decide) _ (by omega), Nat.mul_zero, Nat.zero_add] at r
  exact r

/-! ## The result into registers -/

theorem loads_ok {s : State} (hc : Scr s base 6784) : ∀ n ≤ 8, WP isa (.block ((List.range n).map fun j =>
      .evLoad (vreg j) (at_ .rdi (slot RES + 64 * j)))) s fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.mem = s.mem ∧
      ∀ j < n, ∀ k, VG.Proof.Bignum.X86_64.Ifma.qv t (vreg j) k =
        qword256 (s.mem.readW (off base (slot RES + 64 * j)) 256) k
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (loads_ok hc n (by omega)) fun t ⟨g, rd, wr, m, v⟩ => ?_
    have hct : Scr t base 6784 := ⟨by rw [g]; exact hc.rdi, wr ▸ hc.wr, hc.nowrap⟩
    have e := ld32 hct (r := .rdi) (b := 0) (d := slot RES + 64 * n) (by rw [hct.rdi]; exact (BitVec.add_zero _).symm)
      (by unfold slot WIN RES; omega) (vreg n)
    rw [Nat.zero_add] at e
    have sm := P384.CombSel.setVy_same t (vreg n) (t.mem.readW (off base (slot RES + 64 * n)) 256)
    refine WP.block_cons_iff.2 ⟨_, e, WP.block_nil ⟨sm.gpr.trans g, sm.rd.trans rd, sm.wr.trans wr, sm.mem.trans m, fun j hj k => ?_⟩⟩
    refine (VG.Proof.Bignum.X86_64.Ifma.qv_setVy t (vreg n) (vreg j) _ k).trans ?_
    by_cases h : j = n
    · subst h; rw [ite_eq_left rfl, m]
    · rw [ite_eq_right (fun h' => h ((P384.CombSel.vreg_inj (by omega) (by omega)).1 h'))]; exact v j (by omega) k

theorem fin_ok {s : State} (hc : Scr s base 6784) {x : Nat → Fin p} (hx : ∀ k < 4, ∃ e : EntS, e.b = pS RES ∧ e.k = k ∧ e.hi ≤ 1 ∧ e.lo ≤ 0 ∧
      HdS U 0 8 (zv base kb 0 s) e (x k)) :
    WP isa (.block fin) s fun t => CR base t 6784 ∧ (∀ k < 4, Hd 0 8 t ⟨0, k, 1⟩ (x k)) ∧ KeepRegs [.rax, .r10] s t ∧
      Unch base [(3296, 240)] s.mem t.mem := by
  unfold fin
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (loads_ok hc 8 (Nat.le_refl _)) fun a ⟨ag, ard, awr, am, av⟩ => ?_
  have ha : Scr a base 6784 := ⟨by rw [ag]; exact hc.rdi, awr ▸ hc.wr, hc.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (vk (by decide +kernel) (setConst_ok ha (n := 30) (o := Impl.Fe48.X86_64.P384.Comb.KC) (x := Impl.Fe48.X86_64.P384.knum)
    (by decide) (by decide +kernel))) fun d ⟨⟨dv, kd, Od⟩, ed⟩ => ?_
  have hd := ha.of_keepRegs kd (by decide)
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩
  have K : KeepRegs [.r10] d (d.setReg .r10 (d.ea (at_ .rdi Impl.Fe48.X86_64.P384.Comb.KC))) :=
    ⟨fun r hr => (RegUpd.gpr_setReg _ _ _ _).trans (ite_eq_right (fun e => hr (by rw [e]; decide))), rfl, rfl⟩
  have h10 : (d.setReg .r10 (d.ea (at_ .rdi Impl.Fe48.X86_64.P384.Comb.KC))).gpr .r10 = base + BitVec.ofNat 64 3296 := by
    refine (RegUpd.gpr_setReg _ _ _ _).trans ((ite_eq_left rfl).trans ?_)
    rw [Fe48.X86_64.ea_at, hd.rdi]; rfl
  have ev : ∀ r k, (envOf (d.setReg .r10 (d.ea (at_ .rdi Impl.Fe48.X86_64.P384.Comb.KC)))).v r k = (envOf a).v r k := ed
  have Uv : Unch base [(3296, 240)] a.mem (d.setReg .r10 (d.ea (at_ .rdi Impl.Fe48.X86_64.P384.Comb.KC))).mem := Od.unch
  have hcr : CR base (d.setReg .r10 (d.ea (at_ .rdi Impl.Fe48.X86_64.P384.Comb.KC))) 6784 := ⟨hd.of_keepRegs K (by decide), P384.kok_of dv, h10⟩
  have kv : KeepRegs [.rax, .r10] a (d.setReg .r10 (d.ea (at_ .rdi Impl.Fe48.X86_64.P384.Comb.KC))) := (kd.mono (by decide)).trans (K.mono (by decide))
  generalize d.setReg .r10 (d.ea (at_ .rdi Impl.Fe48.X86_64.P384.Comb.KC)) = v at ev Uv hcr kv
  refine ⟨hcr, fun k hk => ?_, ⟨fun r hr => by rw [kv.gpr r hr, ag], by rw [kv.rd, ard], by rw [kv.wr, awr]⟩, by rw [← am]; exact Uv⟩
  obtain ⟨e, hb, hk', hhi, hlo, H⟩ := hx k hk
  have key : ∀ j < 8, pl 0 v (0 + j) k = pl 0 (zv base kb 0 s) (e.b + j) e.k := fun j hj => by
    rw [hb, hk', pl_row (by decide) hj hk, Nat.zero_add, pl_reg 0 v (by omega), ev]
    refine congrArg BitVec.toInt ((av j hj k).trans ?_)
    rw [Nat.mul_zero, Nat.add_zero]; rfl
  refine ⟨fun j hj => ?_, by rw [← H.val]; exact congrArg _ (P384.CombStep.numL_congr8 key)⟩
  have b := H.bd j hj
  dsimp only
  rw [key j hj, show un 8 = 3 * 2 ^ 55 from rfl, show nn 8 = 0 from rfl]
  have hU : (U : Int) = 2 ^ 48 + 2 ^ 45 := rfl
  have h1 : e.hi * (U : Int) ≤ 1 * U := Int.mul_le_mul_of_nonneg_right hhi (by omega)
  have h2 : e.lo * (U : Int) ≤ 0 * U := Int.mul_le_mul_of_nonneg_right hlo (by omega)
  constructor <;> omega

/-! ## `[k]G` -/

open Spec.Weierstrass VG.Proof.Weierstrass.Terms
open VG.Proof.Fe48.X86_64.P384.Comb (tm)

theorem regs_kept : ∀ r : Reg, r ∉ powClob 6 → r ≠ .rdi → r ∉ [.rax, .r10] ∧ r ∉ chg ∧ r ∉ [.rax, .r8, .r10, .r9] := by
  intro r; cases r <;> simp [powClob, clob, Impl.Mont.X86_64.acc, chg]

/-- The selected leaves are minus the digits' multiples of the point. -/
theorem selV_pt {P : Point Spec.P384.curve} (hO : HambOk Spec.P384.curve P 16 6 4 Impl.P384.hcomb64) {m : Mem} {A : Addr} {B : Nat}
    (hS : P384.CombStep.ScalarOk m A B) {l i : Nat} (hl : l < 8) (hi : i < 8) :
    T8 (C := Spec.P384.curve) (selV m A Impl.P384.hcomb64) l i = zmul (wsum B (D.leaf l i)) P := by
  rw [wsum_leaf8]
  refine leaf_pt8 hO (c := i + 8 * (l / 4)) (t := l % 4)
    (X := X8 (m.readW (A + BitVec.ofNat 64 (3 * i)) 64) (m.readW (A + BitVec.ofNat 64 (3 * i) + BitVec.ofNat 64 24) 64) l)
    (by omega) (Nat.mod_lt _ (by decide)) (fun b hb => ?_) ?_ ?_
  · unfold X8
    by_cases e : l < 4
    · rw [ite_eq_left e, hS _ (by omega) b hb, show i + 8 * (l / 4) = i by omega]
    · rw [ite_eq_right e, Offset.add_add, show 3 * i + 24 = 3 * (i + 8) by omega, hS _ (by omega) b hb,
        show i + 8 * (l / 4) = i + 8 by omega]
  · unfold selV; rw [ite_eq_left rfl]; rfl
  · unfold selV; rw [ite_eq_right (by decide)]; rfl

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) (htI : (VG.Impl.Fe48.X86_64.P384.Comb8.toR M).inlineAll = (VG.Impl.Fe48.X86_64.P384.Comb8.toR M).inline)
    {s : State} (hs : Scr s base 6784) (hM : ModOkW M 6784 p s.mem base)
    {T : Addr} (hT : Tab8 base T s) (hC : CTab base kb s) (hL : Law Spec.P384.curve) {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (comb M).inlineAll s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW8 s.mem t.mem ∧ ModOkW M 6784 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Spec.P384.curve.n → Rep Spec.P384.curve (tm base t.mem 736) (tm base t.mem 784) (tm base t.mem 832)
        (mul k (G Spec.P384.curve))) := by
  have hn := hs.nowrap
  show WP isa (.seq (.block init) (.seq (opsC ops).inlineAll (.seq (.block fin) (VG.Impl.Fe48.X86_64.P384.Comb8.toR M).inlineAll))) s _
  rw [htI]
  refine WP.seq (WP.mono (init_ok hs hC) fun a Ia => ?_)
  have hsa := Ia.rdy.at_.scr
  have hTa : TblMem a T Impl.Fe48.X86_64.P384.Comb8.words := hT.mem.of_unch (by rw [Ia.keep.rd, Ia.keep.wr]) Ia.mem (by decide) hT.far
  refine WP.seq (WP.mono (steps_ok Ia.rdy (sels_ok hsa (Ia.r9.trans hT.sym) Ia.rdy.at_.r10
    (by rw [Ia.keep.rd]; exact hC.rd _ _ (by decide)) Ia.cst hC.far hTa hT.far hL)) fun u ⟨ku, hu⟩ => ?_)
  have hsu := (Ia.rdy.next ku).at_.scr
  refine WP.seq (WP.mono (fin_ok hsu hu) fun v ⟨hcv, hdv, kv, Uv⟩ => ?_)
  have Usv : Unch base fW8 s.mem v.mem := ((Ia.mem.trans ku.mem).trans Uv).cover (by decide)
  refine WP.mono (toR8_ok h (x := runS (selV a.mem (base + BitVec.ofNat 64 736) Impl.P384.hcomb64) ops (fun _ _ => 0) (fun _ => 0) RES) hcv (hM.unch Usv (by rw [h.n, h.mo]; decide) hn)
    (K := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩]) ⟨by decide, by decide⟩ fun i hi => ?_) fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ => ?_
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp only [List.length_cons, List.length_nil] at hi; omega
    all_goals exact hdv _ (by decide)
  refine ⟨⟨fun r hr => ?_, by rw [Ft.keep.rd, kv.rd, ku.keep.rd, Ia.keep.rd], by rw [Ft.keep.wr, kv.wr, ku.keep.wr, Ia.keep.wr]⟩,
    (Usv.trans Ft.unch).cover (by decide), Mt, lt, fun h0 h1 => ?_⟩
  · rw [Ft.keep.gpr r hr]
    by_cases hd : r = .rdi
    · subst hd; rw [hcv.scr.rdi, hs.rdi]
    · obtain ⟨n1, n2, n3⟩ := regs_kept r hr hd
      rw [kv.gpr r n1, ku.keep.gpr r n2, Ia.keep.gpr r n3]
  · have hS : P384.CombStep.ScalarOk a.mem (base + BitVec.ofNat 64 736) (k + (2 ^ 384 - 1 - Spec.P384.curve.n) / 2) :=
      P384.CombStep.scalarOk_of_words (by rw [Ia.b, hk, c0_eq])
    have hO := VG.Proof.P384.hcomb64Ok hL
    have r0 := @comb_result8 Spec.P384.curve _ (half8 hL) hO.ord (by decide +kernel) (by decide +kernel) (by decide +kernel)
      lanes8_p384 half8_p384 w8_p384 j8_p384 k h0 h1
    have r1 := r0 (V := selV a.mem (base + BitVec.ofNat 64 736) Impl.P384.hcomb64) (fun _ _ => 0) (fun _ => 0)
    obtain ⟨W, hW, hx, hy, hz, hmk⟩ := r1 fun l hl i hi => selV_pt hO hS hl hi
    have hz : tm base t.mem 832 = W := ez.trans hz
    rw [hmk]
    exact ⟨hz ▸ hW, by rw [hz]; exact ex.trans hx, by rw [hz]; exact ey.trans hy⟩

end VG.Proof.Fe48.X86_64.P384Half
