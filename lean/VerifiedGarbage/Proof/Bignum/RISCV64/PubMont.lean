module

public import VerifiedGarbage.Proof.Bignum.RISCV64.PubLoad
public import VerifiedGarbage.Proof.Bignum.RISCV64.MontCore
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
public import VerifiedGarbage.Proof.Bignum.RISCV64.MontSqr
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RISCV64.Call
import VerifiedGarbage.Proof.Framework.RISCV64.AlignNop
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The RSA public-key operation on RISC-V: a Montgomery multiplication

`montOp_ok`: `montOp o a b`, the bases of its arrays set from array 0's
(`a7`) and the arrays' size (`s5`), then `MontCore.lean`'s `tail`.
`montOpC_ok`: the same by a call of `tail` (`tailCall`), which also writes
`ra`.
-/

@[expose] public section

namespace VG.Proof.Bignum.RISCV64.Pub

open VG VG.RISCV64 VG.RISCV64.RegUpd VG.Proof.Mont VG.Impl.Bignum VG.Impl.Bignum.RISCV64
  VG.Impl.Bignum.RISCV64.PublicChecked
open VG.Proof.Bignum.RISCV64
open VG.Proof.Bignum (slot Arrays)

/-- The registers a Montgomery multiplication writes. -/
def montRegs : List Reg := [.a2, .a3, .a4, .a5, .a6] ++ tailRegs

/-- `montOp o a b`, in the working space at `B` with array 0 at `a7`, the
arrays' size in `s5`, `w` in `t0` and `-n⁻¹ mod 2⁶⁴` in `t1`. -/
theorem montOpN_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {n o a b : Nat} (hn : 4 ≤ n) (ho : o < n) (ha : a < n) (hb : b < n) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w n ≤ Z)
    (h7 : s.gpr .a7 = off B (slot w 0)) (h5 : s.gpr .s5 = BitVec.ofNat 64 (8 * (w + 2)))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w b) w < wordsVal s.mem B (slot w 0) w) :
    WP isa (montOp o a b) s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w b) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, o] s.mem t.mem) ∧
      Keep montRegs s t := by
  unfold montOp
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a2) (by decide) h7 h5 o) fun t₁ ⟨⟨a2, m1⟩, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a3) (by decide) ((k1.gpr (by decide)).trans h7)
    ((k1.gpr (by decide)).trans h5) a) fun t₂ ⟨⟨a3, m2⟩, k2⟩ => ?_
  have k12 := k1.trans k2
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a4) (by decide) ((k12.gpr (by decide)).trans h7)
    ((k12.gpr (by decide)).trans h5) b) fun t₃ ⟨⟨a4, m3⟩, k3⟩ => ?_
  have k13 := k12.trans k3
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a5) (by decide) ((k13.gpr (by decide)).trans h7)
    ((k13.gpr (by decide)).trans h5) 2) fun t₄ ⟨⟨a5, m4⟩, k4⟩ => ?_
  have k14 := k13.trans k4
  refine WP.mono (base_ok (rd := .a6) (by decide) ((k14.gpr (by decide)).trans h7)
    ((k14.gpr (by decide)).trans h5) 3) fun t₅ ⟨⟨a6, m5⟩, k5⟩ => ?_
  have k15 := k14.trans k5
  have hm : t₅.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  have g : ∀ r ∈ [Reg.a7, .t0, .t1], t₅.gpr r = s.gpr r := fun r hr => k15.gpr (by revert r hr; decide)
  have g2 : t₅.gpr .a2 = off B (slot w o) := by rw [k5.gpr (by decide), k4.gpr (by decide),
    k3.gpr (by decide), k2.gpr (by decide), a2]
  have g3 : t₅.gpr .a3 = off B (slot w a) := by rw [k5.gpr (by decide), k4.gpr (by decide),
    k3.gpr (by decide), a3]
  have g4 : t₅.gpr .a4 = off B (slot w b) := by rw [k5.gpr (by decide), k4.gpr (by decide), a4]
  have g5 : t₅.gpr .a5 = off B (slot w 2) := by rw [k5.gpr (by decide), a5]
  rw [← hm] at hinv hB ⊢
  refine WP.mono (tailN_ok (hs.congr k15.2.2) hn ho ha hb ho2 ho3 ha2 hb2 hw2 hw' hZ g2 g3 g4 g5 a6
    ((g _ (by decide)).trans h7) ((g _ (by decide)).trans ht0)
    (by rw [g _ (by decide)]; exact hinv) hB) fun t ⟨h, k⟩ => ⟨h, (k15.trans k).mono (by decide)⟩

/-- `montOpN_ok` for arrays below 8. -/
theorem montOp_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {o a b : Nat} (ho : o < 8) (ha : a < 8) (hb : b < 8) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w 8 ≤ Z)
    (h7 : s.gpr .a7 = off B (slot w 0)) (h5 : s.gpr .s5 = BitVec.ofNat 64 (8 * (w + 2)))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w b) w < wordsVal s.mem B (slot w 0) w) :
    WP isa (montOp o a b) s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w b) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, o] s.mem t.mem) ∧
      Keep montRegs s t :=
  montOpN_ok hs (by decide) ho ha hb ho2 ho3 ha2 hb2 hw2 hw' hZ h7 h5 ht0 hinv hB

/-- A call's code run from the call's entry state, which leaves `ra` as it
found it, returns. -/
private theorem wp_callBody {name : String} {body : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa body s.callEntry fun u => u.gpr .ra = s.callEntry.gpr .ra ∧ Q u) :
    WP isa (.call name body) s Q := by
  obtain ⟨t, u, he, hra, hq⟩ := h
  have hret : isa.ret s.callEntry u = some u := by
    simp only [isa, ret]; exact ite_eq_left_of_eq_true _ _ (eq_true hra)
  exact ⟨_, u, Exec.call (call_callEntry s) he hret, hq⟩

/-- `tailCall`: `tailN_ok`, with `ra` also written. -/
theorem tailCallN_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {n o a b : Nat} (hn : 4 ≤ n) (ho : o < n) (ha : a < n) (hb : b < n) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w n ≤ Z)
    (i2 : s.gpr .a2 = off B (slot w o)) (i3 : s.gpr .a3 = off B (slot w a))
    (i4 : s.gpr .a4 = off B (slot w b)) (i5 : s.gpr .a5 = off B (slot w 2))
    (i6 : s.gpr .a6 = off B (slot w 3)) (i7 : s.gpr .a7 = off B (slot w 0))
    (it0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w b) w < wordsVal s.mem B (slot w 0) w) :
    WP isa tailCall s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w b) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, o] s.mem t.mem) ∧
      Keep (.ra :: tailRegs) s t := by
  unfold tailCall
  refine WP.seq (WP.mono (WP.keep [.a0, .a1]
    (Q := fun t => t.gpr .a0 = s.gpr .t0 ∧ t.gpr .a1 = s.gpr .t1 ∧ t.mem = s.mem) (by brun [BitVec.add_zero]) (by rfl))
    fun s₁ ⟨⟨a0₁, a1₁, m₁⟩, k₁⟩ => ?_)
  refine wp_callBody ?_
  obtain ce : ∀ r, r ∉ linkRegs → s₁.callEntry.gpr r = s₁.gpr r := fun r hr => State.callEntry_gpr s₁ hr
  unfold tailFn
  refine WP.seq (WP.mono (WP.keep [.t0, .t1]
    (Q := fun t => t.gpr .t0 = s.gpr .t0 ∧ t.gpr .t1 = s.gpr .t1 ∧ t.mem = s.mem)
      (by brun [ce .a0 (by decide), ce .a1 (by decide), a0₁, a1₁, m₁, State.callEntry_mem, BitVec.add_zero]) (by rfl))
    fun e ⟨⟨t0e, t1e, me⟩, ke⟩ => ?_)
  obtain g : ∀ r, r ∉ [Reg.t0, .t1] → r ∉ linkRegs → r ∉ [Reg.a0, .a1] → e.gpr r = s.gpr r :=
    fun r h1 h2 h3 => by rw [ke.gpr h1, ce r h2, k₁.gpr h3]
  obtain hse : Scr e B Z := hs.congr (by rw [ke.2.2, State.callEntry_wr, k₁.2.2])
  rw [← me] at hinv hB ⊢
  refine WP.mono (tailN_ok hse hn ho ha hb ho2 ho3 ha2 hb2 hw2 hw' hZ
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i2)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i3)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i4)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i5)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i6)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i7)
    (t0e.trans it0) (by rw [t1e]; exact hinv) hB) fun t ⟨h, k⟩ => ⟨?_, h, ?_⟩
  · rw [k.gpr (by decide), ke.gpr (by decide)]
  · refine ⟨fun r hr => ?_, k.2.1.trans (ke.2.1.trans ((State.callEntry_rd s₁).trans k₁.2.1)),
      k.2.2.trans (ke.2.2.trans ((State.callEntry_wr s₁).trans k₁.2.2))⟩
    obtain key : r = .t0 ∨ r = .t1 ∨ (r ∉ tailRegs ∧ r ∉ [Reg.t0, .t1] ∧ r ∉ linkRegs ∧ r ∉ [Reg.a0, .a1]) := by
      cases r <;> simp [tailRegs, linkRegs] at hr ⊢
    rcases key with rfl | rfl | ⟨h1, h2, h3, h4⟩
    · rw [k.gpr (by decide)]; exact t0e
    · rw [k.gpr (by decide)]; exact t1e
    · rw [k.gpr h1]; exact g r h2 h3 h4

/-- `sqrCall`: `sqrTailN_ok`, with `ra` also written: the callee's two moves
and padding, then `sqrTail`, run from the call's entry state. -/
theorem sqrCallN_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {n o a p : Nat} (hn : 4 ≤ n) (ho : o < n) (ha : a < n) (hp : p < n) (ho2 : o ≠ 2) (ho3 : o ≠ 3)
    (ha2 : a ≠ 2) (ha3 : a ≠ 3) (hp0 : p ≠ 0) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpo : p ≠ o)
    (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w n ≤ Z)
    (i2 : s.gpr .a2 = off B (slot w o)) (i3 : s.gpr .a3 = off B (slot w a))
    (i5 : s.gpr .a5 = off B (slot w 2)) (i6 : s.gpr .a6 = off B (slot w p))
    (i7 : s.gpr .a7 = off B (slot w 0)) (it0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((Mont.word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w a) w < wordsVal s.mem B (slot w 0) w) :
    WP isa sqrCall s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w a) w %
            wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, p, o] s.mem t.mem) ∧
      Keep (.ra :: sqrRegs) s t := by
  unfold sqrCall
  refine WP.seq (WP.mono (WP.keep [.a0, .a1]
    (Q := fun t => t.gpr .a0 = s.gpr .t0 ∧ t.gpr .a1 = s.gpr .t1 ∧ t.mem = s.mem) (by brun [BitVec.add_zero]) (by rfl))
    fun s₁ ⟨⟨a0₁, a1₁, m₁⟩, k₁⟩ => ?_)
  refine wp_callBody ?_
  obtain ce : ∀ r, r ∉ linkRegs → s₁.callEntry.gpr r = s₁.gpr r := fun r hr => State.callEntry_gpr s₁ hr
  unfold sqrFn
  rw [wp_align]
  refine WP.seq (WP.mono (WP.keep [.t0, .t1, .t2]
    (Q := fun t => t.gpr .t0 = s.gpr .t0 ∧ t.gpr .t1 = s.gpr .t1 ∧ t.mem = s.mem)
      (by brun [ce .a0 (by decide), ce .a1 (by decide), a0₁, a1₁, m₁, State.callEntry_mem, BitVec.add_zero]) (by rfl))
    fun e ⟨⟨t0e, t1e, me⟩, ke⟩ => ?_)
  obtain g : ∀ r, r ∉ [Reg.t0, .t1, .t2] → r ∉ linkRegs → r ∉ [Reg.a0, .a1] → e.gpr r = s.gpr r :=
    fun r h1 h2 h3 => by rw [ke.gpr h1, ce r h2, k₁.gpr h3]
  obtain hse : Scr e B Z := hs.congr (by rw [ke.2.2, State.callEntry_wr, k₁.2.2])
  rw [← me] at hinv hB ⊢
  refine WP.mono (sqrTailN_ok hse hn ho ha hp ho2 ho3 ha2 ha3 hp0 hp2 hp3 hpo hw2 hw' hZ
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i2)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i3)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i5)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i6)
    (by rw [g _ (by decide) (by decide) (by decide)]; exact i7)
    (t0e.trans it0) (by rw [t1e]; exact hinv) hB) fun t ⟨h, k⟩ => ⟨?_, h, ?_⟩
  · rw [k.gpr (by decide), ke.gpr (by decide)]
  · refine ⟨fun r hr => ?_, k.2.1.trans (ke.2.1.trans ((State.callEntry_rd s₁).trans k₁.2.1)),
      k.2.2.trans (ke.2.2.trans ((State.callEntry_wr s₁).trans k₁.2.2))⟩
    obtain key : r = .t0 ∨ r = .t1 ∨
        (r ∉ sqrRegs ∧ r ∉ [Reg.t0, .t1, .t2] ∧ r ∉ linkRegs ∧ r ∉ [Reg.a0, .a1]) := by
      cases r <;> simp [sqrRegs, linkRegs] at hr ⊢
    rcases key with rfl | rfl | ⟨h1, h2, h3, h4⟩
    · rw [k.gpr (by decide)]; exact t0e
    · rw [k.gpr (by decide)]; exact t1e
    · rw [k.gpr h1]; exact g r h2 h3 h4

/-- `montOpC o a b`: `montOpN_ok`, with `ra` also written. -/
theorem montOpCN_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {n o a b : Nat} (hn : 4 ≤ n) (ho : o < n) (ha : a < n) (hb : b < n) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w n ≤ Z)
    (h7 : s.gpr .a7 = off B (slot w 0)) (h5 : s.gpr .s5 = BitVec.ofNat 64 (8 * (w + 2)))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w b) w < wordsVal s.mem B (slot w 0) w) :
    WP isa (montOpC o a b) s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w b) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, o] s.mem t.mem) ∧
      Keep (.ra :: montRegs) s t := by
  unfold montOpC
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a2) (by decide) h7 h5 o) fun t₁ ⟨⟨a2, m1⟩, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a3) (by decide) ((k1.gpr (by decide)).trans h7)
    ((k1.gpr (by decide)).trans h5) a) fun t₂ ⟨⟨a3, m2⟩, k2⟩ => ?_
  have k12 := k1.trans k2
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a4) (by decide) ((k12.gpr (by decide)).trans h7)
    ((k12.gpr (by decide)).trans h5) b) fun t₃ ⟨⟨a4, m3⟩, k3⟩ => ?_
  have k13 := k12.trans k3
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a5) (by decide) ((k13.gpr (by decide)).trans h7)
    ((k13.gpr (by decide)).trans h5) 2) fun t₄ ⟨⟨a5, m4⟩, k4⟩ => ?_
  have k14 := k13.trans k4
  refine WP.mono (base_ok (rd := .a6) (by decide) ((k14.gpr (by decide)).trans h7)
    ((k14.gpr (by decide)).trans h5) 3) fun t₅ ⟨⟨a6, m5⟩, k5⟩ => ?_
  have k15 := k14.trans k5
  have hm : t₅.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  have g : ∀ r ∈ [Reg.a7, .t0, .t1], t₅.gpr r = s.gpr r := fun r hr => k15.gpr (by revert r hr; decide)
  have g2 : t₅.gpr .a2 = off B (slot w o) := by rw [k5.gpr (by decide), k4.gpr (by decide),
    k3.gpr (by decide), k2.gpr (by decide), a2]
  have g3 : t₅.gpr .a3 = off B (slot w a) := by rw [k5.gpr (by decide), k4.gpr (by decide),
    k3.gpr (by decide), a3]
  have g4 : t₅.gpr .a4 = off B (slot w b) := by rw [k5.gpr (by decide), k4.gpr (by decide), a4]
  have g5 : t₅.gpr .a5 = off B (slot w 2) := by rw [k5.gpr (by decide), a5]
  rw [← hm] at hinv hB ⊢
  refine WP.mono (tailCallN_ok (hs.congr k15.2.2) hn ho ha hb ho2 ho3 ha2 hb2 hw2 hw' hZ g2 g3 g4 g5 a6
    ((g _ (by decide)).trans h7) ((g _ (by decide)).trans ht0)
    (by rw [g _ (by decide)]; exact hinv) hB) fun t ⟨h, k⟩ => ⟨h, (k15.trans k).mono (by decide)⟩

/-- `montOpCN_ok` for arrays below 8. -/
theorem montOpC_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {o a b : Nat} (ho : o < 8) (ha : a < 8) (hb : b < 8) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w 8 ≤ Z)
    (h7 : s.gpr .a7 = off B (slot w 0)) (h5 : s.gpr .s5 = BitVec.ofNat 64 (8 * (w + 2)))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w b) w < wordsVal s.mem B (slot w 0) w) :
    WP isa (montOpC o a b) s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w b) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, o] s.mem t.mem) ∧
      Keep (.ra :: montRegs) s t :=
  montOpCN_ok hs (by decide) ho ha hb ho2 ho3 ha2 hb2 hw2 hw' hZ h7 h5 ht0 hinv hB

/-- `montOpCR o a b`: `montOpCN_ok`, with `ra` back at `a7`, where it was. -/
theorem montOpCRN_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {n o a b : Nat} (hn : 4 ≤ n) (ho : o < n) (ha : a < n) (hb : b < n) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w n ≤ Z)
    (h7 : s.gpr .a7 = off B (slot w 0)) (h5 : s.gpr .s5 = BitVec.ofNat 64 (8 * (w + 2)))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w b) w < wordsVal s.mem B (slot w 0) w)
    (hra : s.gpr .ra = s.gpr .a7) :
    WP isa (montOpCR o a b) s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w b) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, o] s.mem t.mem) ∧
      Keep montRegs s t := by
  unfold montOpCR
  refine WP.seq (WP.mono (montOpCN_ok hs hn ho ha hb ho2 ho3 ha2 hb2 hw2 hw' hZ h7 h5 ht0 hinv hB)
    fun u ⟨h, k⟩ => ?_)
  refine WP.mono (WP.keep [.ra] (Q := fun t => t.gpr .ra = u.gpr .a7 ∧ t.mem = u.mem)
    (by brun [BitVec.add_zero]) (by rfl) (by rfl)) fun t ⟨⟨ra, m⟩, k'⟩ => ⟨by rw [m]; exact h, ?_⟩
  refine ⟨fun r hr => ?_, k'.2.1.trans k.2.1, k'.2.2.trans k.2.2⟩
  by_cases e : r = .ra
  · subst e; rw [ra, k.gpr (by decide), hra]
  · rw [k'.gpr (by simpa using e), k.gpr (by simp only [List.mem_cons, not_or]; exact ⟨e, hr⟩)]

/-- `montOpCRN_ok` for arrays below 8. -/
theorem montOpCR_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    {o a b : Nat} (ho : o < 8) (ha : a < 8) (hb : b < 8) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (ha2 : a ≠ 2)
    (hb2 : b ≠ 2) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w 8 ≤ Z)
    (h7 : s.gpr .a7 = off B (slot w 0)) (h5 : s.gpr .s5 = BitVec.ofNat 64 (8 * (w + 2)))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w b) w < wordsVal s.mem B (slot w 0) w)
    (hra : s.gpr .ra = s.gpr .a7) :
    WP isa (montOpCR o a b) s fun t =>
      (wordsVal t.mem B (slot w o) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w o) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w a) w * wordsVal s.mem B (slot w b) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, o] s.mem t.mem) ∧
      Keep montRegs s t :=
  montOpCRN_ok hs (by decide) ho ha hb ho2 ho3 ha2 hb2 hw2 hw' hZ h7 h5 ht0 hinv hB hra

/-- The public exponent's running square, with the dead R-squared array as
its temporary. No input, Montgomery base, or ordinary one is overwritten. -/
theorem square_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w 8 ≤ Z)
    (h7 : s.gpr .a7 = off B (slot w 0)) (h5 : s.gpr .s5 = BitVec.ofNat 64 (8 * (w + 2)))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hA : wordsVal s.mem B (slot w 5) w < wordsVal s.mem B (slot w 0) w) :
    WP isa square s fun t =>
      (wordsVal t.mem B (slot w 5) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w 5) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w 5) w * wordsVal s.mem B (slot w 5) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, 1, 5] s.mem t.mem) ∧ Keep (.ra :: montRegs) s t := by
  unfold square
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a2) (by decide) h7 h5 5) fun t₁ ⟨⟨a2, m1⟩, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a3) (by decide) ((k1.gpr (by decide)).trans h7)
    ((k1.gpr (by decide)).trans h5) 5) fun t₂ ⟨⟨a3, m2⟩, k2⟩ => ?_
  have k12 := k1.trans k2
  rw [WP.block_append_iff]
  refine WP.mono (base_ok (rd := .a5) (by decide) ((k12.gpr (by decide)).trans h7)
    ((k12.gpr (by decide)).trans h5) 2) fun t₃ ⟨⟨a5, m3⟩, k3⟩ => ?_
  have k13 := k12.trans k3
  refine WP.mono (base_ok (rd := .a6) (by decide) ((k13.gpr (by decide)).trans h7)
    ((k13.gpr (by decide)).trans h5) 1) fun t₄ ⟨⟨a6, m4⟩, k4⟩ => ?_
  have k14 := k13.trans k4
  have hm : t₄.mem = s.mem := by rw [m4, m3, m2, m1]
  have g : ∀ r ∈ [Reg.a7, .t0, .t1], t₄.gpr r = s.gpr r := fun r hr => k14.gpr (by revert r hr; decide)
  have g2 : t₄.gpr .a2 = off B (slot w 5) := by
    rw [k4.gpr (by decide), k3.gpr (by decide), k2.gpr (by decide), a2]
  have g3 : t₄.gpr .a3 = off B (slot w 5) := by rw [k4.gpr (by decide), k3.gpr (by decide), a3]
  have g5 : t₄.gpr .a5 = off B (slot w 2) := by rw [k4.gpr (by decide), a5]
  rw [← hm] at hinv hA ⊢
  refine WP.mono (sqrCallN_ok (hs.congr k14.2.2) (n := 8) (by decide) (o := 5) (a := 5) (p := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hw2 hw' hZ g2 g3 g5 a6
    ((g _ (by decide)).trans h7) ((g _ (by decide)).trans ht0)
    (by rw [g _ (by decide)]; exact hinv) hA) fun t ⟨h, k⟩ =>
      ⟨h, (k14.trans k).mono (by decide)⟩

end VG.Proof.Bignum.RISCV64.Pub
