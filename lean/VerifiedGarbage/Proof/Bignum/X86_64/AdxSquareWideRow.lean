module

public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquareWide
import VerifiedGarbage.Proof.Bignum.X86_64.AdxBlock
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquareMac
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.Bignum.X86_64.AdxStep
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquare

/-! ### `Bignum.X86_64.AdxSquareDiagonalStep`, which this module and modules that import it used -/

section

/-! Storing a pair of words after the square's diagonal addition. -/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.AdxSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

theorem wv2 (m : Mem) (B : Addr) (d : Nat) :
    wv m B d 2 = (word m B d).toNat + 2 ^ 64 * (word m B (d + 8)).toNat := by
  simp only [wv, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.one_mul]

theorem write2 (m : Mem) (B : Addr) (d : Nat) (x y : BitVec 64) (hd : d + 16 ≤ 2 ^ 64) :
    let m' := (m.writeW (off B d) x).writeW (off B (d + 8)) y
    wv m' B d 2 = x.toNat + 2 ^ 64 * y.toNat ∧ Outside B d 16 m m' := by
  intro m'
  have ho := writeW_outside m B x (d := d) (by omega_using [hd])
  have ho' := writeW_outside (m.writeW (off B d) x) B y (d := d + 8) (by omega_using [hd])
  refine ⟨?_, (ho.mono (Nat.le_refl _) (by omega_using [])).trans (ho'.mono (by omega_using []) (by omega_using []))⟩
  rw [wv2, ho'.word (by omega_using []) (by omega_using [hd]), word_writeW_self, word_writeW_self]

/-- A diagonal step's core: `rbx:r12:r11 = 2 (r11 + 2⁶⁴ r12) + rdx² + r15`,
as the diagonal step computes it. -/
structure CoreOk (core : List Instr) : Prop where
  ok : ∀ s : State, WP isa (.block core) s fun t =>
    (t.gpr .r11).toNat + 2 ^ 64 * (t.gpr .r12).toNat + 2 ^ 128 * (t.gpr .rbx).toNat =
      2 * ((s.gpr .r11).toNat + 2 ^ 64 * (s.gpr .r12).toNat) +
        (s.gpr .rdx).toNat * (s.gpr .rdx).toNat + (s.gpr .r15).toNat ∧
    Keeps [.rsi, .rbx, .rax, .rcx, .r11, .r12] s t

/-- One pair of stored words, the exact carry, and public loop counts. -/
theorem diagonalStepWith_ok {core : List Instr} (hc : CoreOk core) {s : State} {B : Addr} {Z A eb i w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B A) (h9 : s.gpr .r9 = off B eb)
    (h14 : s.gpr .r14 = BitVec.ofNat 64 (2 * i))
    (h10 : s.gpr .r10 = BitVec.ofNat 64 (2 * w)) (hi : i < w) (hw : w < 2 ^ 60)
    (hA : A + 16 * (i + 1) ≤ Z) (hb : eb + 8 * (i + 1) ≤ Z) :
    WP isa (AdxSquare.diagonalStepWith core) s fun t =>
      wv t.mem B (A + 16 * i) 2 + 2 ^ 128 * (t.gpr .r15).toNat =
        2 * wv s.mem B (A + 16 * i) 2 +
          (word s.mem B (eb + 8 * i)).toNat * (word s.mem B (eb + 8 * i)).toNat + (s.gpr .r15).toNat ∧
      Outside B (A + 16 * i) 16 s.mem t.mem ∧
      t.gpr .r14 = BitVec.ofNat 64 (2 * (i + 1)) ∧
      t.zf = some (decide (i + 1 = w)) ∧
      Keep [.rdx, .r11, .r12, .rsi, .rbx, .rax, .rcx, .r15, .r14] s t := by
  have hn := hs.nowrap
  have ad : off B A + BitVec.ofNat 64 (2 * i) * BitVec.ofNat 64 8 + BitVec.ofInt 64 0 = off B (A + 16 * i) := by
    rw [addrK0]; congr 1; omega_using []
  have ad' : off B A + BitVec.ofNat 64 (2 * i) * BitVec.ofNat 64 8 + BitVec.ofInt 64 8 = off B (A + 16 * i + 8) := by
    rw [addrK1]; congr 1; omega_using []
  have src : off B eb + BitVec.ofNat 64 (2 * i) * BitVec.ofNat 64 4 + BitVec.ofInt 64 0 = off B (eb + 8 * i) := by
    rw [show BitVec.ofNat 64 (2 * i) * BitVec.ofNat 64 4 = BitVec.ofNat 64 i * BitVec.ofNat 64 8 by
      rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_mul_ofNat]; congr 1; omega_using [], addrK0]; congr 1
  have head : WP isa (.block AdxSquare.diagonalHead) s fun t =>
      t.gpr .rdx = word s.mem B (eb + 8 * i) ∧ t.gpr .r11 = word s.mem B (A + 16 * i) ∧
      t.gpr .r12 = word s.mem B (A + 16 * i + 8) ∧ t.mem = s.mem ∧ Keep [.rdx, .r11, .r12] s t := by
    refine WP.mono (WP.keep [.rdx, .r11, .r12] (Q := fun t =>
      t.gpr .rdx = word s.mem B (eb + 8 * i) ∧ t.gpr .r11 = word s.mem B (A + 16 * i) ∧
      t.gpr .r12 = word s.mem B (A + 16 * i + 8) ∧ t.mem = s.mem) ?_ rfl)
      fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, k⟩
    unfold AdxSquare.diagonalHead
    xrun [State.ea, ix, AdxSquareGrouped.half9, h8, h9, h14, ad, ad', src,
      hs.ld (show eb + 8 * i + 8 ≤ Z by omega_using [hb]), hs.ld (show A + 16 * i + 8 ≤ Z by omega_using [hA]),
      hs.ld (show A + 16 * i + 8 + 8 ≤ Z by omega_using [hA])]
  unfold AdxSquare.diagonalStepWith
  refine WP.seq (WP.mono head fun s₁ ⟨hdx, h11, h12, hm₁, k₁⟩ => ?_)
  refine WP.seq (WP.mono (hc.ok s₁) fun s₂ ⟨hv, k₂⟩ => ?_)
  have k12 := k₁.trans k₂.keep
  have h8₂ : s₂.gpr .r8 = off B A := (k12.gpr (by decide)).trans h8
  have h14₂ : s₂.gpr .r14 = BitVec.ofNat 64 (2 * i) := (k12.gpr (by decide)).trans h14
  have h10₂ : s₂.gpr .r10 = BitVec.ofNat 64 (2 * w) := (k12.gpr (by decide)).trans h10
  have hs₂ := hs.congr k12.2.2
  have cnt : BitVec.ofNat 64 (2 * i) + 2 = BitVec.ofNat 64 (2 * (i + 1)) := by
    rw [show 2 * (i + 1) = 2 * i + 2 by omega_using [], BitVec.ofNat_add]; rfl
  have tail : WP isa (.block AdxSquare.diagonalTail) s₂ fun t =>
      t.mem = (s₂.mem.writeW (off B (A + 16 * i)) (s₂.gpr .r11)).writeW (off B (A + 16 * i + 8)) (s₂.gpr .r12) ∧
      t.gpr .r15 = s₂.gpr .rbx ∧
      t.gpr .r14 = BitVec.ofNat 64 (2 * (i + 1)) ∧ t.zf = some (decide (i + 1 = w)) ∧
      Keep [.r15, .r14] s₂ t := by
    refine WP.mono (WP.keep [.r15, .r14] (Q := fun t =>
      t.mem = (s₂.mem.writeW (off B (A + 16 * i)) (s₂.gpr .r11)).writeW (off B (A + 16 * i + 8)) (s₂.gpr .r12) ∧
      t.gpr .r15 = s₂.gpr .rbx ∧
      t.gpr .r14 = BitVec.ofNat 64 (2 * (i + 1)) ∧ t.zf = some (decide (i + 1 = w))) ?_ rfl)
      fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, k⟩
    unfold AdxSquare.diagonalTail
    xrun [State.ea, ix, h8₂, h14₂, h10₂, ad, ad', cnt,
      hs₂.st (show A + 16 * i + 8 ≤ Z by omega_using [hA]), hs₂.st (show A + 16 * i + 8 + 8 ≤ Z by omega_using [hA]),
      ofNat_sub_beq (show 2 * (i + 1) < 2 ^ 64 by omega_using [hi, hw]) (show 2 * w < 2 ^ 64 by omega_using [hw])]
    exact decide_eq_decide.mpr (by omega_using [])
  refine WP.mono tail fun t ⟨hm, h15', h14', hz, kt⟩ => ?_
  obtain ⟨hval, ho⟩ := write2 s₂.mem B (A + 16 * i) (s₂.gpr .r11) (s₂.gpr .r12) (by omega_using [hA, hn])
  rw [← hm] at hval ho
  rw [k₂.2.1, hm₁] at ho
  refine ⟨?_, ho, h14', hz, (k12.trans kt).mono (by decide)⟩
  rw [hval, h15', wv2]
  rw [h11, h12, hdx, k₁.gpr (by decide)] at hv
  exact hv

end VG.Proof.Bignum.X86_64.AdxSquare

end

end

/-! ### `Bignum.X86_64.AdxSquareRow`, which this module and modules that import it used -/

section

/-! ### `Bignum.X86_64.AdxSquareBlock`, which this module and modules that import it used -/

section

/-! The register-resident scalar multiply-add used by the square. -/

@[expose] public section

end

end

/-! Accumulating the ADX square's multiply-add blocks into a row. -/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.AdxSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

/-- The registers a row may write. -/
def rowRegs : List Reg := [.rsi, .rax, .r11, .r12, .r13, .r15, .rcx, .r14, .rbx, .rdx]

/-- A row's length `n` at `len`: in `s`, and in every state that keeps `s`'s
registers but a row's (`rowRegs`) and its memory but the row's window
`[e, e + 8 n)`. -/
def LenAt (len : Src) (s : State) (B : Addr) (e n : Nat) : Prop :=
  ∀ t, Keep rowRegs s t → Outside B e (8 * n) s.mem t.mem → readSrc t len = some (BitVec.ofNat 64 n)

theorem LenAt.here {len : Src} {s : State} {B : Addr} {e n : Nat} (h : LenAt len s B e n) :
    readSrc s len = some (BitVec.ofNat 64 n) :=
  h s (Keep.refl _ _) (Outside.refl _ _ _ _)

theorem LenAt.congr {len : Src} {s a : State} {B : Addr} {e n : Nat} (h : LenAt len s B e n)
    (hk : Keep rowRegs s a) (hm : Outside B e (8 * n) s.mem a.mem) : LenAt len a B e n :=
  fun t kt ot => h t ((hk.trans kt).mono (by decide)) (hm.trans ot)

/-- `mov d, len` from a state where `len` reads `v`. -/
theorem WP.movLen {d : Reg} {len : Src} {s : State} {v : BitVec 64} (h : readSrc s len = some v)
    {rest : List Instr} {Q : State → Prop} (hq : WP isa (.block rest) (s.setReg d v) Q) :
    WP isa (.block (.mov d len :: rest)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by show exec (.mov d len) s = _; rw [exec, h]; rfl, hq⟩

/-- `cmp d, len` from a state where `len` reads `v`. -/
theorem WP.cmpLen {d : Reg} {len : Src} {s : State} {v : BitVec 64} (h : readSrc s len = some v)
    {rest : List Instr} {Q : State → Prop}
    (hq : WP isa (.block rest)
      (arithFlags s (s.gpr d - v) ((s.gpr d).toNat < v.toNat) (subOverflow (s.gpr d) v (s.gpr d - v))) Q) :
    WP isa (.block (.alu .cmp d len :: rest)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by show exec (.alu .cmp d len) s = _; rw [exec, execAlu, h]; rfl, hq⟩

/-- A register no row writes holds the length. -/
theorem LenAt.reg {r : Reg} {s : State} {B : Addr} {e n : Nat} (hr : r ∉ rowRegs)
    (h : s.gpr r = BitVec.ofNat 64 n) : LenAt (.reg r) s B e n :=
  fun t kt _ => by simp only [readSrc]; rw [kt.gpr hr, h]

/-- A multiply-add row: `[r8] += rdx · [r9]` over `n > 0` words (`len`), its
carry word into `rcx` and `r14 = n`, as the square's cross products and its
reduction use it. -/
structure RowOk (row : Prog isa) (len : Src) : Prop where
  ok : ∀ {s : State} {B : Addr} {Z e eb n : Nat}, Scr s B Z → s.gpr .r8 = off B e →
    s.gpr .r9 = off B eb → LenAt len s B e n → 0 < n → n < 2 ^ 60 → e + 8 * n ≤ Z →
    eb + 8 * n ≤ Z → (eb + 8 * n ≤ e ∨ e + 8 * n ≤ eb) →
    WP isa row s fun t =>
      wv t.mem B e n + 2 ^ (64 * n) * (t.gpr .rcx).toNat =
        wv s.mem B e n + (s.gpr .rdx).toNat * wv s.mem B eb n ∧
      Outside B e (8 * n) s.mem t.mem ∧ t.gpr .r14 = BitVec.ofNat 64 n ∧
      Keep [.rsi, .rax, .r11, .r12, .r13, .r15, .rcx, .r14, .rbx] s t

/-- A row's processed prefix and its carry equal the original prefix plus
`rdx` times the input prefix. The scalar stays in its register. -/
structure RowInv (s₀ : State) (B : Addr) (Z e eb : Nat) (j : Nat) (t : State) : Prop where
  scr : Scr t B Z
  keep : Keep [.rsi, .rax, .r11, .r12, .r13, .r15, .rcx, .r14, .rbx] s₀ t
  r14 : t.gpr .r14 = BitVec.ofNat 64 j
  out : Outside B e (8 * j) s₀.mem t.mem
  val : wv t.mem B e j + 2 ^ (64 * j) * (t.gpr .rcx).toNat =
    wv s₀.mem B e j + (s₀.gpr .rdx).toNat * wv s₀.mem B eb j + (s₀.gpr .rcx).toNat

/-- Appending either a four-word block or a single remainder word. -/
theorem RowInv.step {s₀ t t' : State} {B : Addr} {Z e eb j n w : Nat}
    (hI : RowInv s₀ B Z e eb j t) (hjn : j + n ≤ w)
    (hZ : e + 8 * w ≤ Z) (hZb : eb + 8 * w ≤ Z)
    (sb : eb + 8 * w ≤ e ∨ e + 8 * w ≤ eb)
    (hv : wv t'.mem B (e + 8 * j) n + 2 ^ (64 * n) * (t'.gpr .rcx).toNat =
      wv t.mem B (e + 8 * j) n + (t.gpr .rdx).toNat * wv t.mem B (eb + 8 * j) n + (t.gpr .rcx).toNat)
    (ho : Outside B (e + 8 * j) (8 * n) t.mem t'.mem)
    (h14 : t'.gpr .r14 = BitVec.ofNat 64 (j + n))
    (hk : Keep [.rsi, .rax, .r11, .r12, .r13, .r15, .rcx, .r14, .rbx] t t') :
    RowInv s₀ B Z e eb (j + n) t' := by
  have hn := hI.scr.nowrap
  have rT : wv t.mem B (e + 8 * j) n = wv s₀.mem B (e + 8 * j) n := hI.out.wv (by omega_arith) (by omega_arith)
  have rB : wv t.mem B (eb + 8 * j) n = wv s₀.mem B (eb + 8 * j) n := hI.out.wv (by omega_arith) (by omega_arith)
  have rL : wv t'.mem B e j = wv t.mem B e j := ho.wv (by omega_arith) (by omega_arith)
  rw [rT, rB, hI.keep.gpr (by decide)] at hv
  refine ⟨hI.scr.congr hk.2.2, (hI.keep.trans hk).mono (by decide), h14, ?_, ?_⟩
  · exact (hI.out.mono (o' := e) (n' := 8 * (j + n)) (Nat.le_refl _) (by omega_arith)).trans
      (ho.mono (o' := e) (n' := 8 * (j + n)) (by omega_arith) (by omega_arith))
  · have hi := hI.val
    rw [wv_add, wv_add s₀.mem B e, wv_add s₀.mem B eb, rL, Nat.mul_add, Nat.pow_add]
    grind

end VG.Proof.Bignum.X86_64.AdxSquare

end

end

/-! ## AdxSquareWideWord -/

@[expose] public section

section

/-! Word-level equations retain both carry flags across stores. -/
namespace VG.Proof.Bignum.X86_64.AdxSquareWide
open VG VG.X86_64 VG.Impl.Bignum.X86_64
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

theorem store_ok {s : State} {B : Addr} {Z e j k : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B e) (h14 : s.gpr .r14 = BitVec.ofNat 64 j)
    (hZ : e + 8 * j + 8 * k + 8 ≤ Z) :
    WP isa (.block [.store (ix .r8 .r14 (8 * k)) .r11]) s fun t =>
      t.mem = s.mem.writeW (off B (e + 8 * j + 8 * k)) (s.gpr .r11) ∧
      t.cf = s.cf ∧ t.of = s.of ∧ Keep [] s t := by
  refine WP.mono (WP.keep [] (Q := fun t =>
      t.mem = s.mem.writeW (off B (e + 8 * j + 8 * k)) (s.gpr .r11) ∧
      t.cf = s.cf ∧ t.of = s.of) ?_ rfl) fun t ⟨h, kt⟩ => ⟨h.1, h.2.1, h.2.2, kt⟩
  xrun [ea_ixk s h8 h14 k, hs.st hZ]

theorem word_ok {s : State} {B : Addr} {Z e eb j k : Nat} {hi prev : Reg} {c o : Bool}
    (hs : Scr s B Z) (h8 : s.gpr .r8 = off B e) (h9 : s.gpr .r9 = off B eb)
    (h14 : s.gpr .r14 = BitVec.ofNat 64 j)
    (hZ : e + 8 * j + 8 * k + 8 ≤ Z) (hZb : eb + 8 * j + 8 * k + 8 ≤ Z)
    (hc : s.cf = some c) (ho : s.of = some o)
    (d1 : hi ≠ .r11) (d2 : prev ≠ hi) (d3 : prev ≠ .r11) (d4 : hi ≠ .r8) (d5 : hi ≠ .r14) :
    WP isa (.block (AdxSquareWide.word k hi prev)) s fun t => ∃ c' o' : Bool,
      t.cf = some c' ∧ t.of = some o' ∧
      (word t.mem B (e + 8 * j + 8 * k)).toNat +
        2 ^ 64 * ((t.gpr hi).toNat + c'.toNat + o'.toNat) =
        (word s.mem B (e + 8 * j + 8 * k)).toNat +
        (s.gpr .rdx).toNat * (word s.mem B (eb + 8 * j + 8 * k)).toNat +
        (s.gpr prev).toNat + c.toNat + o.toNat ∧
      Outside B (e + 8 * j + 8 * k) 8 s.mem t.mem ∧ Keep [hi, .r11] s t := by
  have hn := hs.nowrap
  unfold AdxSquareWide.word
  rw [WP.block_append_iff]
  refine WP.mono (wordA_ok s (readSrc_word hs (ea_ixk s h9 h14 k) hZb)
    (readSrc_word hs (ea_ixk s h8 h14 k) hZ) hc ho d1 d2 d3 d4 (by decide) d5 (by decide))
    fun a ⟨c', o', ca, oa, eq, ka⟩ => ?_
  refine WP.mono (store_ok (hs.congr ka.2.2.2) ((ka.gpr (by simp [Ne.symm d4])).trans h8)
    ((ka.gpr (by simp [Ne.symm d5])).trans h14) hZ) fun t ⟨hm, ct, ot, kt⟩ => ?_
  refine ⟨c', o', ct.trans ca, ot.trans oa, ?_, ?_, (ka.keep.trans kt).mono (by simp)⟩
  · rw [kt.gpr (by simp), hm, word_writeW_self]
    omega_using [eq]
  · rw [hm, ka.2.1]; exact writeW_outside _ _ _ (by omega_arith)
end VG.Proof.Bignum.X86_64.AdxSquareWide

end

/-! ## AdxSquareWidePair -/
section

/-! A pair returns the high half to `rcx`, leaving both flags live. -/

end

/-! ## AdxSquareWideChain -/
section

/-! Composing live-carry pairs into an unrolled multiply-add chain. -/

end

/-! ## AdxSquareWideBlock -/
section

/-! Closing a sixteen-word chain and advancing its public counter. -/

end

/-! ## AdxSquareWideRow -/
section

/-! A long-block row, with the existing row as the general-size fallback. -/

end
