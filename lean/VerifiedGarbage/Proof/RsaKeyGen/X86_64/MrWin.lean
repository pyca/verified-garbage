module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.MillerRabin.X86_64.Core
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
public import VerifiedGarbage.Proof.Bignum.X86_64.Mont
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MrSq
import VerifiedGarbage.Proof.Bignum.CrtExp
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.X86_64.CrtChecks
import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
import VerifiedGarbage.Proof.RsaKeyGen.Gcd
import VerifiedGarbage.Proof.RsaKeyGen.MrMont
import VerifiedGarbage.Proof.RsaKeyGen.Slots
import VerifiedGarbage.Proof.RsaKeyGen.Table
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.GcdE
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MontAll
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MrSel
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.TrialLoop


/-!
# A candidate on x86-64: Miller–Rabin's table entry

The selection of `T_d` into `aXm` (`d` in `kG`) by two passes of the CRT's
gathering (`Proof/Bignum/X86_64/CrtSel.lean`), over the entries `0` to `7`
and `8` to `15` (the arrays `8` to `23`): `mrSel_ok`.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64
open VG.Impl.RsaKeyGen.X86_64.Candidate VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 VG.Proof.RsaKeyGen

theorem scr_mono {s : State} {B : Addr} {Z Z' : Nat} (h : Scr s B Z) (hz : Z' ≤ Z) : Scr s B Z' :=
  let ⟨B₀, o, L, h1, h2, h3, h4⟩ := h.wr
  ⟨⟨B₀, o, L, h1, h2, by omega_using [hz, h3], h4⟩, by have := h.nowrap; omega_using [hz, this]⟩

theorem aT_eq : Crt.aT = aXm := rfl

/-- The first pass's registers. -/
theorem selRegs_ok {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z)
    (hw' : w < 2 ^ 30) :
    WP isa (.block selRegs) s fun t =>
      t.gpr .r15 = BitVec.ofNat 64 (8 * 0) ∧ t.gpr .rcx = off B (slot w (8 + 8 * 0)) ∧
      t.gpr .r11 = BitVec.ofNat 64 (8 * (w + 2)) ∧ t.gpr .r13 = BitVec.ofNat 64 (2 * ((w + 1) / 2)) ∧
      t.gpr .rbx = off B (slot w aXm) ∧ t.mem = s.mem ∧
      Keep [.rax, .r15, .rcx, .r12, .r11, .r13, .rbx] s t := by
  have hn := hg.scr.nowrap
  obtain hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    hg.scr.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  obtain h11 : BitVec.ofNat 64 w + 2 + (BitVec.ofNat 64 w + 2) + (BitVec.ofNat 64 w + 2 + (BitVec.ofNat 64 w + 2)) +
      (BitVec.ofNat 64 w + 2 + (BitVec.ofNat 64 w + 2) + (BitVec.ofNat 64 w + 2 + (BitVec.ofNat 64 w + 2))) =
      BitVec.ofNat 64 (8 * (w + 2)) := by
    rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl]
    simp only [BitVec.ofNat_add_ofNat]
    congr 1
    omega_using []
  obtain h13 : (BitVec.ofNat 64 w + 1) >>> 1 + (BitVec.ofNat 64 w + 1) >>> 1 = BitVec.ofNat 64 (2 * ((w + 1) / 2)) := by
    rw [ofNat_add_one]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega_using []
  unfold selRegs
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.r15, .r12, .r11, .r13, .rbx] (Q := fun t =>
      t.gpr .r15 = BitVec.ofNat 64 (8 * 0) ∧ t.gpr .r11 = BitVec.ofNat 64 (8 * (w + 2)) ∧
      t.gpr .r13 = BitVec.ofNat 64 (2 * ((w + 1) / 2)) ∧ t.gpr .rbx = off B (slot w aXm) ∧ t.mem = s.mem) (by
    xrun [State.ea, hdr, hg.rdi, hdrOff, hl sW (by decide), hl (sArr aXm) (by decide), hg.hdr.hw,
      hg.hdr.harr aXm (by decide), h11, h13]) rfl) fun s₁ ⟨⟨h15₁, h11₁, h13₁, hbx₁, hm₁⟩, k₁⟩ => ?_
  obtain hg₁ : Good s₁ B Z w mi := ⟨hg.scr.congr k₁.2.2, (k₁.gpr (by decide)).trans hg.rdi, by rw [hm₁]; exact hg.hdr⟩
  refine WP.mono (extBase_ok hg₁ hZ (by omega_using [hw']) (j := aT0) (by decide) (r := .rcx) (by decide)
    rfl rfl) fun t ⟨hcx, hm, k⟩ => ⟨?_, hcx, ?_, ?_, ?_, by rw [hm, hm₁], (k₁.trans k).mono (by decide)⟩
  · exact (k.gpr (by decide)).trans h15₁
  · exact (k.gpr (by decide)).trans h11₁
  · exact (k.gpr (by decide)).trans h13₁
  · exact (k.gpr (by decide)).trans hbx₁

/-- The second pass's registers, from the first's. -/
theorem selNext_ok {s : State} {B : Addr} {w : Nat} (h11 : s.gpr .r11 = BitVec.ofNat 64 (8 * (w + 2)))
    (hcx : s.gpr .rcx = off B (slot w (8 + 8 * 0))) :
    WP isa (.block selNext) s fun t =>
      t.gpr .r15 = BitVec.ofNat 64 (8 * 1) ∧ t.gpr .rcx = off B (slot w (8 + 8 * 1)) ∧ t.mem = s.mem ∧
      Keep [.rax, .r15, .rcx] s t := by
  obtain e : off B (slot w (8 + 8 * 0)) + (BitVec.ofNat 64 (8 * (w + 2)) + BitVec.ofNat 64 (8 * (w + 2)) +
      (BitVec.ofNat 64 (8 * (w + 2)) + BitVec.ofNat 64 (8 * (w + 2))) + (BitVec.ofNat 64 (8 * (w + 2)) +
      BitVec.ofNat 64 (8 * (w + 2)) + (BitVec.ofNat 64 (8 * (w + 2)) + BitVec.ofNat 64 (8 * (w + 2))))) =
      off B (slot w (8 + 8 * 1)) := by
    simp only [BitVec.ofNat_add_ofNat, off, BitVec.add_assoc]
    congr 2
    rw [show (8 : Nat) + 8 * 1 = 8 + 8 from rfl, slot_add_mul w 8 8, slot_add_mul w 8 (8 * 0)]; omega_using []
  refine WP.mono (WP.keep [.rax, .r15, .rcx] (Q := fun t => t.gpr .r15 = BitVec.ofNat 64 (8 * 1) ∧
      t.gpr .rcx = off B (slot w (8 + 8 * 1)) ∧ t.mem = s.mem) (by
    unfold selNext
    xrun [h11, hcx, e]) rfl) fun t ⟨⟨h15, hcx', hm⟩, k⟩ => ⟨h15, hcx', hm, k⟩

/-- The mask of `k + j = d` in both quadwords of `x`, `d` in `kG` and `k` in
`r15`. -/
theorem selMask_ok {t : State} {B : Addr} {k j v : Nat} (hdi : t.gpr .rdi = B)
    (hld : InRegions (t.rd ++ t.wr) (off B (8 * kG)) 8) (hN : word t.mem B (8 * kG) = BitVec.ofNat 64 v)
    (h15 : t.gpr .r15 = BitVec.ofNat 64 k) (hk : k < 16) (hj : j < 8) (hv : v < 16) (x : XReg) :
    WP isa (.block (Crt.selMask (BitVec.ofNat 32 j) (.mem (hdr kG)) x)) t fun t' =>
      (∀ q < 2, q128 (t'.xmm x) q = mask (decide (k + j = v))) ∧ (∀ y, y ≠ x → t'.xmm y = t.xmm y) ∧
      t'.mem = t.mem ∧ Keep [.r14] t t' := by
  rw [show Crt.selMask (BitVec.ofNat 32 j) (.mem (hdr kG)) x =
    ([.mov .r14 (.reg .r15), .alu .add .r14 (.imm (BitVec.ofNat 32 j)), .alu .xor .r14 (.mem (hdr kG)),
      .alu .cmp .r14 (.imm 1), .alu .sbb .r14 (.reg .r14)] : List Instr) ++
    ([.xop (.movq x .r14), .xop (.bin .punpcklqdq x x)] : List Instr) from rfl]
  refine WP.block_append_iff.mpr (WP.mono (WP.keep [.r14] (Q := fun t' =>
      (∃ b : Bool, b = decide (BitVec.ofNat 64 k + BitVec.ofNat 64 j ^^^ BitVec.ofNat 64 v = 0) ∧
        t'.gpr .r14 = mask b) ∧ t'.mem = t.mem ∧ t'.xmm = t.xmm) (by
    xrun [State.ea, hdr, hdi, hdrOff, hld, hN, h15, sx_ofNat (show j < 2 ^ 31 by omega_using [hj])]
    exact ⟨⟨_, decide_lt_one _, rfl⟩, rfl⟩) rfl) fun t₁ ⟨⟨⟨b, hb, h14⟩, hm, hx⟩, k₁⟩ => ?_)
  refine WP.mono (dupX_ok x) fun t' ⟨hd, hy, hg, hm', hrd, hwr⟩ => ⟨fun q hq => ?_,
    fun y hy' => by rw [hy y hy', hx], by rw [hm', hm], ?_⟩
  · rw [hd q hq, h14, hb, BitVec.ofNat_add_ofNat]
    congr 1
    exact decide_eq_decide.mpr (xor_eq_zero_iff.trans (ofNat64_inj (by omega_using [hk, hj]) (by omega_using [hv])))
  · exact ⟨fun r hr => by rw [hg]; exact k₁.1 r hr, hrd.trans k₁.2.1, hwr.trans k₁.2.2⟩

/-- A pass's masks and bases, from its registers. -/
theorem selMasks_ok {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z)
    {p v : Nat} (hp : p < 2) (hv : v < 16) (hN : word s.mem B (8 * kG) = BitVec.ofNat 64 v)
    (h15 : s.gpr .r15 = BitVec.ofNat 64 (8 * p)) (hcx : s.gpr .rcx = off B (slot w (8 + 8 * p)))
    (h11 : s.gpr .r11 = BitVec.ofNat 64 (8 * (w + 2))) (h13 : s.gpr .r13 = BitVec.ofNat 64 (2 * ((w + 1) / 2)))
    (hbx : s.gpr .rbx = off B (slot w aXm)) :
    WP isa (seqs selMasks) s fun t => GRegs B w p v t ∧ t.gpr .r14 = BitVec.ofNat 64 (2 * 0) ∧
      t.gpr .r11 = BitVec.ofNat 64 (8 * (w + 2)) ∧ t.mem = s.mem ∧ Keep mmRegs s t := by
  simp only [selMasks, seqs]
  obtain hld : ∀ s' : State, s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      InRegions (s'.rd ++ s'.wr) (off B (8 * kG)) 8 := fun s' _ hrd hwr => by
    rw [hrd, hwr]; exact hg.scr.ld (by have := hdr_lt_slot w 8 (show kG < 32 by decide); omega_using [hZ, this])
  obtain mstep : ∀ (s' : State) (j : Nat) (x : XReg), j < 8 → s'.gpr .rdi = B → s'.mem = s.mem → s'.rd = s.rd →
      s'.wr = s.wr → s'.gpr .r15 = BitVec.ofNat 64 (8 * p) →
      WP isa (.block (Crt.selMask (BitVec.ofNat 32 j) (.mem (hdr kG)) x)) s' fun s'' =>
        (∀ q < 2, q128 (s''.xmm x) q = mask (decide (8 * p + j = v))) ∧ (∀ y, y ≠ x → s''.xmm y = s'.xmm y) ∧
        s''.mem = s.mem ∧ s''.gpr .rdi = B ∧ s''.rd = s.rd ∧ s''.wr = s.wr ∧ s''.gpr .r15 = BitVec.ofNat 64 (8 * p) ∧
        Keep [.r14] s' s'' :=
    fun s' j x hj hdi hm hrd hwr h15' => WP.mono (selMask_ok hdi (hld s' hm hrd hwr) (by rw [hm]; exact hN) h15'
      (by omega_using [hp]) hj hv x) fun s'' ⟨hq, hy, hm', k⟩ =>
        ⟨hq, hy, hm'.trans hm, (k.gpr (by decide)).trans hdi, k.2.1.trans hrd, k.2.2.trans hwr,
          (k.gpr (by decide)).trans h15', k⟩
  refine WP.seq (WP.mono (mstep s 0 .xmm8 (by decide) hg.rdi rfl rfl rfl h15)
    fun s₀ ⟨q₀, y₀, m₀, d₀, r₀, w₀, f₀, k₀⟩ => ?_)
  refine WP.seq (WP.mono (mstep s₀ 1 .xmm9 (by decide) d₀ m₀ r₀ w₀ f₀)
    fun s₁ ⟨q₁, y₁, m₁, d₁, r₁, w₁, f₁, k₁'⟩ => ?_)
  refine WP.seq (WP.mono (mstep s₁ 2 .xmm10 (by decide) d₁ m₁ r₁ w₁ f₁)
    fun s₂ ⟨q₂, y₂, m₂, d₂, r₂, w₂, f₂, k₂⟩ => ?_)
  refine WP.seq (WP.mono (mstep s₂ 3 .xmm11 (by decide) d₂ m₂ r₂ w₂ f₂)
    fun s₃ ⟨q₃, y₃, m₃, d₃, r₃, w₃, f₃, k₃⟩ => ?_)
  refine WP.seq (WP.mono (mstep s₃ 4 .xmm12 (by decide) d₃ m₃ r₃ w₃ f₃)
    fun s₄ ⟨q₄, y₄, m₄, d₄, r₄, w₄, f₄, k₄⟩ => ?_)
  refine WP.seq (WP.mono (mstep s₄ 5 .xmm13 (by decide) d₄ m₄ r₄ w₄ f₄)
    fun s₅ ⟨q₅, y₅, m₅, d₅, r₅, w₅, f₅, k₅⟩ => ?_)
  refine WP.seq (WP.mono (mstep s₅ 6 .xmm14 (by decide) d₅ m₅ r₅ w₅ f₅)
    fun s₆ ⟨q₆, y₆, m₆, d₆, r₆, w₆, f₆, k₆⟩ => ?_)
  refine WP.seq (WP.mono (mstep s₆ 7 .xmm15 (by decide) d₆ m₆ r₆ w₆ f₆)
    fun s₇ ⟨q₇, y₇, m₇, d₇, r₇, w₇, f₇, k₇⟩ => ?_)
  refine WP.seq (WP.mono (gKeep_ok f₇ hp) fun s₈ ⟨q₈, y₈, m₈, k₈⟩ => ?_)
  obtain kM := ((((((((k₀.trans k₁').trans k₂).trans k₃).trans k₄).trans k₅).trans k₆).trans k₇).trans k₈)
  obtain hcx₈ : s₈.gpr .rcx = off B (slot w (8 + 8 * p)) := (kM.gpr (by decide)).trans hcx
  obtain h11₈ : s₈.gpr .r11 = BitVec.ofNat 64 (8 * (w + 2)) := (kM.gpr (by decide)).trans h11
  refine WP.mono (gBases_ok hcx₈ h11₈) fun s₉ ⟨hb, h14, m₉, x₉, k₉⟩ => ?_
  obtain kA := kM.trans k₉
  obtain hG : GRegs B w p v s₉ := by
    refine ⟨hb, by rw [kA.gpr (by decide), aT_eq]; exact hbx, by rw [kA.gpr (by decide)]; exact h13,
      fun k hk q hq => ?_, fun q hq => by rw [x₉]; exact q₈ q hq⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega_using [hk]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show gX 0 = .xmm8 from rfl, x₉, y₈ _ (by decide), y₇ _ (by decide), y₆ _ (by decide), y₅ _ (by decide),
        y₄ _ (by decide), y₃ _ (by decide), y₂ _ (by decide), y₁ _ (by decide)]; exact q₀ q hq
    · rw [show gX 1 = .xmm9 from rfl, x₉, y₈ _ (by decide), y₇ _ (by decide), y₆ _ (by decide), y₅ _ (by decide),
        y₄ _ (by decide), y₃ _ (by decide), y₂ _ (by decide)]; exact q₁ q hq
    · rw [show gX 2 = .xmm10 from rfl, x₉, y₈ _ (by decide), y₇ _ (by decide), y₆ _ (by decide), y₅ _ (by decide),
        y₄ _ (by decide), y₃ _ (by decide)]; exact q₂ q hq
    · rw [show gX 3 = .xmm11 from rfl, x₉, y₈ _ (by decide), y₇ _ (by decide), y₆ _ (by decide), y₅ _ (by decide),
        y₄ _ (by decide)]; exact q₃ q hq
    · rw [show gX 4 = .xmm12 from rfl, x₉, y₈ _ (by decide), y₇ _ (by decide), y₆ _ (by decide), y₅ _ (by decide)]
      exact q₄ q hq
    · rw [show gX 5 = .xmm13 from rfl, x₉, y₈ _ (by decide), y₇ _ (by decide), y₆ _ (by decide)]; exact q₅ q hq
    · rw [show gX 6 = .xmm14 from rfl, x₉, y₈ _ (by decide), y₇ _ (by decide)]; exact q₆ q hq
    · rw [show gX 7 = .xmm15 from rfl, x₉, y₈ _ (by decide)]; exact q₇ q hq
  exact ⟨hG, h14, by rw [kA.gpr (by decide)]; exact h11, by rw [m₉, m₈, m₇], kA.mono (by decide)⟩

/-- A pass's loop, from its masks and bases: each pair of words of `aXm`
below `2 ⌈w / 2⌉` becomes `gval`; `rcx`, `r11`, `r13` and `rbx` kept. -/
theorem selLoop_ok' {s : State} {B : Addr} {Z w : Nat} {p v : Nat} (hs : Scr s B Z)
    (hZ : slot w 8 + tabBytes w ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 30) (hp : p < 2) (hG : GRegs B w p v s)
    (h14 : s.gpr .r14 = BitVec.ofNat 64 (2 * 0)) :
    WP isa (.loop (seqs Crt.gatherBody) .ne) s fun t =>
      (∀ k < 2 * ((w + 1) / 2), word t.mem B (slot w aXm + 8 * k) = gval s.mem B w p v k) ∧
      Outside B (slot w aXm) (16 * ((w + 1) / 2)) s.mem t.mem ∧ (∀ r, r ≠ .r14 → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr :=
  WP.mono (gLoop_ok (scr_mono hs hZ) hG hp h14 hw hw') fun t hI => ⟨fun k hk => by
    have := hI.val k hk
    rw [aT_eq] at this
    rw [this]
    simp only [show k < 2 * ((w + 1) / 2) from hk, ↓reduceIte], by rw [← aT_eq]; exact hI.out, hI.gpr, hI.rd, hI.wr⟩

theorem mrSel_eq : mrSel = ([seqs (.block selRegs :: selMasks)] : List (Prog isa)) ++
    (([.loop (seqs Crt.gatherBody) .ne] : List (Prog isa)) ++ (([seqs (.block selNext :: selMasks)] : List (Prog isa)) ++
      ([.loop (seqs Crt.gatherBody) .ne] : List (Prog isa)))) := rfl

/-- The selection of `T_v`, `v < 16` in `kG`, into `aXm`. -/
theorem mrSel_ok {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} (hg : Good s B Z w mi)
    (hZ : slot w 8 + tabBytes w ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 30) {v : Nat} (hv : v < 16)
    (hN : word s.mem B (8 * kG) = BitVec.ofNat 64 v) :
    WP isa (seqs mrSel) s fun t =>
      wv t.mem B (slot w aXm) w = wv s.mem B (slot w (8 + v)) w ∧
      Outside B (slot w aXm) (8 * (w + 2)) s.mem t.mem ∧ Keep mmRegs s t := by
  have hn := hg.scr.nowrap
  obtain hZ8 : slot w 8 ≤ Z := by unfold tabBytes at hZ; omega_using [hZ]
  obtain hX8 := slot_le (w := w) (show aXm < 8 by decide)
  obtain hXs := slot_succ w aXm
  obtain hXe := slot_mono w (show aXm + 1 ≤ 8 by decide)
  rw [mrSel_eq]
  -- The first pass.
  refine wp_seqs_append (by simp) (by simp) ?_
  simp only [seqs]
  refine WP.seq (WP.mono (selRegs_ok hg hZ8 hw') fun s₁ ⟨h15, hcx, h11, h13, hbx, hm₁, k₁⟩ => ?_)
  obtain hg₁ : Good s₁ B Z w mi := ⟨hg.scr.congr k₁.2.2, (k₁.gpr (by decide)).trans hg.rdi, by rw [hm₁]; exact hg.hdr⟩
  refine WP.mono (selMasks_ok hg₁ hZ8 (p := 0) (by decide) hv (by rw [hm₁]; exact hN) h15 hcx h11 h13 hbx)
    fun s₂ ⟨hG₂, h14₂, h11₂, hm₂, k₂⟩ => ?_
  refine wp_seqs_append (by simp) (by simp) ?_
  simp only [seqs]
  refine WP.mono (selLoop_ok' (hg₁.scr.congr k₂.2.2) hZ hw hw' (by decide) hG₂ h14₂)
    fun s₃ ⟨hv₃, ho₃, hgp₃, hrd₃, hwr₃⟩ => ?_
  obtain hg₃ : Good s₃ B Z w mi := ⟨(hg₁.scr.congr k₂.2.2).congr hwr₃, (hgp₃ .rdi (by decide)).trans
    ((k₂.gpr (by decide)).trans hg₁.rdi), Hdr.outside (by rw [hm₂, hm₁]; exact hg.hdr) ho₃ (by unfold slot; omega_using [])⟩
  obtain hN₃ : word s₃.mem B (8 * kG) = BitVec.ofNat 64 v := by
    rw [ho₃.word (Or.inl (hdr_lt_slot w aXm (show kG < 32 by decide))) (by unfold kG sFn; omega_using []), hm₂, hm₁]; exact hN
  -- The second pass.
  obtain h11₃ : s₃.gpr .r11 = BitVec.ofNat 64 (8 * (w + 2)) := (hgp₃ .r11 (by decide)).trans h11₂
  obtain hcx₃ : s₃.gpr .rcx = off B (slot w (8 + 8 * 0)) := (hgp₃ .rcx (by decide)).trans (hG₂.base 0 (by decide))
  obtain h13₃ : s₃.gpr .r13 = BitVec.ofNat 64 (2 * ((w + 1) / 2)) := (hgp₃ .r13 (by decide)).trans hG₂.r13
  obtain hbx₃ : s₃.gpr .rbx = off B (slot w aXm) := (hgp₃ .rbx (by decide)).trans (by rw [← aT_eq]; exact hG₂.bx)
  refine wp_seqs_append (by simp) (by simp) ?_
  simp only [seqs]
  refine WP.seq (WP.mono (selNext_ok h11₃ hcx₃) fun s₄ ⟨h15₄, hcx₄, hm₄, k₄⟩ => ?_)
  obtain hg₄ : Good s₄ B Z w mi := ⟨hg₃.scr.congr k₄.2.2, (k₄.gpr (by decide)).trans hg₃.rdi, by rw [hm₄]; exact hg₃.hdr⟩
  refine WP.mono (selMasks_ok hg₄ hZ8 (p := 1) (by decide) hv (by rw [hm₄]; exact hN₃) h15₄ hcx₄
    ((k₄.gpr (by decide)).trans h11₃) ((k₄.gpr (by decide)).trans h13₃) ((k₄.gpr (by decide)).trans hbx₃))
    fun s₅ ⟨hG₅, h14₅, _, hm₅, k₅⟩ => ?_
  refine WP.mono (selLoop_ok' (hg₄.scr.congr k₅.2.2) hZ hw hw' (by decide) hG₅ h14₅)
    fun t ⟨hv₂, ho₂, hgpt, hrdt, hwrt⟩ => ?_
  obtain kt : Keep mmRegs s₅ t := ⟨fun r hr => hgpt r (fun h => hr (by rw [h]; decide)), hrdt, hwrt⟩
  obtain kst : Keep mmRegs s₂ s₃ := ⟨fun r hr => hgp₃ r (fun h => hr (by rw [h]; decide)), hrd₃, hwr₃⟩
  obtain hE : ∀ j < 16, ∀ k < 2 * ((w + 1) / 2), word s₃.mem B (slot w (8 + j) + 8 * k) =
      word s.mem B (slot w (8 + j) + 8 * k) := fun j hj k hk => by
    have := ent_le w (n := 16) hj
    have := slot_mono w (show 8 ≤ 8 + j by omega_using [])
    rw [ho₃.word (Or.inr (by omega_arith)) (by omega_arith), hm₂, hm₁]
  rw [hm₅, hm₄] at hv₂ ho₂
  refine ⟨wv_congr2 fun i hi => ?_, ?_, (((((k₁.trans k₂).trans kst).trans k₄).trans k₅).trans kt).mono (by decide)⟩
  · have hk : i < 2 * ((w + 1) / 2) := by omega_using [hi]
    rw [hv₂ i hk]
    unfold gval
    rw [aT_eq, hv₃ i hk]
    unfold gval
    rw [aT_eq, hm₂, hm₁]
    simp only [gacc_eq, gath_and_mask]
    by_cases h8 : v < 8
    · simp [show ¬ 8 * 1 ≤ v by omega_using [h8], show v ≤ 8 * 0 + 7 by omega_using [h8]]
    · simp [show 8 * 1 ≤ v by omega_using [h8], show v ≤ 8 * 1 + 7 by omega_using [hv], show ¬ v ≤ 8 * 0 + 7 by omega_using [h8],
        show (8 : Nat) + 8 * 1 + (v - 8 * 1) = 8 + v by omega_using [h8], ← hm₂, ← hm₁, hE v hv i hk]
  · rw [hm₂, hm₁] at ho₃
    exact (ho₃.trans ho₂).mono (by omega_using []) (by omega_using [])

end VG.Proof.RsaKeyGen.X86_64

end

/-!
# A candidate on x86-64: one window of Miller–Rabin's exponentiation

`TabOK`: the table `T_j = b^j R mod c`. `mrWin_ok`: from `y R mod c` in
`aY`, the flag and the digit `d` at the top of `kV`, the window of
`Proof/RsaKeyGen/MrWindow.lean` (`wWin`), `kV` shifted left by 4 and `kBits`
decremented.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64
open VG.Impl.RsaKeyGen.X86_64.Candidate VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 VG.Proof.RsaKeyGen

/-- The table of the witness `b`: entry `j` (the array `8 + j`) is
`b^j R mod c`. -/
def TabOK (m : Mem) (B : Addr) (w c b : Nat) : Prop :=
  ∀ j < 16, wv m B (slot w (8 + j)) w = Spec.Rsa.powMod b j c * 2 ^ (64 * w) % c

theorem slot_lt24 (w : Nat) {j : Nat} (hj : j ≤ 24) : slot w j ≤ 256 + 192 * (w + 2) := by
  have := slot_mono w hj
  obtain e : slot w 24 = 256 + 192 * (w + 2) := by unfold slot hdrBytes; omega_arith
  omega_arith

theorem slot_lt27 (w : Nat) {j : Nat} (hj : j ≤ 27) : slot w j ≤ 256 + 216 * (w + 2) := by
  have := slot_mono w hj
  obtain e : slot w 27 = 256 + 216 * (w + 2) := by unfold slot hdrBytes; omega_arith
  omega_arith

/-- The table survives changes below it. -/
theorem TabOK.of_low {m m' : Mem} {B : Addr} {w c b : Nat} {rs : List (Nat × Nat)} (h : TabOK m B w c b)
    (hf : Frm B rs m m') (hl : ∀ r ∈ rs, r.1 + r.2 ≤ slot w 8) (hw : w < 2 ^ 31) : TabOK m' B w c b := fun j hj => by
  have := slot_mono w (show 8 ≤ 8 + j by omega_arith)
  have := slot_lt24 w (show 8 + j + 1 ≤ 24 by omega_arith)
  have := slot_succ w (8 + j)
  rw [hf.wv_eq (fun r hr => Or.inr (by have := hl r hr; omega_arith)) (by omega_arith)]
  exact h j hj

/-- `ECtx` survives changes below the table. -/
theorem ECtx.of_low {m m' : Mem} {B : Addr} {w c : Nat} {rs : List (Nat × Nat)} (h : ECtx m B w c)
    (hf : Frm B rs m m') (hl : ∀ r ∈ rs, r.1 + r.2 ≤ slot w 8) (hn : B.toNat + slot w aE + 8 * (w + 1) ≤ 2 ^ 64) :
    ECtx m' B w c :=
  h.of_frm hf (fun r hr => Or.inr (by have := hl r hr; have := slot_mono w (show 8 ≤ aE by decide); omega_arith)) hn

/-- What a window changes. -/
def winRanges (w : Nat) : List (Nat × Nat) :=
  [(slot w aAcc, 8 * (w + 2)), (slot w aTmp, 8 * (w + 2)), (slot w aY, 8 * (w + 2)), (slot w aXm, 8 * (w + 2)),
    (8 * kG, 8), (8 * kFlag, 8), (8 * kV, 8), (8 * kBits, 8)]

/-- `winRanges`'s ranges, in the header and in the arrays. -/
theorem winRanges_shape (w : Nat) : VG.Proof.RsaKeyGen.RangeShape w [(248, 8), (176, 8), (208, 8), (224, 8)]
    [(2, 1), (3, 1), (6, 1), (5, 1)] (winRanges w) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    winRanges, Public.aAcc, Public.aTmp, Public.aXm, Public.aY, aAcc, aTmp, aXm, aY, kT0, sFn, kG, kV, kBits, kFlag, kPlen, kT2] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨(2, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inr ⟨(3, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inr ⟨(6, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inr ⟨(5, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inl (by decide)

/-- What a window changes before its flag. -/
def midRanges (w : Nat) : List (Nat × Nat) :=
  [(slot w aAcc, 8 * (w + 2)), (slot w aTmp, 8 * (w + 2)), (slot w aY, 8 * (w + 2)), (slot w aXm, 8 * (w + 2)),
    (8 * kG, 8)]

/-- `midRanges`'s ranges, in the header and in the arrays. -/
theorem midRanges_shape (w : Nat) : VG.Proof.RsaKeyGen.RangeShape w [(248, 8)]
    [(2, 1), (3, 1), (6, 1), (5, 1)] (midRanges w) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    midRanges, Public.aAcc, Public.aTmp, Public.aXm, Public.aY, aAcc, aTmp, aXm, aY, sFn, kG] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨(2, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inr ⟨(3, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inr ⟨(6, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inr ⟨(5, 1), by decide, by simp only [slot, hdrBytes]; omega_using [],
      by simp only [slot, hdrBytes]; omega_using []⟩
  · exact .inl (by decide)

theorem midRanges_sub (w : Nat) : ∀ r ∈ midRanges w, r ∈ winRanges w := by
  simp only [midRanges, winRanges, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp

theorem winRanges_low (w : Nat) : ∀ r ∈ winRanges w, r.1 + r.2 ≤ slot w 8 := by
  obtain h1 := slot_le (w := w) (show aAcc < 8 by decide)
  obtain h2 := slot_le (w := w) (show aTmp < 8 by decide)
  obtain h3 := slot_le (w := w) (show aY < 8 by decide)
  obtain h4 := slot_le (w := w) (show aXm < 8 by decide)
  obtain h5 := hdr_lt_slot w 8 (show 31 < 32 by decide)
  simp only [winRanges, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [kG, kFlag, kPlen, kV, kT0, kBits, kT2, sFn] at * <;> omega_arith

/-- `MrCtx` survives changes within a window's ranges. -/
theorem MrCtx.of_win {s t : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} {c bm : Nat}
    (hc : MrCtx s B Z w mi c bm) (hd : MrDims B Z w) (hf : Frm B (winRanges w) s.mem t.mem) (hs : Scr t B Z)
    (hdi : t.gpr .rdi = B) : MrCtx t B Z w mi c bm :=
  hc.of_frm hd hf hs hdi (by simp only [winRanges]; rng_disj) (by simp only [winRanges]; rng_disj)
    (by simp only [winRanges]; rng_disj) (by simp only [winRanges]; rng_disj) (by simp only [winRanges]; rng_disj)

theorem mrSq_wsq (M : Mont) {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} {c bm : Nat} {st : Nat × Bool}
    (hd : MrDims B Z w) (hc : MrCtx s B Z w mi c bm) (hodd : c % 2 = 1) (hc1 : 1 < c)
    (hY : wv s.mem B (slot w aY) w = st.1 * 2 ^ (64 * w) % c) (hP : word s.mem B (8 * kFlag) = mask st.2) :
    WP isa (seqs (mrSq M.mm)) s fun t =>
      MrCtx t B Z w mi c bm ∧ wv t.mem B (slot w aY) w = (wSq c true st).1 * 2 ^ (64 * w) % c ∧
      word t.mem B (8 * kFlag) = mask (wSq c true st).2 ∧ Frm B (sqRanges w) s.mem t.mem ∧ Keep mmRegs s t :=
  mrSq_ok M hd hc hodd hc1 hY hP

/-- Four squarings. -/
theorem sq4_ok (M : Mont) {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} {c bm : Nat} {st : Nat × Bool}
    (hd : MrDims B Z w) (hc : MrCtx s B Z w mi c bm) (hodd : c % 2 = 1) (hc1 : 1 < c)
    (hY : wv s.mem B (slot w aY) w = st.1 * 2 ^ (64 * w) % c) (hP : word s.mem B (8 * kFlag) = mask st.2) :
    WP isa (seqs (mrSq M.mm ++ (mrSq M.mm ++ (mrSq M.mm ++ mrSq M.mm)))) s fun t =>
      MrCtx t B Z w mi c bm ∧
      wv t.mem B (slot w aY) w = (wSq c true (wSq c true (wSq c true (wSq c true st)))).1 * 2 ^ (64 * w) % c ∧
      word t.mem B (8 * kFlag) = mask (wSq c true (wSq c true (wSq c true (wSq c true st)))).2 ∧
      Frm B (sqRanges w) s.mem t.mem ∧ Keep mmRegs s t := by
  refine wp_seqs_append (by simp [mrSq]) (by simp [mrSq]) (WP.mono (mrSq_wsq M hd hc hodd hc1 hY hP)
    fun s₁ ⟨hc₁, hY₁, hP₁, hf₁, k₁⟩ => ?_)
  refine wp_seqs_append (by simp [mrSq]) (by simp [mrSq]) (WP.mono (mrSq_wsq M hd hc₁ hodd hc1 hY₁ hP₁)
    fun s₂ ⟨hc₂, hY₂, hP₂, hf₂, k₂⟩ => ?_)
  refine wp_seqs_append (by simp [mrSq]) (by simp [mrSq]) (WP.mono (mrSq_wsq M hd hc₂ hodd hc1 hY₂ hP₂)
    fun s₃ ⟨hc₃, hY₃, hP₃, hf₃, k₃⟩ => ?_)
  exact WP.mono (mrSq_wsq M hd hc₃ hodd hc1 hY₃ hP₃) fun t ⟨hct, hYt, hPt, hft, kt⟩ =>
    ⟨hct, hYt, hPt, ((hf₁.trans hf₂).trans hf₃).trans hft, (((k₁.trans k₂).trans k₃).trans kt).mono (by decide)⟩

/-- The window's flag. -/
theorem win_flag (P e1 em z : Bool) :
    mask P &&& mask z ||| (mask e1 ||| mask em) &&& (mask z ^^^ BitVec.signExtend 64 (BitVec.ofInt 32 (-1))) =
      mask (if z then P else e1 || em) := by
  cases P <;> cases e1 <;> cases em <;> cases z <;> decide

theorem top_nibble (V : BitVec 64) : (V >>> 60).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := V.isLt
  omega_arith

theorem mrWin_eq (mul : Nat → Nat → Nat → Prog isa) : mrWin mul =
    mrSq mul ++ (mrSq mul ++ (mrSq mul ++ mrSq mul)) ++
      (([.block [.mov .rax (.mem (hdr kV)), .shift .shr .rax 60, .store (hdr kG) .rax]] : List (Prog isa)) ++
        (mrSel ++ ([mul aY aY aXm] ++ (eqMask aRm1 ++
          (([.block [.store (hdr kG) .r11]] : List (Prog isa)) ++ (eqMask aR1 ++
            ([.block [.mov .rax (.mem (hdr kV)), .shift .shr .rax 60, .alu .cmp .rax (.imm 1),
              .alu .sbb .r15 (.reg .r15), .mov .rdx (.mem (hdr kG)), .alu .or .r11 (.reg .rdx),
              .mov .rax (.mem (hdr kFlag)), .alu .and .rax (.reg .r15), .alu .xor .r15 (.imm (BitVec.ofInt 32 (-1))),
              .alu .and .r11 (.reg .r15), .alu .or .rax (.reg .r11), .store (hdr kFlag) .rax,
              .mov .rax (.mem (hdr kV)), .shift .shl .rax 4, .store (hdr kV) .rax,
              .mov .rax (.mem (hdr kBits)), .alu .sub .rax (.imm 1), .store (hdr kBits) .rax]] :
              List (Prog isa)))))))) := by
  simp only [mrWin, List.append_assoc]

/-- One window. -/
theorem mrWin_ok (M : Mont) {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} {c bm b y : Nat} {P : Bool}
    (hd : MrDims B Z w) (hc : MrCtx s B Z w mi c bm) (hT : TabOK s.mem B w c b) (hodd : c % 2 = 1) (hc1 : 1 < c)
    (hY : wv s.mem B (slot w aY) w = y * 2 ^ (64 * w) % c) (hP : word s.mem B (8 * kFlag) = mask P)
    {V : BitVec 64} {n : Nat} (hV : word s.mem B (8 * kV) = V)
    (hnb : word s.mem B (8 * kBits) = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hn' : n < 2 ^ 64) :
    WP isa (seqs (mrWin M.mm)) s fun t =>
      MrCtx t B Z w mi c bm ∧ TabOK t.mem B w c b ∧
      wv t.mem B (slot w aY) w = (wWin c b (V >>> 60).toNat (y, P)).1 * 2 ^ (64 * w) % c ∧
      word t.mem B (8 * kFlag) = mask (wWin c b (V >>> 60).toNat (y, P)).2 ∧
      word t.mem B (8 * kV) = V <<< 4 ∧ word t.mem B (8 * kBits) = BitVec.ofNat 64 (n - 1) ∧
      t.zf = some (decide (n - 1 = 0)) ∧ Frm B (winRanges w) s.mem t.mem ∧ Keep mmRegs s t := by
  have hg := hc.good
  have hZ := hd.z
  have hXZ := hd.x
  have hw := hd.w4
  obtain hw' : w < 2 ^ 30 := by have := hd.w128; omega_arith
  have hn := hg.scr.nowrap
  obtain hR : Nat.Coprime (2 ^ (64 * w)) c := VG.Proof.Bignum.coprime_pow2 hodd _
  obtain hc0 : 0 < c := by omega_arith
  obtain hTZ : slot w 8 + tabBytes w ≤ Z := by
    have := slot_mono w (show 24 ≤ aRm1 by decide); unfold tabBytes slot at *; omega_arith
  generalize hd' : (V >>> 60).toNat = d
  obtain hd16 : d < 16 := hd' ▸ top_nibble V
  rw [mrWin_eq]
  -- The four squarings.
  refine wp_seqs_append (by simp [mrSq]) (by simp) (WP.mono (sq4_ok M hd hc hodd hc1 (st := (y, P)) hY hP)
    fun s₁ ⟨hc₁, hY₁, hP₁, hf₁, k₁⟩ => ?_)
  generalize hs4 : wSq c true (wSq c true (wSq c true (wSq c true (y, P)))) = s4 at hY₁ hP₁
  have hg₁ := hc₁.good
  obtain hlo₁ : ∀ i, i = kV ∨ i = kBits → word s₁.mem B (8 * i) = word s.mem B (8 * i) := fun i hi => by
    rcases hi with rfl | rfl
    · exact hf₁.word_eq (by simp only [sqRanges]; rng_disj) (by unfold kV kT0 sFn; omega_arith)
    · exact hf₁.word_eq (by simp only [sqRanges]; rng_disj) (by unfold kBits kT2 sFn; omega_arith)
  obtain hT₁ : TabOK s₁.mem B w c b := hT.of_low hf₁ (fun r hr => winRanges_low w r (by
    simp only [sqRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [winRanges, List.mem_cons, List.not_mem_nil, or_false]
    rcases hr with rfl | rfl | rfl | rfl <;> simp)) (by omega_arith)
  -- The digit into `kG`.
  obtain hl : ∀ (t : State), Scr t B Z → ∀ i < 32, InRegions (t.rd ++ t.wr) (off B (8 * i)) 8 := fun t hs i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; omega_arith)
  obtain hst : ∀ (t : State), Scr t B Z → ∀ i < 32, InRegions t.wr (off B (8 * i)) 8 := fun t hs i hi =>
    hs.st (by have := hdr_lt_slot w 8 hi; omega_arith)
  refine wp_seqs_append (by simp) (by simp [mrSel]) ?_
  simp only [seqs]
  refine WP.mono (WP.keep [.rax] (Q := fun t => t.mem = s₁.mem.writeW (off B (8 * kG)) (BitVec.ofNat 64 d)) (by
    xrun [State.ea, hdr, hg₁.rdi, hdrOff, hl s₁ hg₁.scr kV (by decide), hst s₁ hg₁.scr kG (by decide),
      hlo₁ kV (Or.inl rfl), hV]
    rw [← hd', BitVec.ofNat_toNat, BitVec.setWidth_eq]) rfl) fun s₂ ⟨hm₂, k₂⟩ => ?_
  obtain hf₂ : Frm B [(8 * kG, 8)] s₁.mem s₂.mem := by
    rw [hm₂]; exact Frm.of_outside (writeW_outside _ B _ (d := 8 * kG) (by unfold kG sFn; omega_arith)) (by simp)
  obtain hg₂ : Good s₂ B Z w mi := ⟨hg₁.scr.congr k₂.2.2, (k₂.gpr (by decide)).trans hg₁.rdi,
    Hdr.of_frm hg₁.hdr hf₂ (VG.Proof.RsaKeyGen.HdrShapeC.geD rfl rfl)⟩
  -- `T_d` into `aXm`.
  refine wp_seqs_append (by simp [mrSel]) (by simp) ?_
  refine WP.mono (mrSel_ok hg₂ hTZ (by omega_arith) hw' hd16 (by rw [hm₂, word_writeW_self])) fun s₃ ⟨hv₃, ho₃, k₃⟩ => ?_
  obtain hf₃ : Frm B [(slot w aXm, 8 * (w + 2))] s₂.mem s₃.mem := Frm.of_outside ho₃ (by simp)
  obtain hg₃ : Good s₃ B Z w mi := ⟨hg₂.scr.congr k₃.2.2, (k₃.gpr (by decide)).trans hg₂.rdi,
    Hdr.of_frm hg₂.hdr hf₃ (VG.Proof.RsaKeyGen.HdrShapeC.geD rfl rfl)⟩
  obtain hf13 : Frm B (midRanges w) s₁.mem s₃.mem := (hf₂.mono (by simp [midRanges])).trans (hf₃.mono (by simp [midRanges]))
  obtain hc₃ : MrCtx s₃ B Z w mi c bm := hc₁.of_win hd (hf13.mono (midRanges_sub w)) hg₃.scr hg₃.rdi
  obtain hT₂ : TabOK s₂.mem B w c b := hT₁.of_low hf₂ (VG.Proof.RsaKeyGen.SlotShapeC.leD rfl rfl) (by omega_arith)
  obtain hX₃ : wv s₃.mem B (slot w aXm) w = Spec.Rsa.powMod b d c * 2 ^ (64 * w) % c := by rw [hv₃]; exact hT₂ d hd16
  obtain hY₃ : wv s₃.mem B (slot w aY) w = s4.1 * 2 ^ (64 * w) % c := by
    have := slot_le (w := w) (show aY < 8 by decide)
    rw [hf₃.wv_eq (d := slot w aY) (k := w) (VG.Proof.RsaKeyGen.SlotShapeC.apartW rfl rfl) (by omega_arith),
      hf₂.wv_eq (d := slot w aY) (k := w) (VG.Proof.RsaKeyGen.SlotShapeC.apartW rfl rfl) (by omega_arith)]; exact hY₁
  -- `y := y T_d`.
  refine wp_seqs_append (by simp) (by simp [eqMask]) ?_
  refine WP.mono (M.mm_ok hg₃ hZ (by omega_arith) (by omega_arith) (o := aY) (a := aY) (b := aXm) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hc₃.inv
    (by rw [hX₃, hc₃.n]; exact Nat.mod_lt _ hc0)) fun s₄ ⟨hg₄, hlt₄, hy₄, ha₄, k₄⟩ => ?_
  rw [hc₃.n] at hlt₄ hy₄
  rw [hY₃, hX₃] at hy₄
  obtain hY₄ : wv s₄.mem B (slot w aY) w = s4.1 * Spec.Rsa.powMod b d c % c * 2 ^ (64 * w) % c :=
    mont_val hR hlt₄ hy₄ rfl rfl
  obtain hf₄ : Frm B (midRanges w) s₃.mem s₄.mem := Frm.of_arrays ha₄ (by simp [midRanges])
  obtain hc₄ : MrCtx s₄ B Z w mi c bm := hc₃.of_win hd (hf₄.mono (midRanges_sub w)) hg₄.scr hg₄.rdi
  obtain hlt2 : s4.1 * Spec.Rsa.powMod b d c % c < c := Nat.mod_lt _ hc0
  -- `y = c − 1` into `kG`, `y = 1` into `r11`.
  refine wp_seqs_append (by simp [eqMask]) (by simp) ?_
  refine WP.mono (eqMask_ok hg₄ hZ (by omega_arith) (by omega_arith) (j := aRm1) (by decide) hXZ)
    fun s₅ ⟨hbp₅, hm₅, k₅⟩ => ?_
  obtain em1 : decide (s4.1 * Spec.Rsa.powMod b d c % c * 2 ^ (64 * w) % c = c - 2 ^ (64 * w) % c) =
      decide (s4.1 * Spec.Rsa.powMod b d c % c = c - 1) := decide_eq_decide.mpr (mont_eq_m1 hR hc1 hlt2)
  rw [hY₄, hc₄.rm1, em1] at hbp₅
  obtain hdi₅ : s₅.gpr .rdi = B := (k₅.gpr (by decide)).trans hg₄.rdi
  obtain hs₅ := hg₄.scr.congr k₅.2.2
  refine wp_seqs_append (by simp) (by simp [eqMask]) ?_
  refine WP.mono (WP.keep [] (Q := fun t => t.mem = s₅.mem.writeW (off B (8 * kG)) (s₅.gpr .r11)) (by
    xrun [State.ea, hdr, hdi₅, hdrOff, hst s₅ hs₅ kG (by decide)]) rfl) fun s₆ ⟨hm₆, k₆⟩ => ?_
  obtain hg₆ : Good s₆ B Z w mi := ⟨hs₅.congr k₆.2.2, (k₆.gpr (by decide)).trans hdi₅,
    by rw [hm₆, hm₅]; exact hg₄.hdr.store (by decide) (by decide) _⟩
  obtain hY₆ : wv s₆.mem B (slot w aY) w = wv s₄.mem B (slot w aY) w := by
    rw [hm₆, hdrStore_wv _ _ _ (by decide) (by decide) (by omega_arith), hm₅]
  obtain hR1₆ : wv s₆.mem B (slot w aR1) w = wv s₄.mem B (slot w aR1) w := by
    rw [hm₆, (writeW_outside _ B _ (d := 8 * kG) (by unfold kG sFn; omega_arith)).wv
      (Or.inr (by unfold slot kG sFn aR1 hdrBytes; omega_arith)) (by unfold slot aR1 aRm1 at *; omega_arith), hm₅]
  refine wp_seqs_append (by simp [eqMask]) (by simp) ?_
  refine WP.mono (eqMask_ok hg₆ hZ (by omega_arith) (by omega_arith) (j := aR1) (by decide)
    (by unfold slot aR1 aRm1 at *; omega_arith)) fun s₇ ⟨hbp₇, hm₇, k₇⟩ => ?_
  obtain e1 : decide (s4.1 * Spec.Rsa.powMod b d c % c * 2 ^ (64 * w) % c = 2 ^ (64 * w) % c) =
      decide (s4.1 * Spec.Rsa.powMod b d c % c = 1) := decide_eq_decide.mpr (mont_eq_one hR hc1 hlt2)
  rw [hY₆, hR1₆, hY₄, hc₄.r1, e1] at hbp₇
  obtain hg₇ : Good s₇ B Z w mi := ⟨hg₆.scr.congr k₇.2.2, (k₇.gpr (by decide)).trans hg₆.rdi, by rw [hm₇]; exact hg₆.hdr⟩
  -- The header words after `y := y T_d`.
  obtain hf17 : Frm B (midRanges w) s₁.mem s₇.mem := by
    refine (hf13.trans hf₄).trans ?_
    rw [hm₇, hm₆, hm₅]
    exact Frm.of_outside (writeW_outside _ B _ (d := 8 * kG) (by unfold kG sFn; omega_arith)) (by simp [midRanges])
  obtain hh₇ : ∀ i, i = kV ∨ i = kBits ∨ i = kFlag → word s₇.mem B (8 * i) = word s₁.mem B (8 * i) := fun i hi => by
    obtain h32 : i < 32 := by rcases hi with rfl | rfl | rfl <;> decide
    refine hf17.word_eq ?_ (by omega_arith)
    simp only [midRanges]
    rcases hi with rfl | rfl | rfl <;> rng_disj
  obtain hG₇ : word s₇.mem B (8 * kG) = mask (decide (s4.1 * Spec.Rsa.powMod b d c % c = c - 1)) := by
    rw [hm₇, hm₆, word_writeW_self, ← hbp₅]
  -- The flag, `kV` and `kBits`.
  obtain hV₇ : word s₇.mem B (8 * kV) = V := by rw [hh₇ kV (Or.inl rfl), hlo₁ kV (Or.inl rfl)]; exact hV
  obtain hB₇ : word s₇.mem B (8 * kBits) = BitVec.ofNat 64 n := by
    rw [hh₇ kBits (Or.inr (Or.inl rfl)), hlo₁ kBits (Or.inr rfl)]; exact hnb
  obtain hP₇ : word s₇.mem B (8 * kFlag) = mask s4.2 := by rw [hh₇ kFlag (Or.inr (Or.inr rfl))]; exact hP₁
  obtain hz : decide ((V >>> 60).toNat < (1 : BitVec 64).toNat) = decide (d = 0) := by
    rw [hd', show (1 : BitVec 64).toNat = 1 from rfl]; exact decide_eq_decide.mpr (by omega_arith)
  refine WP.mono (WP.keep [.rax, .rdx, .r11, .r15] (Q := fun t => t.mem = ((s₇.mem.writeW (off B (8 * kFlag))
      (mask (if decide (d = 0) then s4.2 else decide (s4.1 * Spec.Rsa.powMod b d c % c = 1) ||
        decide (s4.1 * Spec.Rsa.powMod b d c % c = c - 1)))).writeW (off B (8 * kV)) (V <<< 4)).writeW
        (off B (8 * kBits)) (BitVec.ofNat 64 (n - 1)) ∧ t.zf = some (decide (n - 1 = 0))) (by
    xrun [State.ea, hdr, hg₇.rdi, hdrOff, hl s₇ hg₇.scr kV (by decide), hl s₇ hg₇.scr kG (by decide),
      hl s₇ hg₇.scr kFlag (by decide), hl s₇ hg₇.scr kBits (by decide), hst s₇ hg₇.scr kV (by decide),
      hst s₇ hg₇.scr kFlag (by decide), hst s₇ hg₇.scr kBits (by decide), hV₇, hG₇, hP₇, hbp₇,
      fun X => (hdrStore_hdr s₇.mem B X (show kFlag < 32 by decide) (show kV < 32 by decide) (by decide)).trans hV₇,
      fun X Y => (hdrStore_hdr _ B Y (show kV < 32 by decide) (show kBits < 32 by decide) (by decide)).trans
        ((hdrStore_hdr s₇.mem B X (show kFlag < 32 by decide) (show kBits < 32 by decide) (by decide)).trans hB₇),
      ofNat64_pred hn1 hn', ofNat64_beq_zero (show n - 1 < 2 ^ 64 by omega_arith), hz, mask_def', win_flag]
    done) rfl) fun t ⟨⟨hm, hzf⟩, k⟩ => ?_
  obtain hft : Frm B (winRanges w) s₁.mem t.mem := by
    refine (hf17.mono (midRanges_sub w)).trans ?_
    rw [hm]
    refine ((Frm.of_outside (writeW_outside _ B _ (d := 8 * kFlag) (by unfold kFlag kPlen sFn; omega_arith))
      (by simp [winRanges])).trans (Frm.of_outside (writeW_outside _ B _ (d := 8 * kV) (by unfold kV kT0 sFn; omega_arith))
      (by simp [winRanges]))).trans (Frm.of_outside (writeW_outside _ B _ (d := 8 * kBits)
        (by unfold kBits kT2 sFn; omega_arith)) (by simp [winRanges]))
  obtain hgt : Good t B Z w mi := ⟨hg₇.scr.congr k.2.2, (k.gpr (by decide)).trans hg₇.rdi,
    Hdr.of_frm hg₁.hdr hft (by simp only [winRanges]; rng_disj)⟩
  obtain hw1 : (wWin c b d (y, P)).1 = s4.1 * Spec.Rsa.powMod b d c % c := by simp only [wWin, hs4]
  obtain hw2 : (wWin c b d (y, P)).2 = (if decide (d = 0) then s4.2 else
      decide (s4.1 * Spec.Rsa.powMod b d c % c = 1) || decide (s4.1 * Spec.Rsa.powMod b d c % c = c - 1)) := by
    simp only [wWin, hs4, decide_eq_true_eq]
  refine ⟨hc₁.of_win hd hft hgt.scr hgt.rdi, hT₁.of_low hft (winRanges_low w) (by omega_arith), ?_, ?_, ?_, ?_, hzf,
    (hf₁.mono fun r hr => by
      simp only [sqRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [winRanges, List.mem_cons, List.not_mem_nil, or_false]
      rcases hr with rfl | rfl | rfl | rfl <;> simp).trans hft,
    ((((((k₁.trans k₂).trans k₃).trans k₄).trans k₅).trans k₆).trans k₇).trans k |>.mono (by decide)⟩
  · rw [hm, hdrStore_wv _ _ _ (by decide) (by decide) (by omega_arith), hdrStore_wv _ _ _ (by decide) (by decide) (by omega_arith),
      hdrStore_wv _ _ _ (by decide) (by decide) (by omega_arith), hm₇, hY₆, hY₄, hw1]
  · rw [hm, hdrStore_hdr _ _ _ (by decide) (by decide) (by decide), hdrStore_hdr _ _ _ (by decide) (by decide) (by decide),
      word_writeW_self, hw2]
  · rw [hm, hdrStore_hdr _ _ _ (by decide) (by decide) (by decide), word_writeW_self]
  · rw [hm, word_writeW_self]

end VG.Proof.RsaKeyGen.X86_64
