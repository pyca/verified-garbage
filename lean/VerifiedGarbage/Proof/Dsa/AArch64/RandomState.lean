module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Dsa.AArch64.Random
public import VerifiedGarbage.Proof.Bignum.AArch64.PubSetup
public import VerifiedGarbage.Proof.Dsa.AArch64.RandomDrawControl
public import VerifiedGarbage.Proof.Dsa.DomainShape
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.Bignum.AArch64.Run
import VerifiedGarbage.Proof.Dsa.AArch64.Run
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.PlainSimp


/-! Correctness of the sampler's fixed public-byte mask selection. -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Proof.Bignum.AArch64

def randomMaskValue (n : Nat) : BitVec 64 :=
  if n < 2 then 1 else if n < 4 then 3 else if n < 8 then 7 else
  if n < 16 then 15 else if n < 32 then 31 else if n < 64 then 63 else
  if n < 128 then 127 else 255

theorem random_sub_carry (a b : BitVec 64) :
    decide (2 ^ 64 ≤ a.toNat + (~~~b).toNat + 1) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.toNat_not]
  have ha := a.isLt
  have hb := b.isLt
  omega_using []

theorem random_mask_ok (s : State) :
    WP isa Impl.Dsa.AArch64.Random.mask s fun t =>
      t.gpr .x8 = randomMaskValue (s.gpr .x0).toNat ∧ t.mem = s.mem ∧
      Keep [.x3, .x4, .x8] s t := by
  refine WP.mono (WP.keep [.x3, .x4, .x8] (Q := fun t =>
    t.gpr .x8 = randomMaskValue (s.gpr .x0).toNat ∧ t.mem = s.mem) ?_ rfl rfl rfl)
    fun _ ⟨h, hk⟩ => ⟨h.1, h.2, hk⟩
  unfold Impl.Dsa.AArch64.Random.mask Impl.Dsa.AArch64.Random.maskCode
    Impl.Dsa.AArch64.Random.maskStep
  brun [random_sub_carry, Bool.toNat_true, decide_eq_true_eq]
  change (if 2 ≤ (s.gpr .x0).toNat then
    if 4 ≤ (s.gpr .x0).toNat then
    if 8 ≤ (s.gpr .x0).toNat then
    if 16 ≤ (s.gpr .x0).toNat then
    if 32 ≤ (s.gpr .x0).toNat then
    if 64 ≤ (s.gpr .x0).toNat then
    if 128 ≤ (s.gpr .x0).toNat then 255 else 127
    else 63 else 31 else 15 else 7 else 3 else 1) = _
  simp only [← Nat.not_lt, ite_not, randomMaskValue]

/-- The selected mask keeps exactly the significant bits of a nonzero byte. -/
theorem randomMaskValue_eq (n : Nat) (hpos : 0 < n) (hbound : n < 256) :
    randomMaskValue n = BitVec.ofNat 64 (2 ^ (n.log2 + 1) - 1) := by
  unfold randomMaskValue
  split
  · have hlog : n.log2 = 0 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_using [hpos], by omega_arith⟩
    rw [hlog]
    rfl
  ·
    split
    · have hlog : n.log2 = 1 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_arith, by omega_arith⟩
      rw [hlog]
      rfl
    ·
      split
      · have hlog : n.log2 = 2 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_arith, by omega_arith⟩
        rw [hlog]
        rfl
      ·
        split
        · have hlog : n.log2 = 3 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_arith, by omega_arith⟩
          rw [hlog]
          rfl
        ·
          split
          · have hlog : n.log2 = 4 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_arith, by omega_arith⟩
            rw [hlog]
            rfl
          ·
            split
            · have hlog : n.log2 = 5 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_arith, by omega_arith⟩
              rw [hlog]
              rfl
            ·
              split
              · have hlog : n.log2 = 6 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_arith, by omega_arith⟩
                rw [hlog]
                rfl
              ·
                have hlog : n.log2 = 7 := (Nat.log2_eq_iff (by omega_using [hpos])).mpr ⟨by omega_arith, by omega_using [hbound]⟩
                rw [hlog]
                rfl

end VG.Proof.Dsa.AArch64

end

/-! The sampler state retained across rejected draws. -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64

structure RandomContext where
  B : Addr
  initialMem : Mem
  R : Addr
  Q : Addr
  qBytes : List Byte
  rand : List Byte
  qlen : qBytes.length ≤ 32
  randBound : rand.length < 2 ^ 64
  positive : 0 < (VG.Proof.Dsa.significant qBytes).1

def randomWriteRanges : List (Nat × Nat) := [(144, 8), (160, 72)]

structure RandomReady (C : RandomContext) (used draws : Nat) (s : State) : Prop where
  scr : Scr s C.B Random.frameBytes
  sp : s.sp = C.B
  rand : word s.mem C.B Random.oRand = C.R
  randLen : word s.mem C.B Random.oRandLen = BitVec.ofNat 64 C.rand.length
  usedWord : word s.mem C.B Random.oUsed = BitVec.ofNat 64 used
  width : word s.mem C.B Random.oWidth = BitVec.ofNat 64 (VG.Proof.Dsa.significant C.qBytes).1
  qLen : word s.mem C.B Random.oQLen = BitVec.ofNat 64 C.qBytes.length
  mask : word s.mem C.B Random.oMask = randomMaskValue (VG.Proof.Dsa.significant C.qBytes).2.toNat
  q : word s.mem C.B Random.oQ = C.Q + BitVec.ofNat 64
    (C.qBytes.length - (VG.Proof.Dsa.significant C.qBytes).1)
  draws : word s.mem C.B Random.oDraws = BitVec.ofNat 64 draws
  randSrc : Src s C.B Random.frameBytes C.R C.rand
  qSrc : Src s C.B Random.frameBytes C.Q C.qBytes
  usedBound : used ≤ C.rand.length
  frame : Frm C.B randomWriteRanges C.initialMem s.mem
  padding : ∀ i < C.qBytes.length - (VG.Proof.Dsa.significant C.qBytes).1,
    s.mem (off C.B (200 + i)) = 0

theorem RandomReady.congr {C : RandomContext} {used draws : Nat} {s t : State} {rs : List Reg}
    (h : RandomReady C used draws s) (hm : t.mem = s.mem) (hk : Keep rs s t) :
    RandomReady C used draws t := by
  have hf : InScr C.B Random.frameBytes s.mem t.mem := by rw [hm]; exact InScr.refl _ _ _
  exact ⟨h.scr.congr hk.wr, hk.sp.trans h.sp,
    by rw [hm]; exact h.rand, by rw [hm]; exact h.randLen,
    by rw [hm]; exact h.usedWord, by rw [hm]; exact h.width,
    by rw [hm]; exact h.qLen, by rw [hm]; exact h.mask,
    by rw [hm]; exact h.q, by rw [hm]; exact h.draws,
    h.randSrc.congrK hf hk, h.qSrc.congrK hf hk, h.usedBound, by rw [hm]; exact h.frame, by rw [hm]; exact h.padding⟩

/-- Reconstruct the persistent state from the exact memory effects of a draw. -/
theorem RandomReady.after_draw {C : RandomContext} {used draws : Nat} {s t : State} {rs : List Reg} {m : Mem}
    (h : RandomReady C used draws s) (accept : Bool)
    (hfull : used + (VG.Proof.Dsa.significant C.qBytes).1 ≤ C.rand.length)
    (hcopy : Outside C.B (200 + C.qBytes.length - (VG.Proof.Dsa.significant C.qBytes).1)
      (VG.Proof.Dsa.significant C.qBytes).1 s.mem m)
    (hm : t.mem = randomDrawFinishMem
      (m.writeW (off C.B Random.oUsed) (BitVec.ofNat 64 (used + (VG.Proof.Dsa.significant C.qBytes).1)))
      C.B accept draws)
    (hk : Keep rs s t) :
    RandomReady C (used + (VG.Proof.Dsa.significant C.qBytes).1)
      (if accept then draws else draws - 1) t := by
  have hnfit := VG.Proof.Dsa.significant_fits C.qBytes
  have hcopyCoarse : Outside C.B 200 32 s.mem m := hcopy.mono (by omega_using [hnfit]) (by have := C.qlen; omega_using [hnfit, this])
  let m' := m.writeW (off C.B Random.oUsed) (BitVec.ofNat 64 (used + (VG.Proof.Dsa.significant C.qBytes).1))
  have hused : Outside C.B Random.oUsed 8 m m' := writeW_outside _ _ _ (by decide)
  have hfinish := random_drawFinish_outside m' C.B accept draws
  have hf : InScr C.B Random.frameBytes s.mem t.mem := by
    rw [hm]
    exact ((InScr.of_outside hcopyCoarse (by decide)).trans
      (InScr.of_outside hused (by decide))).trans (InScr.of_outside hfinish (by decide))
  have hw (d : Nat) (hd : d + 8 ≤ 200)
      (hu : d + 8 ≤ 144 ∨ 152 ≤ d) (hdraw : d + 8 ≤ 160 ∨ 168 ≤ d)
      (hstatus : d + 8 ≤ 192 ∨ 200 ≤ d) : word t.mem C.B d = word s.mem C.B d := by
    rw [hm, random_drawFinish_word _ _ _ _ d (by omega_using [hd]) hdraw hstatus,
      hused.word hu (by omega_using [hd]), hcopyCoarse.word (Or.inl hd) (by omega_using [hd])]
  refine ⟨h.scr.congr hk.wr, hk.sp.trans h.sp,
    (hw _ (by decide) (by decide) (by decide) (by decide)).trans h.rand,
    (hw _ (by decide) (by decide) (by decide) (by decide)).trans h.randLen, ?_,
    (hw _ (by decide) (by decide) (by decide) (by decide)).trans h.width,
    (hw _ (by decide) (by decide) (by decide) (by decide)).trans h.qLen,
    (hw _ (by decide) (by decide) (by decide) (by decide)).trans h.mask,
    (hw _ (by decide) (by decide) (by decide) (by decide)).trans h.q, ?_,
    h.randSrc.congrK hf hk, h.qSrc.congrK hf hk, hfull, ?_, ?_⟩
  · rw [hm, random_drawFinish_word _ _ _ _ _ (by decide) (by decide) (by decide), word_writeW_self]
  · rw [hm, random_drawFinish_draws]
    cases accept with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [hused.word (by decide) (by decide), hcopyCoarse.word (by decide) (by decide)]
      exact h.draws
  · rw [hm]
    exact ((h.frame.trans (Frm.of_outside (hcopyCoarse.mono (by decide) (by decide))
      (show (160, 72) ∈ randomWriteRanges by decide))).trans
      (Frm.of_outside hused (show (144, 8) ∈ randomWriteRanges by decide))).trans
      (Frm.of_outside (hfinish.mono (by decide) (by decide)) (show (160, 72) ∈ randomWriteRanges by decide))
  · intro i hi
    have ho : ofs C.B (off C.B (200 + i)) = 200 + i := by
      have he : off C.B (200 + i) + BitVec.ofNat 64 0 = off C.B (200 + i) := BitVec.add_zero _
      simpa only [he, Nat.add_zero] using ofs_off C.B (d := 200 + i) (i := 0) (by have := C.qlen; omega_using [hi, this])
    rw [hm, hfinish _ (by rw [ho]; right; omega_using []),
      hused _ (by rw [ho]; right; unfold Random.oUsed; omega_using []),
      hcopy _ (by rw [ho]; left; omega_using [hi])]
    exact h.padding i hi

theorem RandomReady.after_status {C : RandomContext} {used draws : Nat} {s t : State} {rs : List Reg} {status : BitVec 64}
    (h : RandomReady C used draws s)
    (hm : t.mem = s.mem.writeW (off C.B Random.oStatus) status) (hk : Keep rs s t) :
    RandomReady C used draws t := by
  have hf : Outside C.B Random.oStatus 8 s.mem t.mem := by
    rw [hm]; exact writeW_outside _ _ _ (by decide)
  have hi := InScr.of_outside hf (show Random.oStatus + 8 ≤ Random.frameBytes by decide)
  have hw (d : Nat) (hd : d + 8 ≤ 192) : word t.mem C.B d = word s.mem C.B d :=
    hf.word (Or.inl hd) (by omega_using [hd])
  refine ⟨h.scr.congr hk.wr, hk.sp.trans h.sp,
    (hw _ (by decide)).trans h.rand, (hw _ (by decide)).trans h.randLen,
    (hw _ (by decide)).trans h.usedWord, (hw _ (by decide)).trans h.width,
    (hw _ (by decide)).trans h.qLen, (hw _ (by decide)).trans h.mask,
    (hw _ (by decide)).trans h.q, (hw _ (by decide)).trans h.draws,
    h.randSrc.congrK hi hk, h.qSrc.congrK hi hk, h.usedBound,
    h.frame.trans (Frm.of_outside (hf.mono (by decide) (by decide))
      (show (160, 72) ∈ randomWriteRanges by decide)), ?_⟩
  intro i hi'
  have ho : ofs C.B (off C.B (200 + i)) = 200 + i := by
    have he : off C.B (200 + i) + BitVec.ofNat 64 0 = off C.B (200 + i) := BitVec.add_zero _
    simpa only [he, Nat.add_zero] using ofs_off C.B (d := 200 + i) (i := 0) (by have := C.qlen; omega_using [hi', this])
  rw [hf _ (by rw [ho]; right; unfold Random.oStatus; omega_using [])]
  exact h.padding i hi'

end VG.Proof.Dsa.AArch64
