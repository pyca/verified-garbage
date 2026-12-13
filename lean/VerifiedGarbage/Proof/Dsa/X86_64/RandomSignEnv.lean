module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Dsa.X86_64.Random
public import VerifiedGarbage.Impl.Dsa.X86_64.RandomSign
public import VerifiedGarbage.Proof.Bignum.Words
public import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.Dsa.DomainShape
public import VerifiedGarbage.Proof.Dsa.RandomSignRemaining
public import VerifiedGarbage.Proof.Dsa.X86_64.RandomSignFrame
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
import VerifiedGarbage.Proof.Bignum.X86_64.PubCode
import VerifiedGarbage.Proof.Dsa.RandomEncoding
import VerifiedGarbage.Proof.Dsa.X86_64.RandomFrame
import VerifiedGarbage.Proof.Dsa.X86_64.RandomMemory
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.RegionsSub


/-! Correctness of the sampler's fixed public-byte mask selection. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.MlKem.X86_64

def randomMaskValue (n : Nat) : BitVec 64 :=
  if n < 2 then 1 else if n < 4 then 3 else if n < 8 then 7 else
  if n < 16 then 15 else if n < 32 then 31 else if n < 64 then 63 else
  if n < 128 then 127 else 255

private theorem setReg_same (s : State) (r : Reg) : s.setReg r (s.gpr r) = s := by
  have h : (fun r' => if r' = r then s.gpr r else s.gpr r') = s.gpr := by
    funext r'
    split
    next he => rw [he]
    next _ => rfl
  simp only [State.setReg, h]

private theorem cmov_b_select (s : State) (d r : Reg) :
    execCmov .b d (.reg r) s = s.cf.map (fun b =>
      s.setReg d (if b then s.gpr r else s.gpr d)) := by
  cases hc : s.cf with
  | none => simp [execCmov, readSrc, eval, hc]
  | some b => cases b <;> simp [execCmov, readSrc, eval, hc, setReg_same]

theorem random_mask_ok (s : State) :
    WP isa Impl.Dsa.X86_64.Random.mask s fun t =>
      t.gpr .r8 = randomMaskValue (s.gpr .rax).toNat ∧ t.mem = s.mem ∧
      Keep [.rax, .rcx, .r8] s t := by
  refine WP.mono (WP.keep [.rax, .rcx, .r8] (Q := fun t =>
    t.gpr .r8 = randomMaskValue (s.gpr .rax).toNat ∧ t.mem = s.mem) ?_ rfl)
    fun _ ⟨h, hk⟩ => ⟨h.1, h.2, hk⟩
  unfold Impl.Dsa.X86_64.Random.mask Impl.Dsa.X86_64.Random.maskCode
    Impl.Dsa.X86_64.Random.maskStep
  xrun [List.append_assoc, List.cons_append, List.nil_append, randomMaskValue, BitVec.ult, cmov_b_select, decide_eq_true_eq]
  rfl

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

end VG.Proof.Dsa.X86_64

end

/-! ### `Dsa.X86_64.RandomDrawControl`, which this module and modules that import it used -/

section

/-! Public tape bounds and status writes for a scalar draw. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

private theorem sub_nat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [h]

theorem random_drawHead_ok {s : State} {B : Addr} {len used width : Nat}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B)
    (hl : word s.mem B Random.oRandLen = BitVec.ofNat 64 len)
    (hu : word s.mem B Random.oUsed = BitVec.ofNat 64 used)
    (hw : word s.mem B Random.oWidth = BitVec.ofNat 64 width)
    (hused : used ≤ len) (hlen : len < 2 ^ 64) (hwidth : width < 2 ^ 64) :
    WP isa (.block [.mov .rax (.mem (Random.sp Random.oRandLen)),
      .alu .sub .rax (.mem (Random.sp Random.oUsed)),
      .alu .cmp .rax (.mem (Random.sp Random.oWidth))]) s fun t =>
      t.cf = some (decide (len - used < width)) ∧ t.mem = s.mem ∧ Keep [.rax] s t := by
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
      t.cf = some (decide (len - used < width)) ∧ t.mem = s.mem) ?_ rfl)
    fun _ ⟨⟨hc, hm⟩, hk⟩ => ⟨hc, hm, hk⟩
  xrun [random_ea_sp, hsp, hs.ld (d := Random.oRandLen) (by decide),
    hs.ld (d := Random.oUsed) (by decide), hs.ld (d := Random.oWidth) (by decide),
    hl, hu, hw, sub_nat hused, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show len - used < 2 ^ 64 by omega_using [hlen]), Nat.mod_eq_of_lt hwidth]

theorem random_status_ok {s : State} {B : Addr} (v : BitVec 32)
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B) :
    WP isa (.block [.mov .rax (.imm v), .store (Random.sp Random.oStatus) .rax]) s fun t =>
      t.gpr .rax = v.signExtend 64 ∧
      t.mem = s.mem.writeW (off B Random.oStatus) (v.signExtend 64) ∧ Keep [.rax] s t := by
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
      t.gpr .rax = v.signExtend 64 ∧
      t.mem = s.mem.writeW (off B Random.oStatus) (v.signExtend 64)) ?_ rfl)
    fun _ ⟨⟨ha, hm⟩, hk⟩ => ⟨ha, hm, hk⟩
  xrun [random_ea_sp, hsp, hs.st (d := Random.oStatus) (by decide)]

theorem random_draw_short_ok {s : State} {B : Addr} {len used width : Nat}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B)
    (hl : word s.mem B Random.oRandLen = BitVec.ofNat 64 len)
    (hu : word s.mem B Random.oUsed = BitVec.ofNat 64 used)
    (hw : word s.mem B Random.oWidth = BitVec.ofNat 64 width)
    (hused : used ≤ len) (hlen : len < 2 ^ 64) (hwidth : width < 2 ^ 64)
    (hshort : len - used < width) :
    WP isa Random.draw s fun t =>
      t.gpr .rax = 2 ∧ t.mem = s.mem.writeW (off B Random.oStatus) (2 : BitVec 64) ∧
      Keep [.rax] s t := by
  unfold Random.draw
  refine WP.seq (WP.mono (random_drawHead_ok hs hsp hl hu hw hused hlen hwidth)
    fun u ⟨huc, hum, hku⟩ => ?_)
  refine WP.ite true (by simp only [eval, huc, hshort, decide_true]) (fun _ => ?_)
    (fun h => Bool.noConfusion h)
  refine WP.mono (random_status_ok 2 (hs.congr hku.2.2) ((hku.gpr (by decide)).trans hsp))
    fun t ⟨hta, htm, hkt⟩ => ?_
  exact ⟨hta, by rw [htm, hum]; rfl, (hku.trans hkt).mono (by decide)⟩

theorem random_used_ok {s : State} {B : Addr} {used width : Nat}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B)
    (hu : word s.mem B Random.oUsed = BitVec.ofNat 64 used)
    (hw : word s.mem B Random.oWidth = BitVec.ofNat 64 width) :
    WP isa (.block [.mov .rax (.mem (Random.sp Random.oUsed)),
      .alu .add .rax (.mem (Random.sp Random.oWidth)), .store (Random.sp Random.oUsed) .rax]) s fun t =>
      t.mem = s.mem.writeW (off B Random.oUsed) (BitVec.ofNat 64 (used + width)) ∧
      Keep [.rax] s t := by
  refine WP.keep [.rax] (Q := fun t =>
    t.mem = s.mem.writeW (off B Random.oUsed) (BitVec.ofNat 64 (used + width))) ?_ rfl
  xrun [random_ea_sp, hsp, hs.ld (d := Random.oUsed) (by decide),
    hs.ld (d := Random.oWidth) (by decide), hs.st (d := Random.oUsed) (by decide),
    hu, hw, BitVec.ofNat_add]

def randomDrawFinishMem (m : Mem) (B : Addr) (accept : Bool) (draws : Nat) : Mem :=
  if accept then m.writeW (off B Random.oStatus) (1 : BitVec 64)
  else
    let m' := m.writeW (off B Random.oDraws) (BitVec.ofNat 64 (draws - 1))
    if draws = 1 then m'.writeW (off B Random.oStatus) (0 : BitVec 64) else m'

theorem random_decrement_ok {s : State} {B : Addr} {draws : Nat}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B)
    (hd : word s.mem B Random.oDraws = BitVec.ofNat 64 draws)
    (hpos : 0 < draws) (hbound : draws < 2 ^ 64) :
    WP isa (.block [.mov .rax (.mem (Random.sp Random.oDraws)), .alu .sub .rax (.imm 1),
      .store (Random.sp Random.oDraws) .rax]) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (draws - 1) ∧ t.zf = some (decide (draws = 1)) ∧
      t.mem = s.mem.writeW (off B Random.oDraws) (BitVec.ofNat 64 (draws - 1)) ∧ Keep [.rax] s t := by
  have hz : (BitVec.ofNat 64 (draws - 1) == 0) = decide (draws = 1) := by
    rw [ofNat64_beq_zero (by omega_using [hbound])]
    exact decide_eq_decide.mpr (by omega_using [hpos])
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
      t.gpr .rax = BitVec.ofNat 64 (draws - 1) ∧ t.zf = some (decide (draws = 1)) ∧
      t.mem = s.mem.writeW (off B Random.oDraws) (BitVec.ofNat 64 (draws - 1))) ?_ rfl)
    fun _ ⟨⟨ha, hz, hm⟩, hk⟩ => ⟨ha, hz, hm, hk⟩
  xrun [random_ea_sp, hsp, hs.ld (d := Random.oDraws) (by decide),
    hs.st (d := Random.oDraws) (by decide), hd, ofNat64_pred hpos hbound, hz]

/-- Rejection consumes one unit of fuel; only exhausting it changes status. -/
theorem random_drawFinish_ok {s : State} {B : Addr} {draws : Nat} {accept : Bool}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B)
    (hd : word s.mem B Random.oDraws = BitVec.ofNat 64 draws)
    (hz : s.zf = some (!accept)) (hpos : 0 < draws) (hbound : draws < 2 ^ 64) :
    WP isa Random.drawFinish s fun t =>
      t.mem = randomDrawFinishMem s.mem B accept draws ∧ Keep [.rax] s t := by
  unfold Random.drawFinish
  cases accept with
  | true =>
    refine WP.ite true (by simp only [eval, hz, Bool.not_true, Option.map_some, Bool.not_false])
      (fun _ => ?_) (fun h => Bool.noConfusion h)
    exact WP.mono (random_status_ok 1 hs hsp) fun _ ⟨_, hm, hk⟩ => ⟨hm, hk⟩
  | false =>
    refine WP.ite false (by simp only [eval, hz, Bool.not_false, Option.map_some, Bool.not_true])
      (fun h => Bool.noConfusion h) (fun _ => ?_)
    refine WP.seq (WP.mono (random_decrement_ok hs hsp hd hpos hbound)
      fun u ⟨hua, huz, hum, hku⟩ => ?_)
    have hus := hs.congr hku.2.2
    have husp := (hku.gpr (by decide)).trans hsp
    by_cases hd1 : draws = 1
    · refine WP.ite true (by simp only [eval, huz, hd1, decide_true]) (fun _ => ?_)
        (fun h => Bool.noConfusion h)
      have hua0 : u.gpr .rax = 0 := by rw [hua, hd1]; rfl
      refine WP.mono (WP.keep [] (Q := fun t =>
        t.mem = u.mem.writeW (off B Random.oStatus) (0 : BitVec 64))
        (by xrun [random_ea_sp, husp, hus.st (d := Random.oStatus) (by decide), hua0]) rfl)
        fun t ⟨htm, hkt⟩ => ?_
      exact ⟨by rw [htm, hum]; simp only [randomDrawFinishMem, Bool.false_eq_true,
        ite_false, hd1, ite_true], (hku.trans hkt).mono (by decide)⟩
    · refine WP.ite false (by simp only [eval, huz, hd1, decide_false])
        (fun h => Bool.noConfusion h) (fun _ => WP.block_nil ?_)
      exact ⟨by rw [hum]; simp only [randomDrawFinishMem, Bool.false_eq_true,
        ite_false, hd1], hku⟩

theorem random_drawFinish_outside (m : Mem) (B : Addr) (accept : Bool) (draws : Nat) :
    Outside B 160 40 m (randomDrawFinishMem m B accept draws) := by
  cases accept with
  | true => exact (writeW_outside _ B _ (by decide)).mono (by decide) (by decide)
  | false =>
    unfold randomDrawFinishMem
    simp only [Bool.false_eq_true, ite_false]
    split
    · exact ((writeW_outside _ B _ (by decide)).mono (by decide) (by decide)).trans
        ((writeW_outside _ B _ (by decide)).mono (by decide) (by decide))
    · exact (writeW_outside _ B _ (by decide)).mono (by decide) (by decide)

theorem random_drawFinish_status (m : Mem) (B : Addr) (accept : Bool) (draws : Nat) :
    word (randomDrawFinishMem m B accept draws) B Random.oStatus =
      if accept then 1 else if draws = 1 then 0 else word m B Random.oStatus := by
  cases accept with
  | true => exact word_writeW_self _ _ _ _
  | false =>
    simp only [randomDrawFinishMem, Bool.false_eq_true, ite_false]
    split
    · exact word_writeW_self _ _ _ _
    · exact (writeW_outside _ B _ (by decide)).word (by decide) (by decide)

theorem random_drawFinish_draws (m : Mem) (B : Addr) (accept : Bool) (draws : Nat) :
    word (randomDrawFinishMem m B accept draws) B Random.oDraws =
      if accept then word m B Random.oDraws else BitVec.ofNat 64 (draws - 1) := by
  cases accept with
  | true => exact (writeW_outside _ B _ (by decide)).word (by decide) (by decide)
  | false =>
    simp only [randomDrawFinishMem, Bool.false_eq_true, ite_false]
    split
    · rw [(writeW_outside _ B _ (by decide)).word (by decide) (by decide), word_writeW_self]
    · exact word_writeW_self _ _ _ _

theorem random_drawFinish_word (m : Mem) (B : Addr) (accept : Bool) (draws d : Nat)
    (hd : d + 8 ≤ 2 ^ 64)
    (hd1 : d + 8 ≤ 160 ∨ 168 ≤ d) (hd2 : d + 8 ≤ 192 ∨ 200 ≤ d) :
    word (randomDrawFinishMem m B accept draws) B d = word m B d := by
  cases accept with
  | true => exact (writeW_outside _ B _ (by decide)).word hd2 hd
  | false =>
    simp only [randomDrawFinishMem, Bool.false_eq_true, ite_false]
    split
    · exact ((writeW_outside _ B (d := Random.oStatus) (0 : BitVec 64) (by decide)).word hd2 hd).trans
        ((writeW_outside _ B (d := Random.oDraws) (BitVec.ofNat 64 (draws - 1)) (by decide)).word hd1 hd)
    · exact (writeW_outside _ B _ (by decide)).word hd1 hd

end VG.Proof.Dsa.X86_64

end

end

/-! The sampler state retained across rejected draws. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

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
  sp : s.gpr .rsp = C.B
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

theorem RandomReady.congr {C : RandomContext} {used draws : Nat} {s t : State}
    (h : RandomReady C used draws s) (hm : t.mem = s.mem) (hk : Keep [.rax] s t) :
    RandomReady C used draws t := by
  have hf : InScr C.B Random.frameBytes s.mem t.mem := by rw [hm]; exact InScr.refl _ _ _
  exact ⟨h.scr.congr hk.2.2, (hk.gpr (by decide)).trans h.sp,
    by rw [hm]; exact h.rand, by rw [hm]; exact h.randLen,
    by rw [hm]; exact h.usedWord, by rw [hm]; exact h.width,
    by rw [hm]; exact h.qLen, by rw [hm]; exact h.mask,
    by rw [hm]; exact h.q, by rw [hm]; exact h.draws,
    h.randSrc.congrK hf hk, h.qSrc.congrK hf hk, h.usedBound, by rw [hm]; exact h.frame, by rw [hm]; exact h.padding⟩

/-- Reconstruct the persistent state from the exact memory effects of a draw. -/
theorem RandomReady.after_draw {C : RandomContext} {used draws : Nat} {s t : State} {m : Mem}
    (h : RandomReady C used draws s) (accept : Bool)
    (hfull : used + (VG.Proof.Dsa.significant C.qBytes).1 ≤ C.rand.length)
    (hcopy : Outside C.B (200 + C.qBytes.length - (VG.Proof.Dsa.significant C.qBytes).1)
      (VG.Proof.Dsa.significant C.qBytes).1 s.mem m)
    (hm : t.mem = randomDrawFinishMem
      (m.writeW (off C.B Random.oUsed) (BitVec.ofNat 64 (used + (VG.Proof.Dsa.significant C.qBytes).1)))
      C.B accept draws)
    (hk : Keep [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] s t) :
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
  refine ⟨h.scr.congr hk.2.2, (hk.gpr (by decide)).trans h.sp,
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

theorem RandomReady.after_status {C : RandomContext} {used draws : Nat} {s t : State} {status : BitVec 64}
    (h : RandomReady C used draws s)
    (hm : t.mem = s.mem.writeW (off C.B Random.oStatus) status) (hk : Keep [.rax] s t) :
    RandomReady C used draws t := by
  have hf : Outside C.B Random.oStatus 8 s.mem t.mem := by
    rw [hm]; exact writeW_outside _ _ _ (by decide)
  have hi := InScr.of_outside hf (show Random.oStatus + 8 ≤ Random.frameBytes by decide)
  have hw (d : Nat) (hd : d + 8 ≤ 192) : word t.mem C.B d = word s.mem C.B d :=
    hf.word (Or.inl hd) (by omega_using [hd])
  refine ⟨h.scr.congr hk.2.2, (hk.gpr (by decide)).trans h.sp,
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

end VG.Proof.Dsa.X86_64

end

/-! ### `Dsa.X86_64.RandomSignSaved`, which this module and modules that import it used -/

section

/-! ### `Dsa.X86_64.RandomSignEntry`, which this module and modules that import it used -/

section

/-! ### `Dsa.X86_64.RandomSlots`, which this module and modules that import it used -/

section

/-! Exact memory effects of copying stack argument slots. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

def randomSlotsMem (B : Addr) (m : Mem) : List (Nat × Nat) → Mem
  | [] => m
  | (src, dst) :: rest => randomSlotsMem B (m.writeW (off B dst) (word m B src)) rest

theorem random_copySlot_ok {s : State} {B : Addr} (src dst : Nat)
    (hsp : s.gpr .rsp = B)
    (hr : InRegions (s.rd ++ s.wr) (off B src) 8) (hw : InRegions s.wr (off B dst) 8) :
    WP isa (.block (Random.copySlot src dst)) s fun t =>
      t.mem = s.mem.writeW (off B dst) (word s.mem B src) ∧ Keep [.rax] s t := by
  refine WP.keep [.rax] (Q := fun t => t.mem = s.mem.writeW (off B dst) (word s.mem B src)) ?_ rfl
  unfold Random.copySlot
  xrun [random_ea_sp, hsp, hr, hw]

theorem random_copySlots_ok {s : State} {B : Addr} (slots : List (Nat × Nat))
    (hsp : s.gpr .rsp = B)
    (hr : ∀ p ∈ slots, InRegions (s.rd ++ s.wr) (off B p.1) 8)
    (hw : ∀ p ∈ slots, InRegions s.wr (off B p.2) 8) :
    WP isa (.block (slots.flatMap (fun p => Random.copySlot p.1 p.2))) s fun t =>
      t.mem = randomSlotsMem B s.mem slots ∧ Keep [.rax] s t := by
  induction slots generalizing s with
  | nil => exact WP.block_nil ⟨rfl, Keep.refl _ _⟩
  | cons p rest ih =>
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (random_copySlot_ok p.1 p.2 hsp (hr p (by simp)) (hw p (by simp)))
      fun u ⟨hum, hku⟩ => ?_
    refine WP.mono (ih ((hku.gpr (by decide)).trans hsp)
      (fun q hq => by rw [hku.2.1, hku.2.2]; exact hr q (List.mem_cons_of_mem _ hq))
      (fun q hq => by rw [hku.2.2]; exact hw q (List.mem_cons_of_mem _ hq)))
      fun t ⟨htm, hkt⟩ => ⟨by rw [htm, hum]; rfl, (hku.trans hkt).mono (by decide)⟩

theorem random_slots_outside (B : Addr) (m : Mem) (slots : List (Nat × Nat)) (o n : Nat)
    (hslots : ∀ p ∈ slots, o ≤ p.2 ∧ p.2 + 8 ≤ o + n ∧ p.2 + 8 ≤ 2 ^ 64) :
    Outside B o n m (randomSlotsMem B m slots) := by
  induction slots generalizing m with
  | nil => exact Outside.refl _ _ _ _
  | cons p rest ih =>
    have hp := hslots p (by simp)
    exact ((writeW_outside _ B _ hp.2.2).mono hp.1 hp.2.1).trans
      (ih _ (fun q hq => hslots q (List.mem_cons_of_mem _ hq)))

theorem random_word_write_other (m : Mem) (B : Addr) (src dst : Nat) (v : BitVec 64)
    (hs : src + 8 ≤ 2 ^ 64) (hd : dst + 8 ≤ 2 ^ 64)
    (h : src + 8 ≤ dst ∨ dst + 8 ≤ src) :
    word (m.writeW (off B dst) v) B src = word m B src :=
  (writeW_outside m B v hd).word h hs

end VG.Proof.Dsa.X86_64

end

end

/-! Save the randomized signer's ABI arguments in its private stack frame. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.X86_64

def randomEntryHeaderMem (s : State) (B : Addr) : Mem :=
  ((((((((s.mem.writeW (off B Random.oOut) (s.gpr .rdi)).writeW
    (off B Random.oOutLen) (s.gpr .rsi)).writeW (off B Random.oUsedPtr) (s.gpr .rdx)).writeW
    (off B Random.oKey) (s.gpr .rcx)).writeW (off B Random.oKeyLen) (s.gpr .r8)).writeW
    (off B Random.oPLen) (s.gpr .r9)).writeW (off B Random.oQ) (s.gpr .rcx + s.gpr .r9)).writeW
    (off B Random.oUsed) (0 : BitVec 64)).writeW (off B Random.oAttempts) (8 : BitVec 64)

theorem random_entryHeader_ok {s : State} {B : Addr}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B) :
    WP isa (.block RandomSign.entryHeader) s fun t =>
      t.mem = randomEntryHeaderMem s B ∧ Keep [.rax, .rcx] s t := by
  refine WP.keep [.rax, .rcx] (Q := fun t => t.mem = randomEntryHeaderMem s B) ?_ rfl
  unfold RandomSign.entryHeader randomEntryHeaderMem
  xrun [random_ea_sp, hsp, hs.st (d := Random.oOut) (by decide),
    hs.st (d := Random.oOutLen) (by decide), hs.st (d := Random.oUsedPtr) (by decide),
    hs.st (d := Random.oKey) (by decide), hs.st (d := Random.oKeyLen) (by decide),
    hs.st (d := Random.oPLen) (by decide), hs.st (d := Random.oQ) (by decide),
    hs.st (d := Random.oUsed) (by decide), hs.st (d := Random.oAttempts) (by decide)]
  rfl

theorem random_entry_ok {s : State} {B : Addr}
    (hs : Scr s B Random.frameBytes) (hsp : s.gpr .rsp = B)
    (hr : ∀ p ∈ RandomSign.incomingSlots, InRegions (s.rd ++ s.wr) (off B p.1) 8) :
    WP isa (.block RandomSign.entry) s fun t =>
      t.mem = randomSlotsMem B (randomEntryHeaderMem s B) RandomSign.incomingSlots ∧
      Keep [.rax, .rcx] s t := by
  unfold RandomSign.entry
  rw [WP.block_append_iff]
  refine WP.mono (random_entryHeader_ok hs hsp) fun u ⟨hum, hku⟩ => ?_
  have hus := hs.congr hku.2.2
  refine WP.mono (random_copySlots_ok RandomSign.incomingSlots
    ((hku.gpr (by decide)).trans hsp)
    (fun p hp => by rw [hku.2.1, hku.2.2]; exact hr p hp)
    (fun p hp => hus.st (by
      simp only [RandomSign.incomingSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
    fun t ⟨htm, hkt⟩ => ⟨by rw [htm, hum], (hku.trans hkt).mono (by decide)⟩

private theorem extend_entry_frame {B : Addr} {m m' : Mem} {d : Nat} (v : BitVec 64)
    (h : Outside B 0 Random.frameBytes m m') (hd : d + 8 ≤ Random.frameBytes) :
    Outside B 0 Random.frameBytes m (m'.writeW (off B d) v) :=
  h.trans ((writeW_outside _ B _ (by unfold Random.frameBytes at hd; omega_using [hd])).mono (Nat.zero_le _) hd)

theorem random_entryHeader_outside (s : State) (B : Addr) :
    Outside B 0 Random.frameBytes s.mem (randomEntryHeaderMem s B) := by
  unfold randomEntryHeaderMem
  repeat' apply extend_entry_frame _ _ (by decide)
  exact Outside.refl _ _ _ _

theorem random_entry_outside (s : State) (B : Addr) :
    Outside B 0 Random.frameBytes s.mem
      (randomSlotsMem B (randomEntryHeaderMem s B) RandomSign.incomingSlots) :=
  (random_entryHeader_outside s B).trans (random_slots_outside _ _ _ _ _ (by
    intro p hp
    simp only [RandomSign.incomingSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))

end VG.Proof.Dsa.X86_64

end

end

/-! Values of the saved arguments and retry state after wrapper entry. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Dsa.X86_64

def randomEntryValues (s : State) (B : Addr) : List (Nat × BitVec 64) :=
  [(40, s.gpr .rdi), (48, s.gpr .rsi), (56, s.gpr .rdx), (64, s.gpr .rcx),
    (72, s.gpr .r8), (80, s.gpr .r9), (168, s.gpr .rcx + s.gpr .r9), (144, 0), (152, 8),
    (88, word s.mem B 256), (96, word s.mem B 264), (104, word s.mem B 272),
    (112, word s.mem B 280), (120, word s.mem B 288), (128, word s.mem B 296), (136, word s.mem B 304)]

theorem random_entry_values (s : State) (B : Addr) :
    ∀ p ∈ randomEntryValues s B,
      word (randomSlotsMem B (randomEntryHeaderMem s B) RandomSign.incomingSlots) B p.1 = p.2 := by
  simp only [RandomSign.incomingSlots, randomSlotsMem, randomEntryHeaderMem,
      Random.oOut, Random.oOutLen, Random.oUsedPtr, Random.oKey, Random.oKeyLen, Random.oPLen,
      Random.oQ, Random.oUsed, Random.oAttempts, Random.oQLen, Random.oDigest, Random.oDigestLen,
      Random.oRand, Random.oRandLen, Random.oScratch, Random.oScratchLen]
  simp (disch := decide) only [random_word_write_other]
  intro p hp
  simp only [randomEntryValues, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [word_writeW_self, random_word_write_other]

end VG.Proof.Dsa.X86_64

end

end

/-! ### `Dsa.X86_64.RandomSignInputs`, which the modules that import this one used -/

section

/-! Read-only inputs and the sampler context derived from the public ABI. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Dsa.X86_64

def randomInput (s : State) : VG.Proof.Dsa.RandomSignInput where
  pLen := (s.gpr .r9).toNat
  qLen := (stackArg s 0).toNat
  key := Spec.Rsa.bytesAt s.mem (s.gpr .rcx) (s.gpr .r8).toNat
  digest := Spec.Rsa.bytesAt s.mem (stackArg s 1) (stackArg s 2).toNat
  rand := Spec.Rsa.bytesAt s.mem (stackArg s 3) (stackArg s 4).toNat

def randomQBytes (s : State) : List Byte :=
  ((randomInput s).key.drop (randomInput s).pLen).take (randomInput s).qLen

theorem random_q_length {extra : Nat} {s : State} (h : RandomSignABI extra s) :
    (randomQBytes s).length = (stackArg s 0).toNat := by
  simp only [randomQBytes, randomInput, List.length_take, List.length_drop, bytesAt_length, h.keyLength]
  omega_using []

theorem random_q_decode (s : State) :
    Spec.Dsa.decodeBE (randomQBytes s) =
      (Spec.Dsa.privateKeyBytes (randomInput s).pLen (randomInput s).qLen (randomInput s).key).params.q := rfl

theorem random_initial_source {extra : Nat} {s : State} (h : RandomSignABI extra s)
    {p : Addr} {n : Nat} (hr : (⟨p, n⟩ : Region) ∈ s.rd)
    (hn : n ≤ 2 ^ 64) (hd : (below (s.gpr .rsp) (extra + 256)).Disjoint ⟨p, n⟩) :
    Src (allocState Random.frameBytes s) (randomBase s) Random.frameBytes p (Spec.Rsa.bytesAt s.mem p n) :=
  src_of_region (List.mem_append_left _ hr) hn ((hd.sub_left (random_frame_sub h)).symm)

theorem random_initial_key {extra : Nat} {s : State} (h : RandomSignABI extra s) :
    Src (allocState Random.frameBytes s) (randomBase s) Random.frameBytes (s.gpr .rcx) (randomInput s).key :=
  random_initial_source h (by rw [h.rd]; simp) (Nat.le_of_lt (s.gpr .r8).isLt) h.stackKey

theorem random_initial_rand {extra : Nat} {s : State} (h : RandomSignABI extra s) :
    Src (allocState Random.frameBytes s) (randomBase s) Random.frameBytes (stackArg s 3) (randomInput s).rand :=
  random_initial_source h (by rw [h.rd]; simp) (Nat.le_of_lt (stackArg s 4).isLt) h.stackRand

theorem random_initial_digest {extra : Nat} {s : State} (h : RandomSignABI extra s) :
    Src (allocState Random.frameBytes s) (randomBase s) Random.frameBytes (stackArg s 1) (randomInput s).digest :=
  random_initial_source h (by rw [h.rd]; simp) (Nat.le_of_lt (stackArg s 2).isLt) h.stackDigest

theorem random_initial_q {extra : Nat} {s : State} (h : RandomSignABI extra s) :
    Src (allocState Random.frameBytes s) (randomBase s) Random.frameBytes
      (s.gpr .rcx + s.gpr .r9) (randomQBytes s) := by
  have hh := random_src_take (random_src_drop (random_initial_key h) (randomInput s).pLen) (randomInput s).qLen
  simpa only [randomQBytes, randomInput, ofNat_toNat64] using hh

def randomContextOf {extra : Nat} {s : State} (h : RandomSignABI extra s) (m : Mem)
    (hq : 1 < Spec.Dsa.decodeBE (randomQBytes s)) : RandomContext where
  B := randomBase s
  initialMem := m
  R := stackArg s 3
  Q := s.gpr .rcx + s.gpr .r9
  qBytes := randomQBytes s
  rand := (randomInput s).rand
  qlen := by
    rw [random_q_length h]
    have hl := h.lengths
    unfold Spec.Dsa.lengthsValid at hl
    omega_using [hl]
  randBound := by rw [randomInput, bytesAt_length]; exact (stackArg s 4).isLt
  positive := by
    have hh := (VG.Proof.Dsa.random_valid_scan (randomQBytes s)).mp hq
    omega_using [hh]

end VG.Proof.Dsa.X86_64

end

end

/-! Saved public arguments retained throughout randomized signing. -/
@[expose] public section
namespace VG.Proof.Dsa.X86_64
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Dsa.X86_64

def randomSavedValues (s : State) : List (Nat × BitVec 64) :=
  [(40, s.gpr .rdi), (48, s.gpr .rsi), (56, s.gpr .rdx), (64, s.gpr .rcx),
    (72, s.gpr .r8), (80, s.gpr .r9), (88, stackArg s 0), (96, stackArg s 1),
    (104, stackArg s 2), (112, stackArg s 3), (120, stackArg s 4),
    (128, stackArg s 5), (136, stackArg s 6)]

def RandomSaved (s : State) (m : Mem) : Prop :=
  ∀ p ∈ randomSavedValues s, word m (randomBase s) p.1 = p.2

theorem random_saved_bound {s : State} {p : Nat × BitVec 64} (hp : p ∈ randomSavedValues s) :
    40 ≤ p.1 ∧ p.1 + 8 ≤ 144 := by
  simp only [randomSavedValues, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem RandomSaved.congr {s : State} {m m' : Mem} (h : RandomSaved s m)
    (hw : ∀ d, 40 ≤ d → d + 8 ≤ 144 → word m' (randomBase s) d = word m (randomBase s) d) : RandomSaved s m' :=
  fun p hp => (hw _ (random_saved_bound hp).1 (random_saved_bound hp).2).trans (h p hp)

theorem random_entry_stackWord (s : State) (j : Nat) :
    word s.mem (randomBase s) (256 + 8 * j) = stackArg s j := by
  unfold VG.Proof.Bignum.word
  rw [random_incoming_address]
  rfl

theorem random_saved_entry (s : State) :
    RandomSaved s (randomSlotsMem (randomBase s)
      (randomEntryHeaderMem (allocState Random.frameBytes s) (randomBase s)) RandomSign.incomingSlots) := by
  have hv := random_entry_values (allocState Random.frameBytes s) (randomBase s)
  have hs : ∀ p ∈ randomSavedValues s, p ∈ randomEntryValues (allocState Random.frameBytes s) (randomBase s) := by
    intro p hp
    simp only [randomSavedValues, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [randomEntryValues, allocState, State.setReg, State.setFlags, random_entry_stackWord s 0,
        random_entry_stackWord s 1, random_entry_stackWord s 2, random_entry_stackWord s 3,
        random_entry_stackWord s 4, random_entry_stackWord s 5, random_entry_stackWord s 6]
  exact fun p hp => hv p (hs p hp)

end VG.Proof.Dsa.X86_64
