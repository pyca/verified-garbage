module

public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
public import VerifiedGarbage.Spec.MlKem.Matrix
import VerifiedGarbage.Proof.MlKem.MatrixRead
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86_64.FragBase
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
meta import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
meta import VerifiedGarbage.Spec.MlKem.Matrix
meta import VerifiedGarbage.Proof.MlKem.MatrixRead
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragC
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragBase
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.CallLay
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.Bytes

/-!
# ML-KEM on x86-64: the end of key generation keeping `Â` after the key

`kemKeyGenH16M` and `kemKeyGenH1024M` (`Impl/MlKem/X86_64/Matrix.lean`) sample
`Â` to its place after the key, so that their last piece, `lastRow`, has the
flag after it left to set: to 1 where every `SampleNTT` succeeded within the
bound, and to 0, with the room for `Â` zeroed (`zeroY`), where one did not.
So the bytes after the key are a function of `ρ` (`kgF`, `keyGenKM`): `Â` as
`matrixBytes` lays it out and the flag (`kgMat`), or zeros. `lastM_ok` is
`lastRow`; the checks (`KgMWf`) take the regions the code writes once `Â` is
sampled.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open KeyGen (rhoK)

/-! ## Zeroing through `ymm0` (`zeroY`) -/

theorem zeroYStep_ok (s : State) (h1 : InRegions s.wr (s.gpr .rdi) 32) :
    WP isa (.block zeroYStep) s fun s' =>
      (s'.mem = s.mem.writeW (s.gpr .rdi) (s.ymm .xmm0) ∧ s'.gpr .rdi = s.gpr .rdi + 32 ∧
        s'.ymm .xmm0 = s.ymm .xmm0 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) ∧
      Keep [.rdi, .rcx] s s' := by
  refine WP.keep _ ?_ (by decide)
  unfold zeroYStep
  xrun [h1, State.store256, ea_at, State.ymm, RegUpd.ymmHi_setReg, RegUpd.xmm_setReg, RegUpd.ymmHi_setFlags, RegUpd.xmm_setFlags]

/-- Two zero halves. -/
theorem zero256 : (0#128 ++ 0#128 : BitVec 256) = 0 := by decide

theorem zeroY_ok (dst : Ptr) (n : Nat) (hn0 : 0 < n) (h32 : n % 32 = 0) (hn : n < 2 ^ 31) (hd : dst.2 < 2 ^ 31)
    (s : State) (hwr : InRegions s.wr (pa s dst) n) :
    WP isa (zeroY dst n) s fun s' =>
      bytesAt s'.mem (pa s dst) n = List.replicate n 0 ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧ Keep [.rcx, .rdi] s s' := by
  unfold zeroY lea
  refine WP.seq (WP.mono (WP.keep [.rdi, .rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = pa s dst ∧
      s'.ymm .xmm0 = 0 ∧ s'.gpr .rcx = BitVec.ofNat 64 (n / 32))
    (by xrun [sx_ofNat hd, List.cons_append, List.nil_append, sw_ofNat (show n / 32 < 2 ^ 32 by omega_using [hn]),
      VOp.exec, VBinOp.sse, XBinOp.eval, BitVec.xor_self, State.setV_mem, State.setV_gpr, ymm0_setV, zero256])
    (by rfl)) fun s1 ⟨⟨hm1, hdi1, hy1, hcx1⟩, k1⟩ => ?_)
  refine WP.mono (wp_countdown (cnt := .rcx) (N := n / 32) (by omega_using [hn]) (by omega_using [hn0, h32]) (fun k s' =>
      s'.gpr .rdi = pa s dst + BitVec.ofNat 64 (32 * k) ∧ s'.ymm .xmm0 = 0 ∧
      s'.wr = s.wr ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
      (∀ j < 32 * k, s'.mem (pa s dst + BitVec.ofNat 64 j) = 0) ∧ Keep [.rcx, .rdi] s s')
    (fun k hk s' ⟨hdi, hy, hwr', hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [hdi1]; simp, hy1, k1.2.2, by rw [hm1]; exact Frame.refl _ _,
      fun j hj => absurd hj (by omega_using []), k1.mono (by decide)⟩ hcx1)
    fun s' ⟨_, _, _, hf, hc, kk⟩ => ⟨?_, hf, kk⟩
  · have w32 : InRegions s'.wr (s'.gpr .rdi) 32 := by
      rw [hwr', hdi]
      obtain ⟨r, hr, hcr⟩ := hwr
      exact ⟨r, hr, CallLay.contains_trans hcr (by omega_using [hk]) (by omega_using [hn])⟩
    refine WP.mono (zeroYStep_ok s' w32) fun s'' ⟨⟨hm, hdi', hy', hcx, hz⟩, k'⟩ =>
        ⟨⟨by rw [hdi', hdi, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_add]; rfl, hy'.trans hy,
          k'.2.2.trans hwr', ?_, fun j hj => ?_, (kk.trans k').mono (by decide)⟩, hcx, hz⟩
    · rw [hm, hdi]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hn, hk]))
    · rw [hm, hdi, hy]
      by_cases e : 32 * k ≤ j
      · rw [show pa s dst + BitVec.ofNat 64 j = pa s dst + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 (j - 32 * k) by
          rw [off_add (pa s dst) (32 * k) (j - 32 * k), Nat.add_sub_cancel' e],
          writeW_byte _ _ _ (show 8 * (j - 32 * k + 1) ≤ 256 by omega_using [hj]) (by decide)]
        exact BitVec.extractLsb'_zero
      · have := readW_writeW_off s'.mem (pa s dst) (0 : BitVec 256)
          (d := j) (e := 32 * k) (n := 1) (by omega_using [hn, hk, hj]) (by omega_using [hn, hk]) (by omega_using [e])
        rw [Nat.mul_one, readW_8, readW_8] at this
        rw [this, hc j (by omega_using [e])]
  · refine List.eq_replicate_iff.mpr ⟨by simp only [bytesAt, List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact hc i (by have := List.mem_range.mp hi; omega_using [h32, this])

def zeroYChk (bs wbs : List (Reg × Nat)) (dst : Ptr) (n : Nat) : Bool :=
  wrOk bs wbs dst n && decide (0 < n) && decide (n % 32 = 0) && decide (n < 2 ^ 31)

theorem zeroY_okL {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {dst : Ptr} {n : Nat}
    (hc : zeroYChk (rbs ++ wbs) wbs dst n = true) :
    WP isa (zeroY dst n) s fun s' => PPost s s' [(dst, n)] ∧ bytesAt s'.mem (pa s dst) n = List.replicate n 0 := by
  simp only [zeroYChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hod, hid⟩, hwd⟩, hn0⟩, h32⟩, hn⟩ := hc
  have hwr : InRegions s.wr (pa s dst) n := L.cW hwd _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  exact WP.mono (zeroY_ok dst n hn0 h32 hn hod s hwr) fun s' ⟨hb, hf, k⟩ => ⟨post_of_keep k (by decide) hf, hb⟩

/-- The word 0 stored, as bytes. -/
theorem setW0_okL {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {p : Ptr} (hr : p.1 ≠ .rax)
    (hc : inB wbs p 8 = true) :
    WP isa (.block (setW p 0)) s fun s' => PPost s s' [(p, 8)] ∧ bytesAt s'.mem (pa s p) 8 = List.replicate 8 0 := by
  have hw : InRegions s.wr (pa s p) 8 := L.cW hc _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  refine WP.mono (setW_ok p 0 hr (by decide) s hw) fun s' ⟨hm, k⟩ => ⟨post_of_keep k (by decide) ?_, ?_⟩
  · rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  · refine List.eq_replicate_iff.mpr ⟨by simp only [bytesAt, List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi := List.mem_range.mp hi
    rw [hm, writeW_byte _ _ _ (show 8 * (i + 1) ≤ 64 by omega_using [hi]) (by decide)]
    exact BitVec.extractLsb'_zero

/-! ## The bytes after the key -/

/-- `Â` sampled from `ρ` within the bound, as `matrixBytes` lays it out, and
the flag 1. -/
def kgMat (k : Nat) (ρ : List Byte) : List Byte := matrixBytes (matrix k (aHat ρ)) ++ matrixFlag

/-- The bytes after the key on return, of `ρ`: `Â` and the flag where every
`SampleNTT` succeeds within the bound, zeros where one does not. -/
def kgF (k : Nat) (ρ : List Byte) : List Byte :=
  if allOk k ρ (k * k) then kgMat k ρ else List.replicate (512 * k * k + 8) 0

/-- `keyGenK`, with the bytes after the key on return, and 1 returned only
where every `SampleNTT` succeeds within the bound. -/
def keyGenKM (L : Kem) : Contract isa :=
  { keyGenK L with
    post := fun σ s => (keyGenK L).post σ s ∧
      bytesAt s.mem (σ.gpr .rdx + BitVec.ofNat 64 L.dkLen) L.dkX = kgF L.k (rhoK L σ) ∧
      ((s.gpr .rax).setWidth 32 = 1 → allOk L.k (rhoK L σ) (L.k * L.k)) }

/-- Where every `SampleNTT` succeeds, the bytes `kgF` gives hold `Â`. -/
theorem matrixLeft_kgF (p : Params) {ρ : List Byte} (B : List Byte) (ho : allOk p.k ρ (p.k * p.k)) :
    MatrixLeft p ρ B (kgF p.k ρ) := by
  rw [kgF, ifp ho]
  exact .inr ⟨minIterations, matrix p.k (aHat ρ), sampleMatrix_some fun i hi j hj => aHat_eq ho hi hj, rfl⟩

namespace KeyGenM

open KeyGen KeyGenH KeyGenH16

variable (K : Kem16)

/-- The room for `Â`, and the flag. -/
abbrev matR : Ptr × Nat := ((.r13, K.L.dkLen), 512 * K.L.k * K.L.k)
abbrev flR : Ptr × Nat := ((.r13, K.flagAt), 8)

/-- The checks of the flag and of the zeros, after code that writes `ws` once `Â` is sampled. -/
structure KgMWf (ws : List (Ptr × Nat)) : Prop where
  dx : K.L.dkX = 512 * K.L.k * K.L.k + 8
  tm : ∀ e < K.L.k * K.L.k, keepB (kgB K.L) ws (kP K e) 512 = true
  zr : zeroYChk (kgB K.L) (kgW K.L) (.r13, K.L.dkLen) (512 * K.L.k * K.L.k) = true
  fl : inB (kgW K.L) (.r13, K.flagAt) 8 = true
  zrT : topChk (kgB K.L) [matR K] = true
  flT : topChk (kgB K.L) [flR K] = true
  flE : keepB (kgB K.L) [flR K] (.r12, 0) K.L.ekLen = true
  flD : keepB (kgB K.L) [flR K] (.r13, 0) K.L.dkLen = true
  flM : keepB (kgB K.L) [flR K] (.r13, K.L.dkLen) (512 * K.L.k * K.L.k) = true
  oT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13]) (.block (setW (.r13, K.flagAt) 1)) h).isSome = true
  zT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13])
    (.seq (zeroY (.r13, K.L.dkLen) (512 * K.L.k * K.L.k)) (.block (setW (.r13, K.flagAt) 0))) h).isSome = true

variable {K}

/-- At the end: the keys, where every `SampleNTT` succeeded, and the bytes
after the key. -/
structure KEndM (L : Kem) (σ s : State) : Prop where
  top : Top kgM σ s
  r15 : s.gpr .r15 = if allOk L.k (rhoK L σ) (L.k * L.k) then 1 else 0
  ek : allOk L.k (rhoK L σ) (L.k * L.k) → bytesAt s.mem (pa s (.r12, 0)) L.ekLen = ekK L σ
  dk : allOk L.k (rhoK L σ) (L.k * L.k) →
    bytesAt s.mem (pa s (.r13, 0)) L.dkLen = dkK L σ ++ ekK L σ ++ H (ekK L σ) ++ kgZ σ
  tl : bytesAt s.mem (pa s (.r13, L.dkLen)) L.dkX = kgF L.k (rhoK L σ)

section
variable {ws : List (Ptr × Nat)} (W : KgWfB K.L) (WM : KgMWf K ws) {σ : State} (hp : (keyGenK K.L).pre σ)
include W WM hp

/-- The flag set, with `Â` before it. -/
theorem flag1_ok {s : State} (hf : KFin K.L σ s) (ho : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k))
    (hm : ∀ e < K.L.k * K.L.k, PolyIsW 16 s.mem (pa s (kP K e)) (aHat (rhoK K.L σ) (e / K.L.k) (e % K.L.k))) :
    WP isa (.block (setW (.r13, K.flagAt) 1)) s (KEndM K.L σ) := by
  obtain L₀ := hf.kc.lay W hp
  refine WP.mono (setW_okL L₀ (show Reg.r13 ≠ .rax by decide) WM.fl) fun s₂ ⟨hP₂, hb₂⟩ => ?_
  refine ⟨hf.kc.top.step L₀ hP₂.b kgM_bases WM.flT, ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · rw [hP₂.cs .r15 (by decide), hf.r15, ifp ho]
  · rw [L₀.keepBytes hP₂.b WM.flE]; exact hf.ek
  · rw [L₀.keepBytes hP₂.b WM.flD]; exact hf.dk
  · rw [WM.dx, bytesAt_split, show K.L.dkLen + 512 * K.L.k * K.L.k = K.flagAt from rfl,
      hP₂.pa (p := (.r13, K.flagAt)) r13_cs, hb₂, L₀.keepBytes hP₂.b WM.flM, kgF, ifp ho, kgMat,
      bytesAt_matrixBytes fun e he => by rw [pa_add]; exact hm e he]
    rfl

/-- Where a `SampleNTT` failed: the room for `Â` and the flag zeroed. -/
theorem zeros_ok {s : State} (h : KC K.L σ s)
    (h15 : s.gpr .r15 = if allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) then 1 else 0)
    (ho : ¬ allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k)) :
    WP isa (.seq (zeroY (.r13, K.L.dkLen) (512 * K.L.k * K.L.k)) (.block (setW (.r13, K.flagAt) 0))) s
      (KEndM K.L σ) := by
  obtain L₀ := h.lay W hp
  refine WP.seq (WP.mono (zeroY_okL L₀ WM.zr) fun s₁ ⟨hP₁, hb₁⟩ => ?_)
  obtain t₁ := h.top.step L₀ hP₁.b kgM_bases WM.zrT
  obtain L₁ := kgLay W hp t₁
  refine WP.mono (setW0_okL L₁ (show Reg.r13 ≠ .rax by decide) WM.fl) fun s₂ ⟨hP₂, hb₂⟩ => ?_
  refine ⟨t₁.step L₁ hP₂.b kgM_bases WM.flT, ?_, fun h => absurd h ho, fun h => absurd h ho, ?_⟩
  · rw [hP₂.cs .r15 (by decide), hP₁.cs .r15 (by decide), h15]
  · rw [WM.dx, bytesAt_split, show K.L.dkLen + 512 * K.L.k * K.L.k = K.flagAt from rfl,
      hP₂.pa (p := (.r13, K.flagAt)) r13_cs, hb₂, L₁.keepBytes hP₂.b WM.flM,
      hP₁.pa (p := (.r13, K.L.dkLen)) r13_cs, hb₁, kgF, ifn ho, List.replicate_append_replicate]

end

/-- The postcondition, from the keys and the bytes after them. -/
theorem post_ofM {L : Kem} (W : KgWfB L) {σ s : State} (h : KEndM L σ s) {s' : State}
    (hr : (s'.gpr .rax).setWidth 32 = (s.gpr .r15).setWidth 32) (hm : s'.mem = s.mem) : (keyGenKM L).post σ s' := by
  have e12 : pa s (.r12, 0) = σ.gpr .rsi := by
    rw [pa, h.top.regs (.r12, .rsi) (by decide), add_ofNat_zero]
  have e13 : pa s (.r13, 0) = σ.gpr .rdx := by
    rw [pa, h.top.regs (.r13, .rdx) (by decide), add_ofNat_zero]
  refine ⟨?_, by rw [hm, ← h.tl, pa, h.top.regs (.r13, .rdx) (by decide)], fun h1 => ?_⟩
  rotate_left
  · by_cases ho : allOk L.k (rhoK L σ) (L.k * L.k)
    · exact ho
    · rw [hr, h.r15, ifn ho] at h1
      exact absurd h1 (by decide)
  show Outcome _ _ _
  by_cases ho : allOk L.k (rhoK L σ) (L.k * L.k)
  · refine .inl ⟨by rw [hr, h.r15, ifp ho]; rfl, minIterations, ?_⟩
    show keyGenInternal L.p minIterations _ _ = _
    rw [KPke.keyGenInternal_eq, KPke.kpkeKeyGen_some W.eta.1 (a := aHat (rhoK L σ))
      fun i hi j hj => aHat_eq ho hi hj, Option.map_some, hm, ← e12, ← e13, h.ek ho, h.dk ho]
  · refine .inr ⟨by rw [hr, h.r15, ifn ho]; rfl, ?_⟩
    obtain ⟨i, hi, j, hj, hn⟩ := not_allOk ho
    show keyGenInternal L.p minIterations _ _ = _
    rw [KPke.keyGenInternal_eq, KPke.kpkeKeyGen_none hi hj hn]
    rfl

theorem KEndM.hin {L : Kem} (W : KgWfB L) {σ s : State} (hp : (keyGenK L).pre σ) (h : KEndM L σ s) :
    ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8 := fun k hk =>
  (kgLay W hp h.top).cR (W.sv k hk) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

/-! ## Constant time -/

/-- A piece whose taint check from the pointers passes. -/
theorem trKB {L : Kem} (W : KgWfB L) {c : Prog isa} {h : VG.Taint.Hint X86_64.Taint.T}
    (ht : (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13]) c h).isSome = true) :
    RelCT isa (LRel kgR (kgW L)) c fun _ _ => True :=
  taintRel [.rbx, .r14, .r12, .r13] (fun _ _ h =>
    fa4 (h.eq (p := sc 0) (l := 1) W.inBs.1) (h.eq (p := (.r14, 0)) (l := 1) rfl)
      (h.eq (p := (.r12, 0)) (l := 1) W.inBs.2.1) (h.eq (p := (.r13, 0)) (l := 1) W.inBs.2.2)) ht

theorem epi_trM {L : Kem} : RelCT isa (R L (KEndM L)) (.block topEpi) fun _ _ => True :=
  taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [h₁.top.regs (.rbx, .rcx) (by decide), h₂.top.regs (.rbx, .rcx) (by decide), pub.2.2.2.1])
    (by taint_decide)

/-! ## The last row -/

section
variable {V : KgRep} {M : KMul} {ws : List (Ptr × Nat)} (W : KgWfB K.L) (WM : KgMWf K (tailWs K.L)) {i e hd : Nat}
  (F : RowWf K i e) (T : TailWf K hd)
include W WM F T

/-- The last row, the tail and the flag, if every `SampleNTT` succeeded, and zeros if one did not. -/
theorem lastM_ok (c : Callee4) (hi : i + 1 = K.L.k) (he : e = K.L.k * K.L.k) {σ : State} (hp : (keyGenK K.L).pre σ)
    (hK : KgRowsOk V K.L c.mul) (P : Proof.Sha3.X86_64.Permutation) (hKc : P.callee = c.keccak) {s : State}
    (h₅ : KH K V σ i e hd s) : WP isa (lastRow K c i hd) s (KEndM K.L σ) := by
  obtain hf := F.flg
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hkc, hr⟩ := keepAll_spec hf.1
  refine ifOkElse_ok (fun s₆ hP hne => ?_) fun s₆ hP h0 => ?_
  · have ho := r15_ok h₅.mat.r15 hne
    obtain h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr hf.2
    refine WP.seq (WP.mono (row_ok W hp F hK h₆ ho) fun s₇ h₇ => ?_)
    rw [hi] at h₇
    refine WP.seq (WP.mono (tail_okP W hp T P hKc h₇ ho) fun s₈ ⟨hf₈, hP₈⟩ => ?_)
    obtain L₇ := h₇.kc.lay W hp
    obtain ho' : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) := by rw [← he]; exact ho
    exact flag1_ok W WM hp hf₈ ho' fun e' he' =>
      L₇.keepPoly16 hP₈.b (WM.tm e' he')
        (h₇.mat.mat e' (by rw [he]; exact he') _ (aHat_eq ho' (div_lt_k he') (mod_lt_k he')))
  · have h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr hf.2
    exact zeros_ok W WM hp h₆.kc (by rw [← he]; exact h₆.mat.r15) (by rw [← he]; exact r15_no h₅.mat.r15 h0)

theorem lastM_tr (c : Callee4) (hK : KgRowsOk V K.L c.mul) (Tt : KgHT K) (P : Proof.Sha3.X86_64.Permutation)
    (hP : P.callee = c.keccak) : RelCT isa (R K.L (KH K V · i e hd)) (lastRow K c i hd) fun _ _ => True := by
  obtain ⟨_, tO⟩ := WM.oT
  obtain ⟨_, tZ⟩ := WM.zT
  exact ifOkElse_tr (fun _ _ h => r15_eq h)
    (RelCT.seq (rowL_tr W F hK) (RelCT.seq (tail_trLR W T Tt P hP) (trK W tO)))
    (RelCT.mono (trKB W tZ) (fun _ _ ⟨_, _, ⟨_, _, p₁, p₂, pub, h₁, h₂⟩, hx, hy, _⟩ =>
      (kc_lrel W p₁ p₂ pub h₁.kc h₂.kc).post (kgB_bases K.L) hx.b hy.b) fun _ _ h => h)

end

end KeyGenM

end VG.Proof.MlKem.X86_64
