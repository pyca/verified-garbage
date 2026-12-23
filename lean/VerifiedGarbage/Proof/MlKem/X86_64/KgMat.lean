module

public import VerifiedGarbage.Proof.MlKem.X86_64.KgTop16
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
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgTop16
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
# ML-KEM on x86-64: key generation keeping `Â` after the key

`keepMat K` (`Impl/MlKem/X86_64/Matrix.lean`) runs after the keys, where
every `SampleNTT` succeeded: it copies the entries of `Â`, which key
generation leaves in `scratch` as 16-bit polynomials, to the `512 k²` bytes
after the key, and sets the flag after them to 1 (`keepMat_ok`). So the
bytes after the key are `Â` as `matrixBytes` lays it out, and the flag,
where every `SampleNTT` succeeded within the bound (`kgMat`), and what they
were where one did not (`kgF`, `keyGenKM`). The checks (`KgMWf`) take the
regions the code before `keepMat` writes after the samples, so that one
proof serves every implementation and parameter set.

Here also the function with 16-bit polynomials that keeps `Â`,
`kemKeyGen16M`, for any parameter set: `kemKeyGen16M_correct`,
`kemKeyGen16M_ct`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open KeyGen (rhoK kgDkX)

/-! ## A copy through `ymm0` (`copyY`) -/

theorem ymm0_setV (s : State) (lo hi : BitVec 128) : (s.setV .l256 .xmm0 lo hi).ymm .xmm0 = hi ++ lo := by
  simp [State.ymm, State.setV]

theorem split256 (v : BitVec 256) : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 128
  · simp [h]
  · simp [h, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]

theorem copyYStep_ok (s : State) (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 32) (h1 : InRegions s.wr (s.gpr .rdi) 32) :
    WP isa (.block copyYStep) s fun s' =>
      (s'.mem = s.mem.writeW (s.gpr .rdi) (s.mem.readW (s.gpr .rsi) 256) ∧ s'.gpr .rdi = s.gpr .rdi + 32 ∧
        s'.gpr .rsi = s.gpr .rsi + 32 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) ∧
      Keep [.rdi, .rsi, .rcx] s s' := by
  refine WP.keep _ ?_ (by decide)
  unfold copyYStep
  xrun [h0, h1, State.load256, State.store256, ea_at, State.setV_wr, State.setV_gpr, State.setV_ea, State.setV_mem,
    ymm0_setV, split256]

/-- Byte `j` of 32 bytes at `p + e` copied from `q + e`, for `e ≤ j < e + 32`. -/
theorem copy32_in (m : Mem) (p q : Addr) {e j : Nat} (h₁ : e ≤ j) (h₂ : j < e + 32) :
    (m.writeW (p + BitVec.ofNat 64 e) (m.readW (q + BitVec.ofNat 64 e) 256)) (p + BitVec.ofNat 64 j) =
      m (q + BitVec.ofNat 64 j) := by
  have ej : ∀ r : Addr, r + BitVec.ofNat 64 j = r + BitVec.ofNat 64 e + BitVec.ofNat 64 (j - e) := fun r => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show e + (j - e) = j by omega_using [h₁]]
  rw [ej p, writeW_byte _ _ _ (show 8 * (j - e + 1) ≤ 256 by omega_using [h₂]) (by decide), byte_readW _ _ (by omega_using [h₂]), ← ej q]

theorem copyY_ok (dst src : Ptr) (n : Nat) (hn0 : 0 < n) (h32 : n % 32 = 0) (hn : n < 2 ^ 31) (hd : dst.2 < 2 ^ 31)
    (hs : src.2 < 2 ^ 31) (hsr : src.1 ≠ .rdi) (s : State)
    (hrd : InRegions (s.rd ++ s.wr) (pa s src) n) (hwr : InRegions s.wr (pa s dst) n)
    (hdj : Region.Disjoint ⟨pa s src, n⟩ ⟨pa s dst, n⟩) :
    WP isa (copyY dst src n) s fun s' =>
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
        Keep [.rcx, .rsi, .rdi] s s' := by
  unfold copyY lea
  refine WP.seq (WP.mono (WP.keep [.rdi, .rsi, .rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = pa s dst ∧
      s'.gpr .rsi = pa s src ∧ s'.gpr .rcx = BitVec.ofNat 64 (n / 32))
    (by xrun [sx_ofNat hd, sx_ofNat hs, hsr, List.cons_append, List.nil_append,
      sw_ofNat (show n / 32 < 2 ^ 32 by omega_using [hn])])
    (by rfl)) fun s1 ⟨⟨hm1, hdi1, hsi1, hcx1⟩, k1⟩ => ?_)
  refine WP.mono (wp_countdown (cnt := .rcx) (N := n / 32) (by omega_using [hn]) (by omega_using [hn0, h32]) (fun k s' =>
      s'.gpr .rdi = pa s dst + BitVec.ofNat 64 (32 * k) ∧ s'.gpr .rsi = pa s src + BitVec.ofNat 64 (32 * k) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
      (∀ j < 32 * k, s'.mem (pa s dst + BitVec.ofNat 64 j) = s.mem (pa s src + BitVec.ofNat 64 j)) ∧
      Keep [.rcx, .rsi, .rdi] s s')
    (fun k hk s' ⟨hdi, hsi, hrd', hwr', hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [hdi1]; simp, by rw [hsi1]; simp, k1.2.1, k1.2.2, by rw [hm1]; exact Frame.refl _ _,
      fun j hj => absurd hj (by omega_using []), k1.mono (by decide)⟩ hcx1)
    fun s' ⟨_, _, _, _, hf, hc, kk⟩ => ⟨?_, hf, kk⟩
  · have r32 : InRegions (s'.rd ++ s'.wr) (s'.gpr .rsi) 32 := by
      rw [hrd', hwr', hsi]
      obtain ⟨r, hr, hcr⟩ := hrd
      exact ⟨r, hr, CallLay.contains_trans hcr (by omega_using [hk]) (by omega_using [hn])⟩
    have w32 : InRegions s'.wr (s'.gpr .rdi) 32 := by
      rw [hwr', hdi]
      obtain ⟨r, hr, hcr⟩ := hwr
      exact ⟨r, hr, CallLay.contains_trans hcr (by omega_using [hk]) (by omega_using [hn])⟩
    refine WP.mono (copyYStep_ok s' r32 w32) fun s'' ⟨⟨hm, hdi', hsi', hcx, hz⟩, k'⟩ =>
        ⟨⟨by rw [hdi', hdi, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_add]; rfl,
          by rw [hsi', hsi, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_add]; rfl,
          k'.2.1.trans hrd', k'.2.2.trans hwr', ?_, fun j hj => ?_, (kk.trans k').mono (by decide)⟩, hcx, hz⟩
    · rw [hm, hdi]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hn, hk]))
    · have hsrc : ∀ t < n, s'.mem (pa s src + BitVec.ofNat 64 t) = s.mem (pa s src + BitVec.ofNat 64 t) :=
        fun t ht => hf.bytes (R := ⟨pa s src, n⟩) (by simpa using hdj) (show n ≤ 2 ^ 64 by omega_using [hn]) ht
      rw [hm, hdi, hsi]
      by_cases e : 32 * k ≤ j
      · rw [copy32_in _ _ _ e (by omega_using [hj]), hsrc j (by omega_using [hk, hj])]
      · have hj' : j < 32 * k := by omega_using [e]
        have := readW_writeW_off s'.mem (pa s dst) (s'.mem.readW (pa s src + BitVec.ofNat 64 (32 * k)) 256)
          (d := j) (e := 32 * k) (n := 1) (by omega_using [hn, hk, hj]) (by omega_using [hn, hk]) (by omega_using [e])
        rw [Nat.mul_one, readW_8, readW_8] at this
        rw [this, hc j hj']
  · simp only [bytesAt]
    exact List.map_congr_left fun i hi => hc i (by have := List.mem_range.mp hi; omega_using [h32, this])

def copyYChk (bs wbs : List (Reg × Nat)) (dst src : Ptr) (n : Nat) : Bool :=
  wrOk bs wbs dst n && rdOk bs src n && sepB bs src n dst n && decide (0 < n) && decide (n % 32 = 0) &&
    decide (n < 2 ^ 31)

theorem copyY_okL {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {dst src : Ptr} {n : Nat} (hsr : src.1 ≠ .rdi)
    (hc : copyYChk (rbs ++ wbs) wbs dst src n = true) :
    WP isa (copyY dst src n) s fun s' => PPost s s' [(dst, n)] ∧
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n := by
  simp only [copyYChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hod, hid⟩, hwd⟩, hos, his⟩, hs⟩, hn0⟩, h32⟩, hn⟩ := hc
  have hrd : InRegions (s.rd ++ s.wr) (pa s src) n := L.cR his _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  have hwr : InRegions s.wr (pa s dst) n := L.cW hwd _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  exact WP.mono (copyY_ok dst src n hn0 h32 hn hod hos hsr s hrd hwr (L.disj hs))
    fun s' ⟨hb, hf, k⟩ => ⟨post_of_keep k (by decide) hf, hb⟩

/-- `Â` sampled from `ρ` within the bound, as `matrixBytes` lays it out, and
the flag 1. -/
def kgMat (k : Nat) (ρ : List Byte) : List Byte := matrixBytes (matrix k (aHat ρ)) ++ matrixFlag

/-- The bytes after the key on return, of `ρ` and those there on entry `B`:
`Â` and the flag where every `SampleNTT` succeeds within the bound, `B` where
one does not. -/
def kgF (k : Nat) (ρ B : List Byte) : List Byte := if allOk k ρ (k * k) then kgMat k ρ else B

/-- `keyGenK`, with the bytes after the key on return. -/
def keyGenKM (L : Kem) : Contract isa :=
  { keyGenK L with
    post := fun σ s => (keyGenK L).post σ s ∧
      bytesAt s.mem (σ.gpr .rdx + BitVec.ofNat 64 L.dkLen) L.dkX = kgF L.k (rhoK L σ) (kgDkX L σ) }

/-- Where every `SampleNTT` succeeds, the bytes `kgF` gives hold `Â`; where
one does not, they are those on entry. -/
theorem matrixLeft_kgF (p : Params) (ρ B : List Byte) : MatrixLeft p ρ B (kgF p.k ρ B) := by
  unfold kgF
  by_cases ho : allOk p.k ρ (p.k * p.k)
  · rw [ifp ho]
    exact .inr ⟨minIterations, matrix p.k (aHat ρ), sampleMatrix_some fun i hi j hj => aHat_eq ho hi hj, rfl⟩
  · rw [ifn ho]
    exact .inl rfl

namespace KeyGenM

open KeyGen

variable (K : Kem16)

/-- The checks of `keepMat`, after code that writes `ws` once `Â` is sampled. -/
structure KgMWf (ws : List (Ptr × Nat)) : Prop where
  dx : K.L.dkX = 512 * K.L.k * K.L.k + 8
  tm : ∀ e < K.L.k * K.L.k, keepB (kgB K.L) ws (sc (K.oA + 512 * e)) 512 = true
  cp : copyYChk (kgB K.L) (kgW K.L) (.r13, K.L.dkLen) (sc K.oA) (512 * K.L.k * K.L.k) = true
  fl : inB (kgW K.L) (.r13, K.flagAt) 8 = true
  cpT : topChk (kgB K.L) [((.r13, K.L.dkLen), 512 * K.L.k * K.L.k)] = true
  flT : topChk (kgB K.L) [((.r13, K.flagAt), 8)] = true
  cpE : keepB (kgB K.L) [((.r13, K.L.dkLen), 512 * K.L.k * K.L.k)] (.r12, 0) K.L.ekLen = true
  cpD : keepB (kgB K.L) [((.r13, K.L.dkLen), 512 * K.L.k * K.L.k)] (.r13, 0) K.L.dkLen = true
  flE : keepB (kgB K.L) [((.r13, K.flagAt), 8)] (.r12, 0) K.L.ekLen = true
  flD : keepB (kgB K.L) [((.r13, K.flagAt), 8)] (.r13, 0) K.L.dkLen = true
  flM : keepB (kgB K.L) [((.r13, K.flagAt), 8)] (.r13, K.L.dkLen) (512 * K.L.k * K.L.k) = true
  mT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .r14, .r12, .r13]) (keepMat K) h).isSome = true

variable {K}

/-- At the end: the keys, where every `SampleNTT` succeeded, and the bytes
after the key. -/
structure KEndM (L : Kem) (σ s : State) : Prop where
  top : Top kgM σ s
  r15 : s.gpr .r15 = if allOk L.k (rhoK L σ) (L.k * L.k) then 1 else 0
  ek : allOk L.k (rhoK L σ) (L.k * L.k) → bytesAt s.mem (pa s (.r12, 0)) L.ekLen = ekK L σ
  dk : allOk L.k (rhoK L σ) (L.k * L.k) →
    bytesAt s.mem (pa s (.r13, 0)) L.dkLen = dkK L σ ++ ekK L σ ++ H (ekK L σ) ++ kgZ σ
  tl : bytesAt s.mem (pa s (.r13, L.dkLen)) L.dkX = kgF L.k (rhoK L σ) (kgDkX L σ)

/-- Where a `SampleNTT` failed: the bytes after the key are those on entry. -/
theorem KEndM.of_fail {L : Kem} {σ s : State} (h : KC L σ s)
    (h15 : s.gpr .r15 = if allOk L.k (rhoK L σ) (L.k * L.k) then 1 else 0)
    (ho : ¬ allOk L.k (rhoK L σ) (L.k * L.k)) : KEndM L σ s :=
  ⟨h.top, h15, fun h => absurd h ho, fun h => absurd h ho, by rw [kgF, ifn ho]; exact h.tl⟩

section
variable {ws : List (Ptr × Nat)} (W : KgWfB K.L) (WM : KgMWf K ws) {σ : State} (hp : (keyGenK K.L).pre σ)
include W WM hp

/-- `Â` from `scratch` to after the key, and the flag. -/
theorem keepMat_ok {s : State} (hf : KFin K.L σ s) (ho : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k))
    (hm : ∀ e < K.L.k * K.L.k,
      PolyIsW 16 s.mem (pa s (sc (K.oA + 512 * e))) (aHat (rhoK K.L σ) (e / K.L.k) (e % K.L.k))) :
    WP isa (keepMat K) s (KEndM K.L σ) := by
  obtain L₀ := hf.kc.lay W hp
  unfold keepMat
  refine WP.seq (WP.mono (copyY_okL L₀ (show Reg.rbx ≠ .rdi by decide) WM.cp) fun s₁ ⟨hP₁, hb₁⟩ => ?_)
  obtain t₁ := hf.kc.top.step L₀ hP₁.b kgM_bases WM.cpT
  obtain L₁ := kgLay W hp t₁
  refine WP.mono (setW_okL L₁ (show Reg.r13 ≠ .rax by decide) WM.fl) fun s₂ ⟨hP₂, hb₂⟩ => ?_
  obtain t₂ := t₁.step L₁ hP₂.b kgM_bases WM.flT
  refine ⟨t₂, ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · rw [hP₂.cs .r15 (by decide), hP₁.cs .r15 (by decide), hf.r15, ifp ho]
  · rw [L₁.keepBytes hP₂.b WM.flE, L₀.keepBytes hP₁.b WM.cpE]; exact hf.ek
  · rw [L₁.keepBytes hP₂.b WM.flD, L₀.keepBytes hP₁.b WM.cpD]; exact hf.dk
  · rw [WM.dx, bytesAt_split, show K.L.dkLen + 512 * K.L.k * K.L.k = K.flagAt from rfl,
      hP₂.pa (p := (.r13, K.flagAt)) r13_cs, hb₂,
      L₁.keepBytes hP₂.b WM.flM, hP₁.pa (p := (.r13, K.L.dkLen)) r13_cs, hb₁, kgF, ifp ho, kgMat,
      bytesAt_matrixBytes fun e he => by rw [KeyGen16.sc_512]; exact hm e he]
    rfl

end

/-- The postcondition, from the keys and the bytes after them. -/
theorem post_ofM {L : Kem} (W : KgWfB L) {σ s : State} (h : KEndM L σ s) {s' : State}
    (hr : (s'.gpr .rax).setWidth 32 = (s.gpr .r15).setWidth 32) (hm : s'.mem = s.mem) : (keyGenKM L).post σ s' := by
  have e12 : pa s (.r12, 0) = σ.gpr .rsi := by
    rw [pa, h.top.regs (.r12, .rsi) (by decide), add_ofNat_zero]
  have e13 : pa s (.r13, 0) = σ.gpr .rdx := by
    rw [pa, h.top.regs (.r13, .rdx) (by decide), add_ofNat_zero]
  refine ⟨?_, by rw [hm, ← h.tl, pa, h.top.regs (.r13, .rdx) (by decide)]⟩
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

/-- `keepMat` leaks only the pointers. -/
theorem keepMat_tr {ws : List (Ptr × Nat)} (W : KgWfB K.L) (WM : KgMWf K ws) {I : State → State → Prop}
    (hI : ∀ {σ s}, I σ s → KC K.L σ s) : RelCT isa (R K.L I) (keepMat K) fun _ _ => True := by
  obtain ⟨_, tM⟩ := WM.mT
  exact RelCT.mono (trKB W tM) (fun _ _ ⟨_, _, p₁, p₂, pub, h₁, h₂⟩ => kc_lrel W p₁ p₂ pub (hI h₁) (hI h₂))
    fun _ _ h => h

theorem epi_trM {L : Kem} : RelCT isa (R L (KEndM L)) (.block topEpi) fun _ _ => True :=
  taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [h₁.top.regs (.rbx, .rcx) (by decide), h₂.top.regs (.rbx, .rcx) (by decide), pub.2.2.2.1])
    (by taint_decide)

end KeyGenM

/-! ## With 16-bit polynomials -/

namespace KeyGen16

open KeyGen KeyGenM VG.Impl.MlKem.X86_64.Top16

/-- What the noise and the keys write once `Â` is sampled. -/
abbrev restWs (K : Kem16) : List (Ptr × Nat) := kpW K ++ finWs K.L

section
variable {K : Kem16} (W : Kg16Wf K) (WM : KgMWf K (restWs K)) {σ : State} (hp : (keyGenK K.L).pre σ)
include W WM hp

/-- The noise, the keys and `keepMat`. -/
theorem restM_ok (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) {s : State} (h : KR0 K σ s)
    (ho : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k)) :
    WP isa (.seq (kgRest K v.callee) (keepMat K)) s (KEndM K.L σ) := by
  unfold kgRest noise
  refine WP.seq (WP.seq (WP.seq (WP.mono (prfs_ok W hp v h) fun s₀ h₀ => WP.mono (seqR_ok (I := fun k => KRest16 K k σ)
    (2 * K.L.k) 0 (fun k _ hk s hs => se_ok W hp v.arith (by omega_using [hk]) hs) s₀ h₀) fun s₁ h₁ => ?_)))
  rw [Nat.zero_add] at h₁
  exact WP.mono (tail_okP W hp hK v.keccak v.hkeccak h₁) fun s₂ ⟨hf, hP⟩ =>
    keepMat_ok W WM hp hf ho fun e he => (h₁.kc.lay W hp).keepPoly16 hP.b (WM.tm e he) (h₁.mat e he)

theorem bodyM_ok (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) {s : State} (h : KB16 K (K.L.k * K.L.k) σ s) :
    WP isa (ifOk (.seq (kgRest K v.callee) (keepMat K))) s (KEndM K.L σ) := by
  refine ifOk_ok (fun s₁ hP hne => ?_) fun s₁ hP he => ?_
  · have ho := r15_ne h.m.r15 hne
    exact restM_ok W WM hp v hK (KR0.start (h.flag W hp (Nat.le_refl _) hP) ho) ho
  · have h' := h.flag W hp (Nat.le_refl _) hP
    exact KEndM.of_fail h'.a.kc h'.m.r15 (r15_eq h.m.r15 he)

end

theorem bodyM_tr {K : Kem16} (W : Kg16Wf K) (WM : KgMWf K (restWs K)) (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) :
    RelCT isa (R K.L (KB16 K (K.L.k * K.L.k))) (ifOk (.seq (kgRest K v.callee) (keepMat K))) (R K.L (KEndM K.L)) :=
  relInv (fun _ _ hp hs => bodyM_ok W WM hp v hK hs)
    (ifOk_tr (fun x y ⟨_, _, _, _, pub, h₁, h₂⟩ => by rw [r15_pub pub h₁ h₂])
      (RelCT.mono (RelCT.seq (rest_tr W v hK) (keepMat_tr W WM fun h => h.1.kc))
        (fun x y ⟨x₀, y₀, ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, hx, hy, hne⟩ => by
          have o₁ := r15_ne h₁.m.r15 hne
          have o₂ : allOk K.L.k (rhoK K.L σ₂) (K.L.k * K.L.k) := by rw [← rho_pub pub]; exact o₁
          exact ⟨σ₁, σ₂, p₁, p₂, pub, ⟨KR0.start (h₁.flag W p₁ (Nat.le_refl _) hx) o₁, o₁⟩,
            ⟨KR0.start (h₂.flag W p₂ (Nat.le_refl _) hy) o₂, o₂⟩⟩)
        fun _ _ h => h)
      fun _ _ _ => trivial)

end KeyGen16

open KeyGen KeyGenM KeyGen16 in
theorem kemKeyGen16M_correct {K : Kem16} (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (W : Kg16Wf K)
    (WM : KgMWf K (restWs K)) {n : String} {c : Prog isa} (hs : v.callee.s16 = some (n, c))
    (hctl : ctlOk (kemKeyGen16M K v.callee (n, c)) = true) (σ : State) (hp : (keyGenKM K.L).pre σ) :
    ∃ t s', Exec isa (kemKeyGen16M K v.callee (n, c)) σ t s' ∧ abiPreserved σ s' ∧ (keyGenKM K.L).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok W hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (gRho_ok v.keccak v.hkeccak W hp h₁ h15) fun s₂ ⟨h₂, h15'⟩ =>
      WP.seq (WP.mono (samples_ok W hp v.callee.s8 (v.s16 n c hs) (KB16.zero h₂ h15')) fun s₃ h₃ =>
        WP.seq (WP.mono (bodyM_ok W WM hp v hK h₃) fun s₄ h₄ =>
          WP.mono (topEpi_ok h₄.top (h₄.hin W hp)) fun s₅ ⟨hr, hg, hm⟩ =>
            (⟨hg, post_ofM W h₄ hr hm⟩ : gprPreserved σ s₅ ∧ (keyGenKM K.L).post σ s₅)))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open KeyGen KeyGenM KeyGen16 in
theorem kemKeyGen16M_ct {K : Kem16} (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (W : Kg16Wf K)
    (WM : KgMWf K (restWs K)) {n : String} {c : Prog isa} (hs : v.callee.s16 = some (n, c)) :
    ConstantTime isa (keyGenKM K.L).pre (keyGenKM K.L).pub (kemKeyGen16M K v.callee (n, c)) := by
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemKeyGen16M kemKeyGen16With
  refine RelCT.seq (relInv (I' := fun σ s => KC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok W hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KA K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => gRho_ok v.keccak v.hkeccak W hp hs.1 hs.2) (gRho_tr W v.keccak v.hkeccak)) ?_
  refine RelCT.seq (RelCT.mono (samples_tr W v.callee.s8 (v.s16 n c hs))
    (fun x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, KB16.zero h₁.1 h₁.2, KB16.zero h₂.1 h₂.2⟩)
    fun _ _ h => h) ?_
  exact RelCT.seq (bodyM_tr W WM v hK) (RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial)

end VG.Proof.MlKem.X86_64
