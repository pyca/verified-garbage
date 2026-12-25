module

import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Ball
public import VerifiedGarbage.Proof.MlDsa.Sample.ExpandMask
public import VerifiedGarbage.Proof.MlDsa.Sample.Mem
public import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedLoop
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.SpongeStream
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.SpongeStreamCT
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintUnpack
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
import VerifiedGarbage.Proof.Sha3.X86_64.Instances
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Ball
meta import VerifiedGarbage.Proof.MlDsa.Sample.ExpandMask
meta import VerifiedGarbage.Proof.MlDsa.Sample.Mem
meta import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedLoop
meta import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Sponge
meta import VerifiedGarbage.Proof.MlKem.Mem

section

/-!
# ML-DSA on x86-64: the steps of `vg_mldsa_sample_in_ball`

The polynomial `c` is kept in memory as the words that represent its
coefficients modulo `q` (`CStored`); it is zeroed first (`bZero_ok`), and an
iteration of the loop does what `bStep` does to it and to `i` (in `rdi`), with
the sign bits not yet used in `r9` (`bPut_ok`): also when `bStep` does nothing,
since the coefficients from `i` on are still 0 (`bFold_zero`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q ofInt IPoly n)
open VG.Proof.MlDsa (coeffAt)
open VG.Impl.MlKem.X86_64 (at_)

/-- The polynomial `c` of `R` is stored at `p`, as elements of `ℤ_q`. -/
def CStored (m : Mem) (p : Addr) (c : IPoly) : Prop := ∀ k < 256, coeffAt m p k = zw (ofInt c[k]!)

theorem CStored.frame {m m' : Mem} {p : Addr} {c : IPoly} (h : CStored m p c) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (pR p).Disjoint r) : CStored m' p c := fun k hk => by
  rw [← h k hk]
  exact hf.readW (coeff_contains p hk) hd (by decide)

/-- `Env` after code that writes only the polynomial and caller-saved registers. -/
theorem Env.poly {P : Sp} {σ s s' : State} (hp : SpOk P σ) (he : Env P σ s) (hf : Frame [pR P.a] s.mem s'.mem)
    (hk : Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] s s') : Env P σ s' := by
  have hsv : ∀ k, 2024 ≤ k → k + 8 ≤ 2048 → s'.mem.readW (P.at' k) 64 = s.mem.readW (P.at' k) 64 := fun k h1 h2 =>
    hf.readW (Region.contains_self _ _) (by simpa using (a_scr' hp h2).symm) (by decide)
  refine ⟨hk.2.1.trans he.rd, hk.2.2.trans he.wr, by rw [hk.gpr (by decide), he.rbx],
    by rw [hk.gpr (by decide), he.r15], by rw [hk.gpr (by decide), he.r12], by rw [hk.gpr (by decide), he.rsp],
    fun r hr => by rw [hk.gpr (r13_not hr), he.cs r hr], ?_, he.frame.trans (hf.mono (by simp))⟩
  rw [hsv 2024 (by decide) (by decide), hsv 2032 (by decide) (by decide), hsv 2040 (by decide) (by decide)]
  exact he.saved

/-- The 256 coefficients at `r15` set to 0. -/
theorem bZero_ok (s₀ : State) {aP : Addr} (hbp : s₀.gpr .r15 = aP) (hw : pR aP ∈ s₀.wr) :
    WP isa bZero s₀ fun s => Keep [.r9, .r10] s₀ s ∧ Frame [pR aP] s₀.mem s.mem ∧
      CStored s.mem aP (Vector.replicate n 0) := by
  refine WP.seq (WP.mono (WP.keep [.r9, .r10] (Q := fun s => s.mem = s₀.mem ∧ s.gpr .r9 = aP ∧
      s.gpr .r10 = BitVec.ofNat 64 16 ∧ s.xmm .xmm0 = 0)
    (by xrun [hbp, XOp.exec, XBinOp.eval, State.setXmm, BitVec.xor_self]) (by decide)) fun s1 ⟨⟨hm1, h9, h10, hx⟩, k1⟩ => ?_)
  refine WP.mono (Pack.zeroBlocks_ok s1 (N := 16) (by decide) (by decide) hx h9 h10 (by rw [k1.2.2]; exact hw))
    fun s ⟨hz, k⟩ => ⟨(k1.trans k).mono (by decide), by rw [← hm1]; exact hz.frame (by decide), fun j hj => ?_⟩
  rw [hz.coeffAt (N := 256) (by decide) hj, getElem!_pos _ j (by simp only [n]; exact hj), Vector.getElem_replicate]
  rfl

/-! ## The coefficients from `i` on -/

theorem bStep_snd {τ : Nat} {h : Array Bool} (st : IPoly × Nat) (j : Byte) :
    (bStep τ h st j).2 = st.2 ∨ (bStep τ h st j).2 = st.2 + 1 := by
  unfold bStep
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inl rfl

theorem bStep_zero {τ : Nat} {h : Array Bool} {st : IPoly × Nat} (hz : ∀ k, st.2 ≤ k → k < 256 → st.1[k]! = 0) (j : Byte) :
    ∀ k, (bStep τ h st j).2 ≤ k → k < 256 → (bStep τ h st j).1[k]! = 0 := by
  unfold bStep
  split
  · split
    · exact hz
    · rename_i hj
      intro k hk hk'
      simp only at hk ⊢
      rw [ipoly_set!_get _ _ hk', ipoly_set!_get _ _ hk', ifF (by omega_using [hk, hj]), ifF (by omega_using [hk])]
      exact hz k (by omega_using [hk]) hk'
  · exact hz

theorem bFold_zero {τ : Nat} {h : Array Bool} : ∀ (L : List Byte) {st : IPoly × Nat},
    (∀ k, st.2 ≤ k → k < 256 → st.1[k]! = 0) → ∀ k, (bFold τ h st L).2 ≤ k → k < 256 → (bFold τ h st L).1[k]! = 0
  | [], _, hz => hz
  | j :: L, _, hz => bFold_zero L (bStep_zero hz j)

/-! ## An iteration -/

theorem ea_cJ (s : State) {aP : Addr} {j : Nat} (hbp : s.gpr .r15 = aP) (hax : s.gpr .rax = BitVec.ofNat 64 j) :
    s.ea cJ = coeffAddr aP j := by
  simp only [State.ea, cJ, hbp, hax]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega_arith

theorem bLoad_ok (s : State) (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 1) :
    WP isa (.block bLoad) s fun s' =>
      (s'.gpr .rax = BitVec.ofNat 64 (s.mem (s.gpr .rsi)).toNat ∧ s'.mem = s.mem) ∧ Keep [.rax] s s' := by
  refine WP.keep _ ?_ (by rfl)
  have e : BitVec.setWidth 64 (s.mem (s.gpr .rsi)) = BitVec.ofNat 64 (s.mem (s.gpr .rsi)).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_setWidth64_8, BitVec.toNat_ofNat]
    have := (s.mem (s.gpr .rsi)).isLt
    omega_arith
  unfold bLoad
  xrun [h0, e]

theorem bPut1_ok (s : State) {a b : Addr} (hb : s.ea cJ = b) (ha : s.ea aJ = a) (hr : InRegions (s.rd ++ s.wr) b 4)
    (hw : InRegions s.wr a 4) :
    WP isa (.block [.mov32 .rdx (.mem cJ), .store32 aJ .rdx]) s fun s' =>
      s'.mem = s.mem.writeW a (s.mem.readW b 32) ∧ Keep [.rdx] s s' := by
  refine WP.keep _ ?_ (by rfl)
  have ha' : (s.setReg .rdx (BitVec.setWidth 64 (s.mem.readW b 32))).ea aJ = a := by rw [← ha]; rfl
  xrun [hb, hr, hw, ha', sw32_64]

/-- The word of `c[j]`: 0 if `j` is rejected, or else the next sign. -/
def sgnW (lt b : Bool) : BitVec 32 := if lt then 0 else if b then qImm - 1 else 1

/-- `x`, or `x + 1` if the carry `b` is clear. -/
theorem sbb_m1 (x : BitVec 64) (b : Bool) :
    x - BitVec.signExtend 64 (-1#32) - BitVec.setWidth 64 (BitVec.ofBool b) = if b then x else x + 1 := by
  rw [show BitVec.signExtend 64 (-1#32) = 0xFFFFFFFFFFFFFFFF#64 from by decide]
  cases b
  · rw [show BitVec.setWidth 64 (BitVec.ofBool false) = 0#64 from by decide, ifF (by decide)]; bv_omega
  · rw [show BitVec.setWidth 64 (BitVec.ofBool true) = 1#64 from by decide, ifT rfl]; bv_omega

/-- The word of `c[j]`, and the next `i` and sign bits. -/
def putMid : List Instr :=
  [.mov .r10 (.reg .r9), .shift .shr .r10 1, .alu32 .sbb .rdx (.reg .rdx), .alu32 .and .rdx (.imm (qImm - 2)),
    .alu32 .add .rdx (.imm 1), .alu .cmp .rdi (.reg .rax), .cmov .b .rdx (.reg .r11), .cmov .ae .r9 (.reg .r10),
    .alu .sbb .rdi (.imm (-1))]

theorem putMid_ok (s : State) (h11 : s.gpr .r11 = 0) {lt : Bool}
    (hl : decide ((s.gpr .rdi).toNat < (s.gpr .rax).toNat) = lt) :
    WP isa (.block putMid) s fun s' =>
      (s'.mem = s.mem ∧ (s'.gpr .rdx).setWidth 32 = sgnW lt ((s.gpr .r9).getLsbD 0) ∧
        s'.gpr .r9 = (if lt then s.gpr .r9 else s.gpr .r9 >>> 1) ∧ s'.gpr .rdi = (if lt then s.gpr .rdi else s.gpr .rdi + 1)) ∧
      Keep [.rdx, .r9, .r10, .rdi] s s' := by
  refine WP.keep _ ?_ (by rfl)
  generalize hb : (s.gpr .r9).getLsbD 0 = b
  unfold putMid
  cases lt <;> cases b
  all_goals
    xrun [h11, hl, hb, execCmov, VG.X86_64.eval, sgnW]
    exact sbb_m1 _ _

/-- The word of the sign: 1, or `q - 1` for -1. -/
theorem sgn_word (b : Bool) : sgnW false b = zw (ofInt (if b then -1 else 1)) := by
  cases b <;> decide

theorem putEnd_ok (s : State) {b : Addr} (hb : s.ea cJ = b) (hw : InRegions s.wr b 4) :
    WP isa (.block [.store32 cJ .rdx]) s fun s' =>
      s'.mem = s.mem.writeW b ((s.gpr .rdx).setWidth 32) ∧ Keep [] s s' := by
  refine WP.keep _ ?_ (by rfl)
  xrun [hb, hw]

/-- What `bStep` does to the polynomial and `i`, for the byte in `rax`. -/
theorem bPut_ok (s : State) {p : Addr} {c : IPoly} {i τ : Nat} {h : Array Bool} {j : Byte} (hbp : s.gpr .r15 = p)
    (hdi : s.gpr .rdi = BitVec.ofNat 64 i) (hax : s.gpr .rax = BitVec.ofNat 64 j.toNat) (h11 : s.gpr .r11 = 0)
    (hi : i < 256) (hw : pR p ∈ s.wr) (hst : CStored s.mem p c) (hz : ∀ k, i ≤ k → k < 256 → c[k]! = 0)
    (hsg : (s.gpr .r9).getLsbD 0 = h.getD (i + τ - 256) false) :
    WP isa (.block bPut) s fun s' =>
      (s'.gpr .rdi = BitVec.ofNat 64 (bStep τ h (c, i) j).2 ∧ CStored s'.mem p (bStep τ h (c, i) j).1 ∧
        s'.gpr .r9 = (if (bStep τ h (c, i) j).2 = i then s.gpr .r9 else s.gpr .r9 >>> 1)) ∧
      Frame [pR p] s.mem s'.mem ∧ Keep [.rdx, .r9, .r10, .rdi] s s' := by
  have hj : j.toNat < 256 := j.isLt
  have hcmp : decide ((s.gpr .rdi).toNat < (s.gpr .rax).toNat) = decide (i < j.toNat) := by
    rw [hdi, hax, ofNat64_toNat (by omega_using [hi]), ofNat64_toNat (by omega_using [hj])]
  rw [show bPut = ([.mov32 .rdx (.mem cJ), .store32 aJ .rdx] : List Instr) ++ (putMid ++ ([.store32 cJ .rdx] : List Instr)) from rfl,
    WP.block_append_iff]
  refine WP.mono (bPut1_ok s (ea_cJ s hbp hax) (ea_aJ s hbp hdi) ⟨_, List.mem_append_right _ hw, coeff_contains _ hj⟩
    ⟨_, hw, coeff_contains _ hi⟩) fun s1 ⟨hm1, k1⟩ => WP.block_append_iff.mpr ?_
  refine WP.mono (putMid_ok s1 ((k1.gpr (by decide)).trans h11) (lt := decide (i < j.toNat))
    (by rw [k1.gpr (by decide), k1.gpr (by decide), hcmp])) fun s2 ⟨⟨hm2, hdx, h9, hdi2⟩, k2⟩ => ?_
  have k12 := k1.trans k2
  refine WP.mono (putEnd_ok s2 (ea_cJ s2 ((k12.gpr (by decide)).trans hbp) ((k12.gpr (by decide)).trans hax))
    (by rw [k12.2.2]; exact ⟨_, hw, coeff_contains _ hj⟩)) fun s3 ⟨hm3, k3⟩ => ⟨?_, ?_, (k12.trans k3).mono (by decide)⟩
  swap
  · rw [hm3, hm2, hm1]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (coeff_contains _ hi)).writeW
      (List.mem_singleton_self _) _ (coeff_contains _ hj)
  rw [k1.gpr (by decide)] at h9 hdi2
  rw [k1.gpr (by decide)] at hdx
  have hc : ∀ k < 256, coeffAt s3.mem p k =
      if j.toNat = k then sgnW (decide (i < j.toNat)) ((s.gpr .r9).getLsbD 0)
      else if i = k then zw (ofInt c[j.toNat]!) else zw (ofInt c[k]!) := fun k hk => by
    rw [hm3, hm2, hm1, hdx, coeffAt_writeW _ _ hk hj, coeffAt_writeW _ _ hk hi, ← coeffAt_eq, hst _ hj, hst k hk]
  rw [k3.gpr (by decide), k3.gpr (by decide), hdi2, h9]
  by_cases hij : i < j.toNat
  · have e : bStep τ h (c, i) j = (c, i) := by
      unfold bStep; rw [ifT (show (c, i).2 < n from hi), ifT hij]
    rw [e]
    simp only [decide_eq_true hij, ↓reduceIte]
    refine ⟨hdi, fun k hk => ?_, trivial⟩
    rw [hc k hk, decide_eq_true hij]
    by_cases ej : j.toNat = k
    · subst ej; rw [ifT rfl, hz _ (Nat.le_of_lt hij) hk]; rfl
    · rw [ifF ej]
      by_cases ei : i = k
      · subst ei; rw [ifT rfl, hz _ (Nat.le_of_lt hij) hj, hz _ (Nat.le_refl _) hk]
      · rw [ifF ei]
  · have e : bStep τ h (c, i) j = ((c.set! i c[j.toNat]!).set! j.toNat (if h.getD (i + τ - 256) false then -1 else 1), i + 1) := by
      unfold bStep; rw [ifT (show (c, i).2 < n from hi), ifF hij]
    rw [e]
    simp only [decide_eq_false hij, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_self]
    refine ⟨by rw [hdi]; exact ofNat64_succ (by omega_using [hi]), fun k hk => ?_, trivial⟩
    rw [hc k hk, decide_eq_false hij, ipoly_set!_get _ _ hk, ipoly_set!_get _ _ hk]
    by_cases ej : j.toNat = k
    · rw [ifT ej, ifT ej, sgn_word, hsg]
    · rw [ifF ej, ifF ej]
      by_cases ei : i = k
      · rw [ifT ei, ifT ei]
      · rw [ifF ei, ifF ei]

end VG.Proof.MlDsa.X86_64.Sample

end

end

/-!
# ML-DSA on x86-64: `vg_mldsa_sample_in_ball`, correctness

The function runs in pieces: the prologue (`J0`), the sponge that absorbs `c̃`
(`J4`), the zeroing of `c` (`ZDone`), and the loop. Iteration `t` of the loop
starts from `BAt σ o M t`: with the polynomial and `i` that `bFold` computes
from the first `t` bytes after the sign bits, and the sign bits not yet used in
`r9` (`W σ`, the first 8 bytes as a `u64`, shifted right once per coefficient
set). It runs over the first 128 of those bytes, which are in the state, and,
only if they set too few coefficients, over the other 136 of the 264
(`more_ok`). Either way, `c` and `i` are then those of all 264 bytes (`BEnd`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q H IPoly n toRq)
open VG.Proof.MlDsa (PolyIs ballParams)
open VG.Spec.Sha3 (bytesAt)

/-- `τ`, the `u32` argument in `edx`. -/
abbrev tauOf (s : State) : Nat := ((s.gpr .rdx).setWidth 32).toNat

/-- `vg_mldsa_sample_in_ball(ctilde = rdi, len = rsi, tau = edx, c = rcx, scratch = r8) -> eax`,
with 16 bytes of stack below `rsp`. -/
def sbK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩] ∧ s.wr = [pR (s.gpr .rcx), ⟨s.gpr .r8, 2048⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ (pR (s.gpr .rcx)) ∧
    Region.Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ ⟨s.gpr .r8, 2048⟩ ∧
    (pR (s.gpr .rcx)).Disjoint ⟨s.gpr .r8, 2048⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ ∧ (retR s).Disjoint (pR (s.gpr .rcx)) ∧
    (retR s).Disjoint ⟨s.gpr .r8, 2048⟩ ∧
    (below (s.gpr .rsp) 16).Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ ∧
    (below (s.gpr .rsp) 16).Disjoint (pR (s.gpr .rcx)) ∧
    (below (s.gpr .rsp) 16).Disjoint ⟨s.gpr .r8, 2048⟩ ∧ (s.gpr .r8).toNat + 2048 ≤ 2 ^ 64 ∧
    ((s.gpr .rsi).toNat, tauOf s) ∈ ballParams
  post s s' :=
    (s'.gpr .rax).setWidth 32 =
        (if (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256 then 1 else 0) ∧
      ((ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256 →
        PolyIs s'.mem (s.gpr .rcx) (toRq (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).1))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    (s₁.gpr .rdx).setWidth 32 = (s₂.gpr .rdx).setWidth 32 ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    bytesAt s₁.mem (s₁.gpr .rdi) (s₁.gpr .rsi).toNat = bytesAt s₂.mem (s₂.gpr .rdi) (s₂.gpr .rsi).toNat

theorem readW64_getLsbD (m : Mem) (a : Addr) {k : Nat} (hk : k < 64) :
    (m.readW a 64).getLsbD k = (m (a + BitVec.ofNat 64 (k / 8))).getLsbD (k % 8) := by
  rw [← Mem.extractLsb'_read m a (n := 8) (j := k / 8) (by omega_arith), BitVec.getLsbD_extractLsb']
  simp only [Mem.readW, BitVec.getLsbD_setWidth, show k % 8 < 8 by omega_arith, decide_true, Bool.true_and, hk]
  congr 1; omega_arith

/-- The `u64` at `p`, from the bytes there. -/
theorem readW_leNat (m : Mem) (p : Addr) (L : List Byte) (h : ∀ k < 8, m (p + BitVec.ofNat 64 k) = L.getD k 0) :
    m.readW p 64 = BitVec.ofNat 64 (leNat (L.take 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [readW64_getLsbD m p hk, h _ (by omega_arith), BitVec.getLsbD_ofNat, testBit_leNat, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega_arith)]
  simp [hk]

namespace Ball

theorem ballParams_le {len τ : Nat} (h : (len, τ) ∈ ballParams) : len ≤ 64 ∧ 39 ≤ τ ∧ τ ≤ 60 := by
  simp only [ballParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  omega_arith

/-- The call. -/
abbrev spOf (σ : State) : Sp :=
  ⟨σ.gpr .rdi, (σ.gpr .rsi).toNat, σ.gpr .r8, σ.gpr .rcx, BitVec.setWidth 64 ((σ.gpr .rdx).setWidth 32)⟩

/-- The call, after `bSetup`: the position in the state's output in the parameter register. -/
abbrev spQ (σ : State) : Sp := {spOf σ with prm := 136}

/-- `c̃`. -/
abbrev B (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdi) (σ.gpr .rsi).toNat

/-- The XOF output. -/
abbrev X (σ : State) : List Byte := H (B σ) 272

/-- The first `i`. -/
abbrev i0 (σ : State) : Nat := 256 - tauOf σ

/-- The sign bits, as a `u64`. -/
abbrev W (σ : State) : BitVec 64 := BitVec.ofNat 64 (leNat ((X σ).take 8))

/-- The polynomial and `i` after `t` iterations. -/
abbrev St (σ : State) (t : Nat) : IPoly × Nat :=
  bFold (tauOf σ) (signs (X σ)) (Vector.replicate n 0, i0 σ) (((X σ).drop 8).take t)

section
variable {σ : State} (hp : sbK.pre σ)
include hp

theorem params : (σ.gpr .rsi).toNat ≤ 64 ∧ 39 ≤ tauOf σ ∧ tauOf σ ≤ 60 :=
  ballParams_le hp.2.2.2.2.2.2.2.2.2.2.2.2

theorem spOk : SpOk (spOf σ) σ :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
    by show (σ.gpr .rsi).toNat < 2 ^ 64; have := (params hp).1; omega_arith⟩

theorem qOk : SpOk (spQ σ) σ :=
  have h := spOk hp
  ⟨h.rd, h.wr, h.sd_a, h.sd_scr, h.a_scr, h.ret_sd, h.ret_a, h.ret_scr, h.stk_sd, h.stk_a, h.stk_scr, h.scr_end, h.len_lt⟩

theorem pro_ok : WP isa (.block (pro .r8 .rcx (.reg .rdx) (.reg .rsi))) σ fun s =>
    J0 (spOf σ) σ s ∧ Spec.Sha3.stateAt s.mem (σ.gpr .r8) = Spec.Sha3.stateAt σ.mem (σ.gpr .r8) := by
  refine WP.mono (WP.keep [.rbx, .r15, .r12, .rcx, .r8] (Q := fun s =>
      s.mem = ((σ.mem.writeW ((spOf σ).at' 2024) (σ.gpr .rbx)).writeW ((spOf σ).at' 2032) (σ.gpr .r15)).writeW
        ((spOf σ).at' 2040) (σ.gpr .r12) ∧ s.gpr .rbx = σ.gpr .r8 ∧ s.gpr .r15 = σ.gpr .rcx ∧
        s.gpr .r12 = BitVec.setWidth 64 ((σ.gpr .rdx).setWidth 32) ∧
        s.gpr .rcx = σ.gpr .rdi ∧ s.gpr .r8 = σ.gpr .rsi)
    (by unfold pro; xrun [inScrσ (spOk hp) (a := 2024) (n := 8) (by omega_arith),
      inScrσ (spOk hp) (a := 2032) (n := 8) (by omega_arith), inScrσ (spOk hp) (a := 2040) (n := 8) (by omega_arith)])
    (by decide)) fun s ⟨⟨hm, hbx, hbp, h12, hcx, h8⟩, k⟩ =>
      ⟨pro_J0 hm hbx hbp h12 hcx (by rw [h8]; simp) k, ?_⟩
  have hf : Frame [⟨(spOf σ).at' 2024, 24⟩] σ.mem s.mem := by
    rw [hm]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))
  exact Proof.Sha3.stateAt_congr fun j hj => hf.bytes (R := ⟨σ.gpr .r8, 200⟩) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint _ (by decide) (by decide)) (show (200 : Nat) ≤ 2 ^ 64 by decide) hj

omit hp in
theorem X_length : (X σ).length = 272 := H_length _ _

omit hp in
theorem St_le (t : Nat) : (St σ t).2 ≤ 256 := bFold_le (by simp) _

omit hp in
theorem St_ge (t : Nat) : i0 σ ≤ (St σ t).2 :=
  bFold_ge (τ := tauOf σ) (h := signs (X σ)) (Vector.replicate n 0, i0 σ) _

omit hp in
/-- The coefficients from `i` on are still 0. -/
theorem St_zero (t : Nat) : ∀ k, (St σ t).2 ≤ k → k < 256 → (St σ t).1[k]! = 0 :=
  bFold_zero _ fun k _ hk => by
    rw [getElem!_pos _ k (by simp only [n]; exact hk), Vector.getElem_replicate]

omit hp in
theorem take_succ'' (L : List Byte) {i : Nat} (h : i < L.length) : L.take (i + 1) = L.take i ++ [L.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

omit hp in
theorem St_succ {t : Nat} (ht : t < 264) :
    St σ (t + 1) = bStep (tauOf σ) (signs (X σ)) (St σ t) ((X σ).getD (8 + t) 0) := by
  simp only [St]
  rw [take_succ'' _ (by rw [List.length_drop, X_length]; exact ht), bFold_snoc, List.getD_eq_getElem?_getD,
    List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- The sign bit of `i`. -/
theorem sign_bit {i : Nat} (hi0 : i0 σ ≤ i) (hi : i < 256) :
    (W σ >>> (i - i0 σ)).getLsbD 0 = (signs (X σ)).getD (i + tauOf σ - 256) false := by
  have ht := (params hp).2
  simp only [i0] at hi0
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero, signs_getD, BitVec.getLsbD_ofNat,
    show i - (256 - tauOf σ) = i + tauOf σ - 256 by omega_arith,
    decide_eq_true (show i + tauOf σ - 256 < 64 by omega_arith), Bool.true_and]

omit hp in
theorem X_eq : X σ = Spec.Sha3.squeezeFrom 136 (padded 136 Spec.Sha3.shakeSuffix (B σ)) 0 272 := H_eq _ _

omit hp in
/-- The first 136 bytes of the output are the state's. -/
theorem state_getD {m : Mem} {p : Addr} (h : Spec.Sha3.stateAt m p = padded 136 Spec.Sha3.shakeSuffix (B σ)) {j : Nat}
    (hj : j < 136) : m (p + BitVec.ofNat 64 j) = (X σ).getD j 0 := by
  have hl : j < (X σ).length := by rw [X_length]; exact Nat.lt_trans hj (by decide)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [X_eq]
  rw [Proof.Sha3.squeezeFrom_getElem (by decide) (by decide) _ (Nat.lt_trans hj (by decide)), Nat.zero_add,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  rw [← h]
  show _ = Proof.Sha3.byteOf (Spec.Sha3.stateAt m p) j
  rw [Proof.Sha3.byteOf_stateAt _ _ (Nat.lt_trans hj (by decide))]

/-! ## The zeroing, and the setup of the loop -/

/-- After the zeroing. -/
structure ZDone (σ s : State) : Prop where
  env : Env (spOf σ) σ s
  state : Spec.Sha3.stateAt s.mem (σ.gpr .r8) = padded 136 Spec.Sha3.shakeSuffix (B σ)
  st : CStored s.mem (σ.gpr .rcx) (Vector.replicate n 0)

theorem zero_ok {s : State} (h : J4 136 (spOf σ) σ s) : WP isa bZero s (ZDone σ) := by
  have hp' := spOk hp
  refine WP.mono (bZero_ok s h.env.r15 (by rw [h.env.wr, hp.2.1]; simp)) fun s' ⟨k, hf, hst⟩ =>
    ⟨h.env.poly hp' hf (k.mono (by decide)), ?_, hst⟩
  rw [← h.st]
  exact Proof.Sha3.stateAt_congr fun j hj => hf.bytes (by simpa using (hp'.a_scr.sub_right (sub_scr0 (n := 200) (by decide))).symm)
    (by show (200 : Nat) ≤ 2 ^ 64; decide) hj

/-- At the start of iteration `t`, of a loop over the bytes up to `M`, with byte `t` at offset `o + t`. -/
structure BAt (σ : State) (o M t : Nat) (s : State) : Prop where
  env : Env (spQ σ) σ s
  buf : ∀ j < M, t ≤ j → s.mem ((spQ σ).at' (o + j)) = (X σ).getD (8 + j) 0
  stream : M = 128 → SpongeStream.Stream 136 136 (spQ σ) σ 136 s
  rsi : s.gpr .rsi = (spQ σ).at' (o + t)
  rdi : s.gpr .rdi = BitVec.ofNat 64 (St σ t).2
  r9 : s.gpr .r9 = W σ >>> ((St σ t).2 - i0 σ)
  rcx : s.gpr .rcx = BitVec.ofNat 64 (M - t)
  r11 : s.gpr .r11 = 0
  st : CStored s.mem (σ.gpr .rcx) (St σ t).1

omit hp in
/-- The pointer, the count and the zero of a loop. -/
theorem args_ok {s : State} {off count : Nat} (ho : off < 2 ^ 31) (hc : count < 2 ^ 31) (hb : s.gpr .rbx = σ.gpr .r8) :
    WP isa (.block (bArgs off count)) s fun s' => (s'.mem = s.mem ∧ s'.gpr .rsi = (spQ σ).at' off ∧
      s'.gpr .rcx = BitVec.ofNat 64 count ∧ s'.gpr .r11 = 0) ∧ Keep [.rsi, .rcx, .r11] s s' := by
  refine WP.keep _ ?_ (by rfl)
  unfold bArgs
  xrun [hb, sx_ofNat ho]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [hc]

theorem setup_ok {s : State} (h : ZDone σ s) : WP isa (.block (bSetup ++ bArgs 8 128)) s (BAt σ 8 128 0) := by
  have hp' := spOk hp
  have ht := (params hp).2
  have hr : InRegions (s.rd ++ s.wr) (σ.gpr .r8) 8 := by
    have := inScrRd hp' h.env (a := 0) (n := 8) (by decide)
    simpa using this
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.r9, .rdi, .r12] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .r9 = s.mem.readW (σ.gpr .r8) 64 ∧ s'.gpr .rdi = BitVec.ofNat 64 (i0 σ) ∧ s'.gpr .r12 = 136) (by
        unfold bSetup
        xrun [h.env.rbx, h.env.r12, hr, sw32_64]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, show (256 : BitVec 32).toNat = 256 from rfl]
        have := ((σ.gpr .rdx).setWidth 32).isLt
        simp only [i0, tauOf] at ht ⊢
        omega_arith) (by decide)) fun s1 ⟨⟨hm1, h91, hdi1, h12⟩, k1⟩ => ?_
  refine WP.mono (args_ok (by decide) (by decide) ((k1.gpr (by decide)).trans h.env.rbx))
    fun s2 ⟨⟨hm2, hsi, hcx, h11⟩, k2⟩ => ?_
  have m2 : s2.mem = s.mem := hm2.trans hm1
  have hst : Spec.Sha3.stateAt s2.mem (σ.gpr .r8) = padded 136 Spec.Sha3.shakeSuffix (B σ) := by rw [m2]; exact h.state
  have hSt : St σ 0 = (Vector.replicate n 0, i0 σ) := rfl
  refine ⟨SpongeStream.env_param h.env m2 ((k1.trans k2).mono (by decide)) ((k2.gpr (by decide)).trans h12),
    fun j hj _ => state_getD hst (j := 8 + j) (by omega_using [hj]), fun _ => ⟨by decide, fun d => ?_⟩, hsi,
    (k2.gpr (by decide)).trans hdi1, ?_, hcx, h11, by rw [m2, hSt]; exact h.st⟩
  · show Spec.Sha3.squeezeFrom 136 (Spec.Sha3.stateAt s2.mem (σ.gpr .r8)) 136 d = _
    rw [hst]
  · rw [k2.gpr (by decide), h91, hSt, Nat.sub_self, BitVec.ushiftRight_zero]
    exact readW_leNat _ _ _ fun k hk => state_getD h.state (by omega_using [hk])

/-! ## The loop -/

abbrev bBody : Prog isa := .seq (.block bLoad) (.seq (.block bPut) (.block (rbStepEnd 1)))

theorem bat_rd {o M t : Nat} {s : State} (ho : o + M ≤ 2008) (ht : t < M) (h : BAt σ o M t s) :
    InRegions (s.rd ++ s.wr) (s.gpr .rsi) 1 := by
  rw [h.rsi]; exact inScrRd (qOk hp) h.env (by omega_using [ho, ht])

/-- An iteration, from `BAt`. -/
theorem bat_step {o M t : Nat} {s : State} (ho' : o + M ≤ 2008) (hM : M ≤ 264) (ht : t < M)
    (hi : (St σ t).2 < 256) (h : BAt σ o M t s) :
    WP isa bBody s fun s' => BAt σ o M (t + 1) s' ∧ s'.zf = some (decide (256 ≤ (St σ (t + 1)).2 ∨ t + 1 = M)) := by
  have hp' := qOk hp
  have hw : pR (σ.gpr .rcx) ∈ s.wr := by rw [h.env.wr, hp.2.1]; simp
  have hge := St_ge (σ := σ) t
  have h1 := St_le (σ := σ) (t + 1)
  have hb : s.mem (s.gpr .rsi) = (X σ).getD (8 + t) 0 := by rw [h.rsi]; exact h.buf t ht (Nat.le_refl _)
  refine WP.seq (WP.mono (bLoad_ok s (bat_rd hp ho' ht h)) fun s1 ⟨⟨hax, hm1⟩, k1⟩ => ?_)
  rw [hb] at hax
  refine WP.seq (WP.mono (bPut_ok s1 (p := σ.gpr .rcx) (c := (St σ t).1) (i := (St σ t).2) (τ := tauOf σ)
    (h := signs (X σ)) ((k1.gpr (by decide)).trans h.env.r15) ((k1.gpr (by decide)).trans h.rdi) hax
    ((k1.gpr (by decide)).trans h.r11) hi (by rw [k1.2.2]; exact hw) (by rw [hm1]; exact h.st) (St_zero t)
    (by rw [k1.gpr (by decide), h.r9]; exact sign_bit hp hge hi)) fun s2 ⟨⟨hdi2, hst2, h92⟩, hf2, k2⟩ => ?_)
  rw [← St_succ (by omega_using [ht, hM])] at hdi2 hst2 h92
  have k12 := k1.trans k2
  refine WP.mono (rbStepEnd_ok (u := 1) (c := M - t) (a := (St σ (t + 1)).2) (by decide) (by omega_using [ht])
    (by omega_using [hM]) (by omega_using [h1]) s2 hdi2 ((k12.gpr (by decide)).trans h.rcx))
    fun s3 ⟨⟨hsi, hcx, hdi3, hm3, hz⟩, k3⟩ => ?_
  have hf : Frame [pR (σ.gpr .rcx)] s.mem s3.mem := by rw [hm3, ← hm1]; exact hf2
  have k := k12.trans k3
  refine ⟨⟨h.env.poly hp' hf (k.mono (by decide)), fun j hj hj' => ?_, fun e => (h.stream e).frame hf
      (by simpa using (hp'.a_scr.sub_right (sub_scr0 (n := 200) (by decide))).symm),
    by rw [hsi, k12.gpr (by decide), h.rsi, at_add, Nat.add_assoc], hdi3.trans hdi2, ?_,
    by rw [hcx, Nat.sub_sub], (k.gpr (by decide)).trans h.r11, by rw [hm3]; exact hst2⟩, ?_⟩
  · rw [← h.buf j hj (Nat.le_of_succ_le hj')]
    have := hf.bytes (R := ⟨(spQ σ).at' (o + j), 1⟩) (by simpa using (a_scr' hp' (a := o + j) (n := 1) (by omega_using [hj, ho'])).symm)
      (by show (1 : Nat) ≤ 2 ^ 64; decide) (i := 0) Nat.zero_lt_one
    simpa using this
  · rw [k3.gpr (by decide), h92, k1.gpr (by decide), h.r9]
    have hs : (St σ (t + 1)).2 = (St σ t).2 ∨ (St σ (t + 1)).2 = (St σ t).2 + 1 := by
      rw [St_succ (by omega_using [ht, hM])]; exact bStep_snd _ _
    rcases hs with e | e
    · rw [ifT e, e]
    · rw [ifF (by omega_arith), e, ← BitVec.shiftRight_add, show (St σ t).2 + 1 - i0 σ = (St σ t).2 - i0 σ + 1 by omega_using [hge]]
  · rw [hz]
    exact congrArg some (decide_eq_decide.mpr (by omega_using [ht]))

/-- When a loop ends. -/
structure BDone (σ : State) (o M t : Nat) (s : State) : Prop extends BAt σ o M t s where
  le : t ≤ M
  fin : t = M ∨ (St σ t).2 = 256

theorem loop_ok {o M t : Nat} {s : State} (ho : o + M ≤ 2008) (hM : M ≤ 264) (ht : t < M) (hi : (St σ t).2 < 256)
    (h : BAt σ o M t s) : WP isa bLoop s fun s' => ∃ t', BDone σ o M t' s' := by
  refine WP.loop (M := isa) (fun n s => ∃ t, n = M - t ∧ t < M ∧ (St σ t).2 < 256 ∧ BAt σ o M t s) ?_ (M - t) s
    ⟨t, rfl, ht, hi, h⟩
  rintro n s ⟨t, rfl, ht, hi, h⟩
  refine WP.mono (bat_step hp ho hM ht hi h) fun s' ⟨h', hz⟩ => ?_
  have hev : isa.eval .ne s' = some (!decide (256 ≤ (St σ (t + 1)).2 ∨ t + 1 = M)) := congrArg (Option.map (!·)) hz
  have hle := St_le (σ := σ) (t + 1)
  by_cases hl : 256 ≤ (St σ (t + 1)).2 ∨ t + 1 = M
  · exact .inl ⟨by rw [hev, decide_eq_true hl]; rfl, t + 1, h', ht, by omega_using [hl, hle]⟩
  · exact .inr ⟨by rw [hev, decide_eq_false hl]; rfl, M - (t + 1), by omega_using [ht], t + 1, rfl, by omega_using [hl, ht],
      by omega_using [hl], h'⟩

/-! ## The continuation and the end -/

/-- When all the coefficients that the 264 bytes set are set. -/
structure BEnd (σ s : State) : Prop where
  env : Env (spQ σ) σ s
  rdi : s.gpr .rdi = BitVec.ofNat 64 (St σ 264).2
  st : CStored s.mem (σ.gpr .rcx) (St σ 264).1

omit hp in
theorem done {o M t : Nat} {s : State} (h : BDone σ o M t s) (hM : M ≤ 264) (he : M = 264 ∨ (St σ t).2 = 256) :
    BEnd σ s := by
  have e : St σ 264 = St σ t := by
    by_cases hf : (St σ t).2 = 256
    · have hle := h.le
      have : ((X σ).drop 8).take 264 = ((X σ).drop 8).take t ++ (((X σ).drop 8).take 264).drop t := by
        conv => lhs; rw [← List.take_append_drop t (((X σ).drop 8).take 264)]
        rw [List.take_take, Nat.min_eq_left (Nat.le_trans hle hM)]
      simp only [St] at hf ⊢
      rw [this, bFold_append, bFold_full hf]
    · rw [(h.fin.resolve_right hf).trans (he.resolve_right hf)]
  exact ⟨h.env, e ▸ h.rdi, e ▸ h.st⟩

omit hp in
/-- Whether all the coefficients are set. -/
theorem cmp_ok {o M t : Nat} {s : State} (h : BDone σ o M t s) : WP isa (.block [.alu .cmp .rdi (.imm 256)]) s fun s' =>
    BDone σ o M t s' ∧ s'.cf = some (decide ((St σ t).2 < 256)) := by
  have hle := St_le (σ := σ) t
  refine WP.mono (cmpRdi_ok s) fun s' ⟨hc, hm, hg, hrd, hwr⟩ => ⟨⟨⟨h.env.keep hm ⟨fun r _ => by rw [hg], hrd, hwr⟩,
    by rw [hm]; exact h.buf, fun e => (h.stream e).mem_eq hm, by rw [hg]; exact h.rsi, by rw [hg]; exact h.rdi,
    by rw [hg]; exact h.r9, by rw [hg]; exact h.rcx, by rw [hg]; exact h.r11, by rw [hm]; exact h.st⟩, h.le, h.fin⟩, ?_⟩
  rw [hc, h.rdi, ofNat64_toNat (by omega_using [hle])]

/-- While it squeezes: `i` and the sign bits saved. -/
structure Sv (σ s : State) : Prop where
  env : Env (spQ σ) σ s
  i : s.mem.readW ((spQ σ).at' 2016) 64 = BitVec.ofNat 64 (St σ 128).2
  w : s.mem.readW ((spQ σ).at' 2008) 64 = W σ >>> ((St σ 128).2 - i0 σ)
  st : CStored s.mem (σ.gpr .rcx) (St σ 128).1

theorem save_ok {o : Nat} {s : State} (h : BDone σ o 128 128 s) : WP isa (.block bSave) s fun s' =>
    Sv σ s' ∧ SpongeStream.Stream 136 136 (spQ σ) σ 136 s' := by
  have hp' := qOk hp
  have he := h.env
  refine WP.mono (WP.keep [] (Q := fun s' => s'.mem = (s.mem.writeW ((spQ σ).at' 2016) (s.gpr .rdi)).writeW
      ((spQ σ).at' 2008) (s.gpr .r9))
    (by unfold bSave; xrun [he.rbx, inScr hp' he (a := 2016) (n := 8) (by decide), inScr hp' he (a := 2008) (n := 8) (by decide)])
    (by decide)) fun s' ⟨hm, hk⟩ => ?_
  have hf : Frame [⟨(spQ σ).at' 2008, 16⟩] s.mem s'.mem := by
    rw [hm]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))
  refine ⟨⟨Env.call hp' he (rs := [⟨(spQ σ).at' 2008, 16⟩]) (fun r hr => ?_) hk.2.1 hk.2.2 (fun r _ => hk.gpr (by simp))
      (hf.mono (fun _ h => by simp only [List.mem_singleton] at h; subst h; simp)), ?_, ?_, h.st.frame hf ?_⟩,
    (h.stream rfl).frame hf ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by decide)
  · have hw := ((Frame.refl [⟨(spQ σ).at' 2008, 8⟩] (s.mem.writeW ((spQ σ).at' 2016) (s.gpr .rdi))).writeW
      (List.mem_singleton_self _) (s.gpr .r9) (Region.contains_self _ _))
    rw [hm, hw.readW (Region.contains_self _ _) (by simpa using (disj_scr (P := spQ σ) (a := 2008) (n := 8) (b := 2016) (m := 8)
      (by decide) (by decide)).symm) (by decide), Mem.readW_writeW_self64]
    exact h.rdi
  · rw [hm, Mem.readW_writeW_self64]; exact h.r9
  · simpa using a_scr' hp' (a := 2008) (n := 16) (by decide)
  · simpa using disj_scr0 (P := spQ σ) (n := 200) (b := 2008) (m := 16) (by decide) (by decide)

/-- The bytes of the second squeeze. -/
structure Mr (σ s : State) : Prop extends Sv σ s where
  out : bytesAt s.mem ((spQ σ).at' 976) 136 = Spec.Sha3.squeezeFrom 136 (padded 136 Spec.Sha3.shakeSuffix (B σ)) 136 136

theorem more_ok (Q : Proof.Sha3.X86_64.Permutation) {s : State} (h : Sv σ s) (hs : SpongeStream.Stream 136 136 (spQ σ) σ 136 s) :
    WP isa (squeezeMore Q.callee 136 976 136) s (Mr σ) := by
  have hp' := qOk hp
  refine WP.mono (SpongeStream.more_ok hp' Q (rate := 136) (offset := 976) (len := 136) (done := 136)
    (.inl rfl) (by decide) rfl (by decide) h.env hs) fun s2 ⟨he2, hout2, hf2⟩ => ⟨⟨he2, ?_, ?_, ?_⟩, hout2⟩
  all_goals
    change Frame [⟨(spQ σ).scr, 200⟩, ⟨(spQ σ).at' (840 + 136), 136⟩,
      ⟨(spQ σ).at' 200, 640⟩, below (σ.gpr .rsp) 16] s.mem s2.mem at hf2
  · rw [hf2.readW (Region.contains_self _ _) (SpongeStream.more_word_apart hp' (done := 136) (len := 136) (k := 2016)
      (by decide) (by decide) (by decide)) (by decide)]
    exact h.i
  · rw [hf2.readW (Region.contains_self _ _) (SpongeStream.more_word_apart hp' (done := 136) (len := 136) (k := 2008)
      (by decide) (by decide) (by decide)) (by decide)]
    exact h.w
  · exact h.st.frame hf2 (SpongeStream.more_poly_apart hp' (done := 136) (len := 136) (by decide))

theorem resume_ok {s : State} (h : Mr σ s) : WP isa (.block (bRestore ++ bArgs 976 136)) s (BAt σ 848 264 128) := by
  have hp' := qOk hp
  have he := h.env
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.rdi, .r9] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = s.mem.readW ((spQ σ).at' 2016) 64 ∧ s'.gpr .r9 = s.mem.readW ((spQ σ).at' 2008) 64)
    (by unfold bRestore; xrun [he.rbx, inScrRd hp' he (a := 2016) (n := 8) (by decide),
      inScrRd hp' he (a := 2008) (n := 8) (by decide)]) (by decide)) fun s1 ⟨⟨hm1, hdi, h9⟩, k1⟩ => ?_
  refine WP.mono (args_ok (σ := σ) (by decide) (by decide) ((k1.gpr (by decide)).trans he.rbx))
    fun s2 ⟨⟨hm2, hsi, hcx, h11⟩, k2⟩ => ?_
  have m2 : s2.mem = s.mem := hm2.trans hm1
  refine ⟨he.keep m2 ((k1.trans k2).mono (by decide)), fun j hj hj' => ?_, fun e => absurd e (by decide), hsi,
    ((k2.gpr (by decide)).trans hdi).trans h.i, ((k2.gpr (by decide)).trans h9).trans h.w, hcx, h11, by rw [m2]; exact h.st⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj'
  have hk : k < 136 := by omega_using [hj]
  have hb := congrArg (fun L => L.getD k 0) h.out
  rw [MlKem.bytesAt_getD _ _ hk, at_add] at hb
  rw [m2, show 848 + (128 + k) = 976 + k by omega_using [], hb, X_eq, show 272 = 136 + 136 from rfl,
    SpongeStream.squeeze_append (by decide) (by decide), Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [Proof.Sha3.length_squeezeFrom (by decide) (by decide)]; omega_using []),
    Proof.Sha3.length_squeezeFrom (by decide) (by decide), show 8 + (128 + k) - 136 = k by omega_using []]

theorem cont_ok (Q : Proof.Sha3.X86_64.Permutation) {o t : Nat} {s : State} (h : BDone σ o 128 t s) (hi : (St σ t).2 < 256) :
    WP isa (bMore Q.callee) s fun s' => ∃ t', BDone σ 848 264 t' s' := by
  obtain rfl : t = 128 := h.fin.resolve_right (Nat.ne_of_lt hi)
  exact WP.seq (WP.mono (save_ok hp h) fun _ ⟨h1, hs⟩ => WP.seq (WP.mono (more_ok hp Q h1 hs) fun _ h2 =>
    WP.seq (WP.mono (resume_ok hp h2) fun _ h3 => loop_ok hp (by decide) (by decide) (by decide) hi h3)))

theorem rest_ok (Q : Proof.Sha3.X86_64.Permutation) {t : Nat} {s : State} (h : BDone σ 8 128 t s ∧ s.cf = some (decide ((St σ t).2 < 256))) :
    WP isa (.ite .b (bMore Q.callee) (.block [])) s (BEnd σ) := by
  have hle := St_le (σ := σ) t
  refine WP.ite (decide ((St σ t).2 < 256)) h.2 (fun hb => ?_) (fun hb => ?_)
  · exact WP.mono (cont_ok hp Q h.1 (of_decide_eq_true hb)) fun _ ⟨t', h'⟩ => done h' (by decide) (.inl rfl)
  · exact WP.block_nil (done h.1 (by decide) (.inr (by have := of_decide_eq_false hb; omega_using [this, hle])))

/-- The end: the postcondition and the calling convention. -/
theorem end_ok {s : State} (h : BEnd σ s) :
    WP isa (.block (retJ ++ epi)) s fun s' => sbK.post σ s' ∧ gprPreserved σ s' := by
  have hL : St σ 264 = ballFold (tauOf σ) (X σ) := by
    simp only [St, ballFold, i0]; rw [List.take_of_length_le (by rw [List.length_drop, X_length])]
  refine WP.mono (retEpi_ok (qOk hp) h.env h.rdi (St_le 264)) fun s' ⟨hax, hm, hg⟩ => ⟨⟨?_, fun hf => ?_⟩, hg⟩
  · rw [hax, hL]
  · rw [hm]
    have hst := h.st
    rw [hL] at hst
    refine polyIs_of_coeffAt fun i hi => ?_
    rw [hst i hi, getElem!_pos _ i hi, getElem!_pos _ i hi]
    simp only [toRq, Vector.getElem_map]

omit hp in
theorem i0_lt (hp : sbK.pre σ) : (St σ 0).2 < 256 := by
  have := (params hp).2
  show 256 - tauOf σ < 256
  omega_using [this]

end

end Ball

/-- What holds of every instruction of the sponge's functions over `K`, and of `vg_mldsa_sample_in_ball` with these
empty, holds of every instruction of it over `K`. -/
theorem sampleInBall_allInstrs {K : Impl.Sha3.X86_64.Stream.Callee} {f : Instr → Bool}
    (h : (Impl.Sha3.X86_64.Stream.absorbWith K).allInstrs f = true ∧
      (Impl.Sha3.X86_64.Stream.padWith K).allInstrs f = true ∧
      (Impl.Sha3.X86_64.Stream.squeezeWith K).allInstrs f = true)
    (h0 : (Impl.MlDsa.X86_64.Sample.sampleInBall Proof.Sha3.X86_64.hole).allInstrs f = true) :
    (Impl.MlDsa.X86_64.Sample.sampleInBall K).allInstrs f = true := by
  simp only [Impl.MlDsa.X86_64.Sample.sampleInBall, ballFrom, absorbed, bMore, squeezeMore, Impl.Sha3.X86_64.Stream.absorbCall,
    Impl.Sha3.X86_64.Stream.padCall, Impl.Sha3.X86_64.Stream.squeezeCall, Code.allInstrs.eq_2, Code.allInstrs.eq_3,
    Code.allInstrs.eq_5, Bool.and_eq_true] at h0 ⊢
  simp only [h0, h, and_self]

theorem sampleInBall_nosp (Q : Proof.Sha3.X86_64.Permutation) :
    NoSp (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee) := by
  have of {c : Prog isa} (h : NoSp c) : c.allInstrs (fun i => !Taint.clobbers i .rsp) = true := by
    rw [Code.allInstrs_eq, List.all_eq_true]; intro i hi; simp [h i hi]
  have h := sampleInBall_allInstrs ⟨of (absorbWith_nosp Q), of (Proof.Sha3.X86_64.Instances.pad_nosp Q),
    of (Proof.Sha3.X86_64.Instances.squeeze_nosp Q)⟩ (by decide +kernel)
  rw [Code.allInstrs_eq] at h
  intro i hi; simpa using List.all_eq_true.mp h i hi

theorem sampleInBall_noTouch (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee).allInstrs (fun i => !touchesMxcsr i) = true :=
  sampleInBall_allInstrs (Proof.Sha3.X86_64.Instances.sponge_noTouch Q) (by decide +kernel)

theorem sampleInBall_noMx (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee).allInstrs (fun i => !loadsMxcsr i) = true :=
  sampleInBall_allInstrs (Proof.Sha3.X86_64.Instances.sponge_noMx Q) (by decide +kernel)

theorem sampleInBall_ctl (Q : Proof.Sha3.X86_64.Permutation) :
    ctlOk (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee) = true :=
  ctlOk_of_noLoad (sampleInBall_noMx Q)

theorem sampleInBall_spSafe (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee).allInstrs (fun i => !isa.writesSp i) = true :=
  have ⟨ha, hp, hs⟩ := Proof.Sha3.X86_64.Instances.sponge_spSafe Q
  sampleInBall_allInstrs ⟨Code.allInstrs_of_all ha, Code.allInstrs_of_all hp, Code.allInstrs_of_all hs⟩
    (by decide +kernel)

theorem sampleInBall_depth (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee).depth = 2 := by
  simp only [Impl.MlDsa.X86_64.Sample.sampleInBall, ballFrom, absorbed, bMore, squeezeMore, Impl.Sha3.X86_64.Stream.absorbCall,
    Impl.Sha3.X86_64.Stream.padCall, Impl.Sha3.X86_64.Stream.squeezeCall, Code.depth, absorbWith_depth Q,
    Proof.Sha3.X86_64.Instances.pad_depth Q, Proof.Sha3.X86_64.Instances.squeeze_depth Q]
  decide

/-- What holds of every instruction of the sponge's functions over `K`, and of `vg_mldsa_ball_of_state` with these
empty, holds of every instruction of it over `K`. -/
theorem ballOfState_allInstrs {K : Impl.Sha3.X86_64.Stream.Callee} {f : Instr → Bool}
    (h : (Impl.Sha3.X86_64.Stream.absorbWith K).allInstrs f = true ∧
      (Impl.Sha3.X86_64.Stream.padWith K).allInstrs f = true ∧
      (Impl.Sha3.X86_64.Stream.squeezeWith K).allInstrs f = true)
    (h0 : (Impl.MlDsa.X86_64.Sample.ballOfState Proof.Sha3.X86_64.hole).allInstrs f = true) :
    (Impl.MlDsa.X86_64.Sample.ballOfState K).allInstrs f = true := by
  simp only [Impl.MlDsa.X86_64.Sample.ballOfState, ballFrom, bMore, squeezeMore,
    Impl.Sha3.X86_64.Stream.squeezeCall, Code.allInstrs.eq_2, Code.allInstrs.eq_3,
    Code.allInstrs.eq_5, Bool.and_eq_true] at h0 ⊢
  simp only [h0, h, and_self]

theorem ballOfState_nosp (Q : Proof.Sha3.X86_64.Permutation) :
    NoSp (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee) := by
  have of {c : Prog isa} (h : NoSp c) : c.allInstrs (fun i => !Taint.clobbers i .rsp) = true := by
    rw [Code.allInstrs_eq, List.all_eq_true]; intro i hi; simp [h i hi]
  have h := ballOfState_allInstrs ⟨of (absorbWith_nosp Q), of (Proof.Sha3.X86_64.Instances.pad_nosp Q),
    of (Proof.Sha3.X86_64.Instances.squeeze_nosp Q)⟩ (by decide +kernel)
  rw [Code.allInstrs_eq] at h
  intro i hi; simpa using List.all_eq_true.mp h i hi

theorem ballOfState_noTouch (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee).allInstrs (fun i => !touchesMxcsr i) = true :=
  ballOfState_allInstrs (Proof.Sha3.X86_64.Instances.sponge_noTouch Q) (by decide +kernel)

theorem ballOfState_noMx (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee).allInstrs (fun i => !loadsMxcsr i) = true :=
  ballOfState_allInstrs (Proof.Sha3.X86_64.Instances.sponge_noMx Q) (by decide +kernel)

theorem ballOfState_ctl (Q : Proof.Sha3.X86_64.Permutation) :
    ctlOk (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee) = true :=
  ctlOk_of_noLoad (ballOfState_noMx Q)

theorem ballOfState_spSafe (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee).allInstrs (fun i => !isa.writesSp i) = true :=
  have ⟨ha, hp, hs⟩ := Proof.Sha3.X86_64.Instances.sponge_spSafe Q
  ballOfState_allInstrs ⟨Code.allInstrs_of_all ha, Code.allInstrs_of_all hp, Code.allInstrs_of_all hs⟩
    (by decide +kernel)

theorem ballOfState_depth (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee).depth = 2 := by
  simp only [Impl.MlDsa.X86_64.Sample.ballOfState, ballFrom, bMore, squeezeMore,
    Impl.Sha3.X86_64.Stream.squeezeCall, Code.depth,
    Proof.Sha3.X86_64.Instances.squeeze_depth Q]
  decide

open Ball in
/-- From the state that has absorbed `c̃`. -/
theorem ballFrom_ok (Q : Proof.Sha3.X86_64.Permutation) {σ s : State} (hp : sbK.pre σ) (h : J4 136 (spOf σ) σ s) :
    WP isa (ballFrom Q.callee) s fun s' => sbK.post σ s' ∧ gprPreserved σ s' :=
  WP.seq (WP.mono (zero_ok hp h) fun s3 h3 => WP.seq (WP.mono (setup_ok hp h3) fun s4 h4 =>
    WP.seq (WP.mono (loop_ok hp (by decide) (by decide) (by decide) (i0_lt hp) h4) fun s5 ⟨_, h5⟩ =>
      WP.seq (WP.mono (cmp_ok h5) fun s6 h6 => WP.seq (WP.mono (rest_ok hp Q h6) fun s7 h7 => end_ok hp h7)))))

theorem sampleInBall_correct (Q : Proof.Sha3.X86_64.Permutation) (σ : State) (hp : sbK.pre σ) :
    ∃ t s', Exec isa (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee) σ t s' ∧ abiPreserved σ s' ∧ sbK.post σ s' := by
  open Ball in
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp) fun s1 h1 =>
    WP.seq (WP.mono (absorbed_ok (spOk hp) Q (rate := 136) (.inl rfl) h1.1) fun s2 h2 => ballFrom_ok Q hp h2))
  exact ⟨t, s', he, abiPreserved_of_exec (sampleInBall_noMx Q) he hF.2, hF.1⟩

/-- `c̃` absorbed by the state at `scratch`, permuted with its padding. -/
def Absorbed (s : State) : Prop :=
  Spec.Sha3.stateAt s.mem (s.gpr .r8) = padded 136 Spec.Sha3.shakeSuffix (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat)

theorem ballOfState_correct (Q : Proof.Sha3.X86_64.Permutation) (σ : State) (hp : sbK.pre σ) (ha : Absorbed σ) :
    ∃ t s', Exec isa (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee) σ t s' ∧ abiPreserved σ s' ∧ sbK.post σ s' := by
  open Ball in
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp) fun s1 h1 => ballFrom_ok Q hp ⟨h1.1.env, h1.2.trans ha⟩)
  exact ⟨t, s', he, abiPreserved_of_exec (ballOfState_noMx Q) he hF.2, hF.1⟩

end VG.Proof.MlDsa.X86_64.Sample

end
/-!
# ML-DSA on x86-64: `vg_mldsa_sample_in_ball`, constant time but for `c̃`

Two runs whose `c̃` (the declared leak), `len`, `τ` and pointers agree leak
the same: the blocks around the loops by the taint analysis, the sponge's
functions by `absorbed_ct` and `more_ct`, and a loop, whose addresses depend on
the SHAKE256 output, by relating the two runs iteration by iteration: both are
at the same iteration with the same `i` and byte to read (`body_ct`), so they
access the same addresses, and end at the same iteration (`loop_ct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample
open VG.Proof.MlDsa.Sample

namespace Ball

section
variable {σ₁ σ₂ : State} (hq : sbK.pub σ₁ σ₂)
include hq

theorem pub_X : X σ₁ = X σ₂ := by simp only [X, B, hq.2.2.2.2.2.2]
theorem pub_tau : tauOf σ₁ = tauOf σ₂ := by simp only [tauOf, hq.2.2.1]
theorem pub_sp : spOf σ₁ = spOf σ₂ := by simp only [spOf, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1]
theorem pub_St (t : Nat) : St σ₁ t = St σ₂ t := by simp only [St, i0, pub_X hq, pub_tau hq]

theorem qPub : SpPub (spQ σ₁) (spQ σ₂) σ₁ σ₂ :=
  ⟨hq.1, by simp only [hq.2.1], hq.2.2.2.2.1, hq.2.2.2.1, rfl, hq.2.2.2.2.2.1⟩

theorem spPub : SpPub (spOf σ₁) (spOf σ₂) σ₁ σ₂ :=
  ⟨hq.1, by simp only [hq.2.1], hq.2.2.2.2.1, hq.2.2.2.1, by simp only [hq.2.2.1], hq.2.2.2.2.2.1⟩

end

theorem hok : ∀ σ, sbK.pre σ → SpOk (spOf σ) σ := fun _ hp => spOk hp
theorem hokQ : ∀ σ, sbK.pre σ → SpOk (spQ σ) σ := fun _ hp => qOk hp

theorem hpub : ∀ σ₁ σ₂, sbK.pre σ₁ → sbK.pre σ₂ → sbK.pub σ₁ σ₂ → SpPub (spOf σ₁) (spOf σ₂) σ₁ σ₂ :=
  fun _ _ _ _ hq => spPub hq
theorem hpubQ : ∀ σ₁ σ₂, sbK.pre σ₁ → sbK.pre σ₂ → sbK.pub σ₁ σ₂ → SpPub (spQ σ₁) (spQ σ₂) σ₁ σ₂ :=
  fun _ _ _ _ hq => qPub hq

/-- Two runs, each in `I`. -/
abbrev RR (I : State → State → Prop) : State → State → Prop := Rel2 sbK.pre sbK.pub I

/-- An iteration. -/
theorem body_ct {o M t : Nat} (ho : o + M ≤ 2008) (ht : t < M) :
    RelCT isa (RR fun σ s => BAt σ o M t s) bBody fun _ _ => True := by
  refine RelCT.seq (R := fun (x y : State) => ∀ r ∈ [Reg.r15, .rdi, .rax], x.gpr r = y.gpr r) (RelCT.postDep
    (F := fun (x x' : State) => (x'.gpr .rax = BitVec.ofNat 64 (x.mem (x.gpr .rsi)).toNat ∧ x'.mem = x.mem) ∧ Keep [.rax] x x')
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => ?_) (by taint_decide))
    (fun x y ⟨_, _, p₁, p₂, _, h₁, h₂⟩ => ⟨bLoad_ok x (bat_rd p₁ ho ht h₁), bLoad_ok y (bat_rd p₂ ho ht h₂)⟩)
    fun x y x' y' ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ ⟨⟨a₁, _⟩, k₁⟩ ⟨⟨a₂, _⟩, k₂⟩ r hr => ?_)
    (taintRel [.r15, .rdi, .rax] (fun _ _ h => h) (by taint_decide))
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [h₁.rsi, h₂.rsi]; exact at_pub (qPub hq) _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [k₁.gpr (by decide), k₂.gpr (by decide), h₁.env.r15, h₂.env.r15]; exact hq.2.2.2.1
    · rw [k₁.gpr (by decide), k₂.gpr (by decide), h₁.rdi, h₂.rdi, pub_St hq]
    · rw [a₁, a₂, h₁.rsi, h₂.rsi, h₁.buf t ht (Nat.le_refl _), h₂.buf t ht (Nat.le_refl _), pub_X hq]

/-- A loop: both runs end at the same byte. -/
theorem loop_ct {o M : Nat} (ho : o + M ≤ 2008) (hM : M ≤ 264) (t : Nat) :
    RelCT isa (RR fun σ s => (t < M ∧ (St σ t).2 < 256) ∧ BAt σ o M t s) bLoop
      fun x y => ∃ t', RR (fun σ => BDone σ o M t') x y := by
  refine RelCT.mono (RelCT.loop (M := isa)
    (fun n x y => ∃ t, n = M - t ∧ RR (fun σ s => (t < M ∧ (St σ t).2 < 256) ∧ BAt σ o M t s) x y)
    (fun n => ?_) (M - t)) (fun _ _ h => ⟨t, rfl, h⟩) fun _ _ h => h
  refine RelCT.exists_ fun t => ?_
  by_cases hn : n = M - t ∧ t < M
  swap
  · exact RelCT.of_false fun _ _ ⟨e, _, _, _, _, _, h, _⟩ => hn ⟨e, h.1.1⟩
  obtain ⟨rfl, ht⟩ := hn
  refine RelCT.mono (relInv (I' := fun σ s => BAt σ o M (t + 1) s ∧ s.zf = some (decide (256 ≤ (St σ (t + 1)).2 ∨ t + 1 = M)))
    (fun σ s hp (h : (t < M ∧ (St σ t).2 < 256) ∧ BAt σ o M t s) => bat_step hp ho hM ht h.1.2 h.2)
    (RelCT.mono (body_ct ho ht) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.2, h₂.2⟩) fun _ _ h => h)) (fun _ _ h => h.2) ?_
  intro x y ⟨σ₁, σ₂, p₁, p₂, hq, ⟨b₁, z₁⟩, b₂, z₂⟩
  rw [← pub_St hq] at z₂
  have hle := St_le (σ := σ₁) (t + 1)
  have ev₁ : isa.eval .ne x = some (!decide (256 ≤ (St σ₁ (t + 1)).2 ∨ t + 1 = M)) := congrArg (Option.map (!·)) z₁
  have ev₂ : isa.eval .ne y = some (!decide (256 ≤ (St σ₁ (t + 1)).2 ∨ t + 1 = M)) := congrArg (Option.map (!·)) z₂
  refine ⟨ev₁.trans ev₂.symm, fun hf => ?_, fun hc => ?_⟩
  · have hl : 256 ≤ (St σ₁ (t + 1)).2 ∨ t + 1 = M :=
      Decidable.byContradiction fun hl => by rw [ev₁, decide_eq_false hl] at hf; cases hf
    have hfin : t + 1 = M ∨ (St σ₁ (t + 1)).2 = 256 := by omega_using [hl, hle]
    exact ⟨t + 1, σ₁, σ₂, p₁, p₂, hq, ⟨b₁, ht, hfin⟩, ⟨b₂, ht, by rw [← pub_St hq]; exact hfin⟩⟩
  · have hl : ¬ (256 ≤ (St σ₁ (t + 1)).2 ∨ t + 1 = M) := fun hl => by rw [ev₁, decide_eq_true hl] at hc; cases hc
    have hn : t + 1 < M ∧ (St σ₁ (t + 1)).2 < 256 := by omega_using [hl, ht]
    exact ⟨M - (t + 1), by omega_using [ht], t + 1, rfl, σ₁, σ₂, p₁, p₂, hq, ⟨hn, b₁⟩, ⟨by rw [← pub_St hq]; exact hn, b₂⟩⟩

/-- The second squeeze and loop. -/
theorem cont_ct (Q : Proof.Sha3.X86_64.Permutation) {t : Nat} :
    RelCT isa (RR fun σ s => BDone σ 8 128 t s ∧ (St σ t).2 < 256) (bMore Q.callee) (RR BEnd) := by
  by_cases ht : t = 128
  swap
  · exact RelCT.of_false fun _ _ ⟨_, _, _, _, _, h, _⟩ => ht (h.1.fin.resolve_right (Nat.ne_of_lt h.2))
  subst ht
  refine RelCT.seq (relInv (I' := fun σ s => (Sv σ s ∧ SpongeStream.Stream 136 136 (spQ σ) σ 136 s) ∧ (St σ 128).2 < 256)
    (fun σ s hp h => WP.mono (save_ok hp h.1) fun _ h' => ⟨h', h.2⟩)
    (taintSp hpubQ (J := fun _ σ s => BDone σ 8 128 128 s ∧ (St σ 128).2 < 256) (fun _ _ h => h.1.env) [] nil_regs (by taint_decide))) ?_
  refine RelCT.seq (relInv (I' := fun σ s => Mr σ s ∧ (St σ 128).2 < 256)
    (fun σ s hp h => WP.mono (more_ok hp Q h.1.1 h.1.2) fun _ h' => ⟨h', h.2⟩)
    (RelCT.mono (SpongeStream.more_ct hokQ hpubQ Q (rate := 136) (offset := 976) (len := 136) (done := 136) (pos := 136)
      (.inl rfl) (by decide) (fun _ _ => rfl) (by decide) (by taint_decide))
      (fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1.1.env, h₁.1.2⟩, ⟨h₂.1.1.env, h₂.1.2⟩⟩)
      fun _ _ _ => trivial)) ?_
  refine RelCT.seq (relInv (I' := fun σ s => (128 < 264 ∧ (St σ 128).2 < 256) ∧ BAt σ 848 264 128 s)
    (fun σ s hp h => WP.mono (resume_ok hp h.1) fun _ h' => ⟨⟨by decide, h.2⟩, h'⟩)
    (taintSp hpubQ (J := fun _ σ s => Mr σ s ∧ (St σ 128).2 < 256) (fun _ _ h => h.1.env) [] nil_regs (by taint_decide))) ?_
  exact RelCT.mono (loop_ct (by decide) (by decide) 128) (fun _ _ h => h) fun _ _ ⟨_, σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ =>
    ⟨σ₁, σ₂, p₁, p₂, hq, done h₁ (by decide) (.inl rfl), done h₂ (by decide) (.inl rfl)⟩

/-- After the first loop. -/
theorem rest_ct (Q : Proof.Sha3.X86_64.Permutation) {t : Nat} :
    RelCT isa (RR fun σ s => BDone σ 8 128 t s ∧ s.cf = some (decide ((St σ t).2 < 256)))
    (.ite .b (bMore Q.callee) (.block [])) (RR BEnd) := by
  refine relInv (fun σ s hp h => rest_ok hp Q h) (RelCT.ite (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ => ?_) ?_
    (taintRel [] nil_regs (by taint_decide)))
  · show x.cf = y.cf
    rw [h₁.2, h₂.2, pub_St hq]
  · refine RelCT.mono (cont_ct Q (t := t)) (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, hb⟩ => ?_) fun _ _ _ => trivial
    have hb : x.cf = some true := hb
    have hl : (St σ₁ t).2 < 256 := by rw [h₁.2] at hb; exact of_decide_eq_true (Option.some.inj hb)
    exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, hl⟩, ⟨h₂.1, by rw [← pub_St hq]; exact hl⟩⟩

end Ball

open Ball in
theorem ballFrom_ct (Q : Proof.Sha3.X86_64.Permutation) :
    RelCT isa (RR fun σ => J4 136 (spOf σ) σ) (ballFrom Q.callee) fun _ _ => True := by
  refine RelCT.seq (relInv (I' := ZDone) (fun σ s hp h => zero_ok hp h)
    (taintSp hpub (J := J4 136) (fun _ _ h => h.env) [] nil_regs (by taint_decide))) ?_
  refine RelCT.seq (relInv (I' := fun σ s => (0 < 128 ∧ (St σ 0).2 < 256) ∧ BAt σ 8 128 0 s)
    (fun σ s hp h => WP.mono (setup_ok hp h) fun _ h' => ⟨⟨by decide, i0_lt hp⟩, h'⟩)
    (taintSp hpub (J := fun _ σ s => ZDone σ s) (fun _ _ h => h.env) [] nil_regs (by taint_decide))) ?_
  refine RelCT.seq (loop_ct (by decide) (by decide) 0) (RelCT.exists_ fun t => ?_)
  refine RelCT.seq (relInv (I' := fun σ s => BDone σ 8 128 t s ∧ s.cf = some (decide ((St σ t).2 < 256)))
    (fun σ s _ h => cmp_ok h) (taintRel [] nil_regs (by taint_decide))) (RelCT.seq (rest_ct Q) ?_)
  exact taintSp hpubQ (J := fun _ σ s => BEnd σ s) (fun _ _ h => h.env) [] nil_regs (by taint_decide)

open Ball in
/-- The prologue. -/
theorem pro_ct : RelCT isa (RR fun σ s => s = σ) (.block (pro .r8 .rcx (.reg .rdx) (.reg .rsi))) fun _ _ => True :=
  taintRel [.rdi, .rsi, .rcx, .r8, .rsp] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
    subst h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [hq.1, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1]) (by taint_decide)

open Ball in
theorem sampleInBall_ct (Q : Proof.Sha3.X86_64.Permutation) :
    ConstantTime isa sbK.pre sbK.pub (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee) :=
  relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ => J0 (spOf σ) σ)
    (fun σ s hp h => by subst h; exact WP.mono (pro_ok hp) fun _ h => h.1) pro_ct)
    (RelCT.seq (SpongeStream.absorbed_ct hok (fun σ₁ σ₂ p₁ p₂ hq => (hpub σ₁ σ₂ p₁ p₂ hq).core) Q (rate := 136) (.inl rfl)
      (by taint_decide) (by taint_decide)) (ballFrom_ct Q)))

open Ball in
theorem ballOfState_ct (Q : Proof.Sha3.X86_64.Permutation) :
    ConstantTime isa (fun s => sbK.pre s ∧ Absorbed s) sbK.pub (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee) :=
  RelCT.constantTime (RelCT.mono (RelCT.seq (relInv (I := fun σ s => s = σ ∧ Absorbed σ) (I' := fun σ => J4 136 (spOf σ) σ)
    (fun σ s hp ⟨h, ha⟩ => by subst h; exact WP.mono (pro_ok hp) fun _ h => ⟨h.1.env, h.2.trans ha⟩)
    (RelCT.mono pro_ct (fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.1, h₂.1⟩) fun _ _ h => h)) (ballFrom_ct Q))
    (fun s₁ s₂ ⟨p₁, p₂, hp⟩ => ⟨s₁, s₂, p₁.1, p₂.1, hp, ⟨rfl, p₁.2⟩, rfl, p₂.2⟩) fun _ _ h => h)

end VG.Proof.MlDsa.X86_64.Sample

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (H)
open VG.Spec.Sha3 (bytesAt)

/-- A state satisfying the precondition. -/
def sbSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 32 | .rdx => 39 | .rcx => 0x2000 | .r8 => 0x3000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 32⟩]
  wr := [⟨0x2000, 1024⟩, ⟨0x3000, 2048⟩]

theorem sb_implies : sbK.Implies (Proof.MlDsa.sampleInBallContract X86_64.abi 16) :=
    { pre := by sig_implies_pre [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi,
        X86_64.argRegs]
      post := by
        intro s s' _ h
        sig_post [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi, X86_64.argRegs]
        dsimp only [sbK] at h
        obtain ⟨hr, hp⟩ := h
        by_cases hf : (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256
        · rw [ifT hf] at hr
          obtain ⟨hred, hpoly⟩ := hp hf
          exact ⟨fun _ => hred, .inl ⟨hr, { Spec.MlDsa.minBounds with ball := 272 }, by
            show Option.map _ (Spec.MlDsa.sampleInBall _ 272 _) = _
            rw [sampleInBall_some _ (by decide) hf, hpoly]; rfl⟩⟩
        · rw [ifF hf] at hr
          exact ⟨fun h1 => absurd (hr.symm.trans h1) (by decide),
            .inr ⟨hr, by
              show Option.map _ (Spec.MlDsa.sampleInBall _ 221 _) = none
              rw [sampleInBall_none _ (B := 272) (by decide) (by decide) hf]; rfl⟩⟩
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi,
          X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, h8, hsp, leakBytes_inj hb⟩
      sat := by sig_implies_sat [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi,
        X86_64.argRegs] [sbSat] using sbSat }

theorem sampleInBall_verified (Q : Proof.Sha3.X86_64.Permutation) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee) (Proof.MlDsa.sampleInBallContract X86_64.abi 16) :=
  Verified.of_correct (sampleInBall_correct Q) (sampleInBall_ct Q) sb_implies

/-- The contract of `vg_mldsa_sample_in_ball`, for a function that, if `b`, takes the state that has absorbed `c̃` at `scratch`. -/
def ballContract (b : Bool) (S : Nat) : Contract isa := { Proof.MlDsa.sampleInBallContract X86_64.abi S with
  pre := fun s => (Proof.MlDsa.sampleInBallContract X86_64.abi S).pre s ∧ (b = true → Absorbed s) }

theorem Verified.ofBall {c : Prog isa} {S : Nat} (h : Verified X86_64.target c (Proof.MlDsa.sampleInBallContract X86_64.abi S)) :
    Verified X86_64.target c (ballContract false S) :=
  ⟨fun s hp => h.1 s hp.1, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => h.2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁.1 h₂.1, h.2.2.elim fun s hs => ⟨s, hs, fun h => nomatch h⟩⟩

/-- `sbSat`, with the state that has absorbed 32 zeros. -/
def sbSatS : State := { sbSat with
  mem := fun a => if (a - 0x3000).toNat < 200 then
    Proof.Sha3.byteOf (padded 136 Spec.Sha3.shakeSuffix (List.replicate 32 0)) (a - 0x3000).toNat else 0 }

theorem ballOfState_verified (Q : Proof.Sha3.X86_64.Permutation) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee) (ballContract true 16) := by
  refine ⟨fun s hp => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hq => ballOfState_ct Q s₁ s₂ t₁ t₂ s₁' s₂' ⟨sb_implies.pre _ h₁.1, h₁.2 rfl⟩
    ⟨sb_implies.pre _ h₂.1, h₂.2 rfl⟩ (sb_implies.pub _ _ h₁.1 h₂.1 hq), ?_⟩
  · obtain ⟨t, s', he, ha, hq⟩ := ballOfState_correct Q s (sb_implies.pre _ hp.1) (hp.2 rfl)
    exact ⟨t, s', he, ha, sb_implies.post _ _ hp.1 hq⟩
  · obtain ⟨M, hM⟩ : ∃ M, sbSatS = { sbSat with mem := M } := ⟨_, rfl⟩
    refine ⟨sbSatS, ?_, fun _ => ?_⟩
    · rw [hM]
      sig_pre [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, X86_64.abi, X86_64.argRegs]
      sig_and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
    · have hz : bytesAt sbSatS.mem (sbSatS.gpr .rdi) (sbSatS.gpr .rsi).toNat = List.replicate 32 0 := by
        refine List.ext_getElem (by rw [VG.Proof.MlKem.bytesAt_length, List.length_replicate]; rfl) fun j h₁ h₂ => ?_
        rw [List.length_replicate] at h₂
        rw [VG.Proof.MlKem.bytesAt_getElem, List.getElem_replicate]
        exact ifF ((by decide : ∀ j < 32, ¬ ((0x1000 : Addr) + BitVec.ofNat 64 j - 0x3000).toNat < 200) j h₂) _ _
      rw [Absorbed, hz]
      refine Proof.Sha3.ext_bytes fun j hj => ?_
      rw [Proof.Sha3.byteOf_stateAt _ _ hj]
      have e : ((0x3000 : Addr) + BitVec.ofNat 64 j - 0x3000).toNat = j := by
        rw [VG.Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide))]
      show (if ((0x3000 : Addr) + BitVec.ofNat 64 j - 0x3000).toNat < 200 then
        Proof.Sha3.byteOf (padded 136 Spec.Sha3.shakeSuffix (List.replicate 32 0)) ((0x3000 : Addr) + BitVec.ofNat 64 j - 0x3000).toNat else 0) = _
      rw [e, ifT hj]

end VG.Proof.MlDsa.X86_64.Sample
