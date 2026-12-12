module

public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont1
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr6
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.St
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MillerRabin.Arm.Body
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Loads
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont5
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont7
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont8
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr2
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint7
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St


/-! # A candidate on ARMv7: the round on the witness (`mrCall_vp`)

The witness into Montgomery multiplication's array 1, times `R² mod c` into
its array 5 (its Montgomery form), the round's working space (`wsLen_vp`),
the round (`round_vp`), the context, and its result into `sF`.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Operand)
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.MillerRabin.Arm (RoundImpl)

theorem wsLen_eq : wsLen = ([(Reg.r0, 0), (Reg.r1, aoSl), (Reg.r2, foL)].map fun p => Instr.ldrSp p.1 p.2) ++
    ([.mov .r2 (.shifted .r2 .lsr 3), .mov .r3 (.imm 21), .mul .r2 .r2 .r3, .dp .add .r2 .r2 (.imm 30),
      .dp .sub .r1 .r1 (.reg .r2)] : List Instr) := rfl

/-- Before the round: Montgomery multiplication's array 5 is `b σ` in Montgomery form. -/
abbrev SR (P : CP) (E : State → Prop) (A : State → Nat → Nat) (L : List Nat) (V : State → Nat → Nat)
    (LS : List Nat) (b : State → Nat) (σ s : State) : Prop :=
  (E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ MS P σ s ∧ numAt s.mem (State.addr P.M0) P.w 5 < cv P σ ∧
    numAt s.mem (State.addr P.M0) P.w 5 = b σ % cv P σ * 2 ^ (64 * P.w) % cv P σ

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- The round's working space: Montgomery multiplication's base into `r0`, and its 64-bit words into `r1`. -/
theorem wsLen_vp {b : State → Nat} :
    VP (SR P E A L V LS b) (.block wsLen)
      (fun σ s => SR P E A L V LS b σ s ∧ s.gpr .r0 = P.M0 ∧ s.gpr .r1 = BitVec.ofNat 32 P.lenR) := by
  rw [wsLen_eq]
  refine VP.block_append (G := fun σ s => SR P E A L V LS b σ s ∧ s.gpr .r0 = P.M0 ∧
    s.gpr .r1 = BitVec.ofNat 32 P.SL ∧ s.gpr .r2 = BitVec.ofNat 32 P.L) ?_ ?_
  · refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [h₁.1.2.sp, h₁.1.2.pre.sp, h₂.1.2.sp, h₂.1.2.pre.sp])
      fun σ s ⟨⟨e, h⟩, m, lt, val⟩ => ?_
    have spw : s.sp = P.sp := h.sp.trans h.pre.sp
    refine h.bk.ldrSpV (o := 0) (by decide) (by decide) (m.toMSp.fw0 spw) fun s1 u1 => ?_
    have h1 := h.of_rest (u1.rest (ws := [.r0]) (by simp)) u1.mem
    refine h1.ldrSp (o := aoSl) (by decide) fun s2 u2 => ?_
    have h2 := h1.of_rest (u2.rest (ws := [.r1]) (by simp)) u2.mem
    refine h2.ldrSp (o := foL) (by decide) fun s3 u3 => WP.block_nil ?_
    have h3 := h2.of_rest (u3.rest (ws := [.r2]) (by simp)) u3.mem
    have m3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
    exact ⟨⟨⟨e, h3⟩, ((m.of_upd u1).of_upd u2).of_upd u3, by rw [m3]; exact lt, by rw [m3]; exact val⟩,
      by rw [u3.other _ (by decide), u2.other _ (by decide), u1.gpr],
      by rw [u3.other _ (by decide), u2.gpr, h.pre.aSl],
      by rw [u3.gpr, h.pre.wL]⟩
  · refine VP.taint [] wsTail_taint (fun _ _ _ _ _ _ r hr => by simp at hr)
      fun σ s ⟨⟨⟨e, h⟩, m, lt, val⟩, r0, r1, r2⟩ => ?_
    have pre := h.pre
    refine wp_mov (op2_lsr (by decide)) fun s1 u1 => wp_mov (op2_imm (by decide)) fun s2 u2 => wp_mul fun s3 u3 =>
      wp_dp (op2_imm (by decide)) fun s4 u4 => wp_dp (op2_reg _ _) fun s5 u5 => WP.block_nil ?_
    have rs : Rest [.r1, .r2, .r3] s s5 := (u1.rest (by simp)).trans ((u2.rest (by simp)).trans
      ((u3.rest (by simp)).trans ((u4.rest (by simp)).trans (u5.rest (by simp)))))
    have m5 : s5.mem = s.mem := by rw [u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
    refine ⟨⟨⟨e, h.of_rest rs m5⟩, m.of_rest rs m5, by rw [m5]; exact lt, by rw [m5]; exact val⟩,
      by rw [rs.gpr _ (by decide), r0], ?_⟩
    rw [u5.gpr, dpVal, u4.other _ (by decide), u3.other _ (by decide), u2.other _ (by decide),
      u1.other _ (by decide), r1, u4.gpr, dpVal, u3.gpr, u2.gpr, u2.other _ (by decide), u1.gpr, r2]
    apply BitVec.eq_of_toNat_eq
    have hL := pre.L_eq; have k2 := pre.k2; have lf := pre.lenR_fit; have zl := pre.Z_le
    simp only [CP.lenR, CP.oM, CP.Z, CP.w] at lf zl hL ⊢
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (21 : BitVec 32).toNat = 21 from rfl, show (30 : BitVec 32).toNat = 30 from rfl,
      Nat.mod_eq_of_lt (show P.L < 2 ^ 32 by omega_using [k2]), Nat.mod_eq_of_lt (show P.SL < 2 ^ 32 by omega_using [zl]),
      show P.L / 2 ^ 3 = P.L / 8 from rfl, Nat.mod_eq_of_lt (show P.L / 8 * 21 < 2 ^ 32 by omega_using [k2]),
      Nat.mod_eq_of_lt (show P.L / 8 * 21 + 30 < 2 ^ 32 by omega_using [k2])]
    omega_using [k2, lf]

theorem r2v_eq (P : CP) (σ : State) : r2v P σ = 2 ^ (64 * P.w) * 2 ^ (64 * P.w) % cv P σ := by
  rw [← Nat.pow_add, show 64 * P.w + 64 * P.w = 128 * P.w by omega_using []]

/-- The round on the witness of iteration `k`: its result into `sF`. -/
theorem mrCall_vp (v : RoundImpl) (M : CallOp) {k : Nat} :
    VP (fun σ s => St P E (AF P k) LF (VF P k) LSF σ s ∧ MS P σ s) (seqs (mrCall v.name v.code M.op))
      (fun σ s => St P E (AF P k) LF (fun σ => upd (VF P k σ) sF (rv P σ k)) (sF :: LSF) σ s ∧ MS P σ s) := by
  simp only [mrCall, seqs]
  refine VP.seq (VP.withMS (St.pcopy copy1X_taint (by decide) (by simp) (by decide)) (fun σ s h => h.inSp)
    (copy_keepM (by decide) (by simp) (by decide) (by decide))) ?_
  refine VP.seq St.pmont0 ?_
  refine VP.seq ((St.pmontOp M (o := 5) (a := 1) (b := 4) ⟨by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
    (na := fun σ => (wf P σ k).1) (nb := r2v P) (L' := LF) (fun σ s h m => ⟨?_, m.r2⟩)
    (fun σ _ pre => Nat.mod_lt _ (by have := cv_gt pre; omega_using [this]))
    (fun j hj => ⟨by mem_sub, by mem_sub, by mem_sub, by mem_sub⟩)).mono (fun _ _ h => h)
    (G' := SR P E (fun σ => upd (AF P k σ) (mBase + 1) (AF P k σ aH1)) LF (VF P k) LSF (fun σ => (wf P σ k).1))
    fun σ s ⟨k', m, lt, val⟩ => ⟨k', m, lt, ?_⟩) ?_
  · have pre := h.2.1.pre
    have e := h.2.1.arrs (mBase + 1) (by simp)
    simp only [upd_self] at e
    rw [pre.numAt_eq (by rw [e]; exact wf_lt pre k), e]
  · have pre := k'.2.pre
    have hc := cv_gt pre
    rw [r2v_eq] at val
    exact x5_val (R_coprime pre) lt (by omega_using [lt]) val
  refine VP.seq wsLen_vp ?_
  refine VP.seq (round_vp v (by simp) (by simp) (by simp) (by decide) (fun σ _ => ?_) (fun σ _ => ?_)
    (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AW, AB2]
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AW, AB2]
  · rfl
  have pS : VP (fun σ s => St P E (fun σ => upd (AF P k σ) (mBase + 1) (AF P k σ aH1)) LF (VF P k) LSF σ s ∧
      (MS P σ s ∧ (s.gpr .r0).toNat = if Proof.MillerRabin.Round.round (cv P σ) (wf P σ k).1 then 1 else 0))
      (.block [.str .r0 .r8 sF])
      (fun σ s => St P E (fun σ => upd (AF P k σ) (mBase + 1) (AF P k σ aH1)) LF
        (fun σ => upd (VF P k σ) sF (rv P σ k)) (sF :: LSF) σ s ∧ MS P σ s) :=
    VP.kv strF_taint (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m, r⟩ =>
      h.strM m hw (d := sF) (by decide) fun t ht hwt mt _ => WP.block_nil ⟨⟨e, by rw [r] at ht; exact ht, hwt⟩, mt⟩
  refine (VP.block_append (VP.ctx (X := fun σ s => MS P σ s ∧
      (s.gpr .r0).toNat = if Proof.MillerRabin.Round.round (cv P σ) (wf P σ k).1 then 1 else 0)
      fun σ s t ⟨m, r⟩ mem rest => ⟨m.of_rest rest mem, by rw [rest.gpr _ (by decide)]; exact r⟩) pS).mono
    (fun _ _ h => h)
    fun σ s ⟨h, m⟩ => ⟨h.mono (fun j hj => ⟨hj, upd_ne _ _ (by intro e; rw [e] at hj; revert hj; decide)⟩)
      (fun d hd => ⟨hd, rfl⟩), m⟩

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

/-! # A candidate on ARMv7: a witness that passed (`St.ponPass`)

`i += 1`, `uniform +=` the witness's flag, and `sStat := 4` if more
witnesses are needed (`i ≤ 16` or `uniform < checks`), else 1.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

theorem b2n_or32 (x y : Bool) :
    BitVec.ofNat 32 (b2n x) ||| BitVec.ofNat 32 (b2n y) = BitVec.ofNat 32 (b2n (x || y)) := by
  cases x <;> cases y <;> decide

theorem tri_b2n (g : Bool) :
    BitVec.ofNat 32 (b2n g) + (BitVec.ofNat 32 (b2n g) <<< 1) + 1 = BitVec.ofNat 32 (if g then 4 else 1) := by
  cases g <;> decide

theorem lt_bit' {x k : Nat} (hx : x < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 x - BitVec.ofNat 32 k) >>> 31 = BitVec.ofNat 32 (b2n (decide (x < k))) := by
  apply BitVec.eq_of_toNat_eq
  rw [lt_bit hx hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := VG.Proof.Rsa.b2n_le (decide (x < k)); omega_using [this])]

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `onPass`: `i += 1`, `uniform +=` the flag `sU`, and `sStat := 4` if more
witnesses are needed, else 1. -/
theorem St.ponPass (hI : sI ∈ LS) (hUni : sUni ∈ LS) (hU : sU ∈ LS) (hChk : sChk ∈ LS)
    (hv : ∀ σ, E σ → V σ sI < 2 ^ 30 ∧ V σ sUni < 2 ^ 30 ∧ V σ sU ≤ 1 ∧ V σ sChk < 2 ^ 30) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (.block onPass)
      (fun σ s => St P E A L (fun σ => upd (upd (upd (V σ) sI (V σ sI + 1)) sUni (V σ sUni + V σ sU)) sStat
        (if (decide (V σ sI + 1 < 17) || decide (V σ sUni + V σ sU < V σ sChk)) then 4 else 1))
        (sStat :: sUni :: sI :: LS) σ s ∧ MS P σ s) :=
  VP.kv onPass_taint (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m⟩ => by
    obtain ⟨bI, bUni, bU, bChk⟩ := hv σ e
    simp only [onPass, goFlag, List.cons_append, List.nil_append]
    refine h.ldrM m hw hI (r := .r1) (by decide) fun s1 h1 hw1 m1 u1 => ?_
    refine wp_dp (op2_imm (by decide)) fun s2 u2 => ?_
    have v2 : (s2.gpr .r1).toNat = V σ sI + 1 := by
      rw [u2.gpr, dpVal, u1.gpr, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
      omega_using [bI]
    refine (h1.of_rest (u2.rest (ws := [.r1]) (by simp)) u2.mem).strM (m1.of_upd u2)
      (hw1.of_upd u2 (by decide) (by decide) (by decide)) (d := sI) (by decide) fun s3 h3 hw3 m3 _ => ?_
    rw [v2] at h3
    refine h3.ldrM m3 hw3 (d := sU) (List.mem_cons_of_mem _ hU) (r := .r2) (by decide) fun s4 h4 hw4 m4 u4 => ?_
    refine h4.ldrM m4 hw4 (d := sUni) (List.mem_cons_of_mem _ hUni) (r := .r3) (by decide)
      fun s5 h5 hw5 m5 u5 => ?_
    refine wp_dp (op2_reg _ _) fun s6 u6 => ?_
    have eU : upd (V σ) sI (V σ sI + 1) sU = V σ sU := upd_ne _ _ (by decide)
    have eUni : upd (V σ) sI (V σ sI + 1) sUni = V σ sUni := upd_ne _ _ (by decide)
    have v6 : (s6.gpr .r3).toNat = V σ sUni + V σ sU := by
      rw [u6.gpr, dpVal, u5.gpr, u5.other _ (by decide), u4.gpr, eU, eUni, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega_using [bUni, bU]
    refine (h5.of_rest (u6.rest (ws := [.r3]) (by simp)) u6.mem).strM (m5.of_upd u6)
      (hw5.of_upd u6 (by decide) (by decide) (by decide)) (d := sUni) (by decide) fun s7 h7 hw7 m7 _ => ?_
    rw [v6] at h7
    have e7I : upd (upd (V σ) sI (V σ sI + 1)) sUni (V σ sUni + V σ sU) sI = V σ sI + 1 := by
      rw [upd_ne _ _ (by decide), upd_self]
    have e7U : upd (upd (V σ) sI (V σ sI + 1)) sUni (V σ sUni + V σ sU) sUni = V σ sUni + V σ sU := upd_self _ _ _
    have e7C : upd (upd (V σ) sI (V σ sI + 1)) sUni (V σ sUni + V σ sU) sChk = V σ sChk := by
      rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]
    refine h7.ldrM m7 hw7 (d := sI) (by simp) (r := .r1) (by decide) fun s8 h8 hw8 m8 u8 => ?_
    refine wp_dp (op2_imm (by decide)) fun s9 u9 => wp_mov (op2_lsr (by decide)) fun s10 u10 => ?_
    have r10 : Rest [.r1] s8 s10 := (u9.rest (by simp)).trans (u10.rest (by simp))
    have m10 : s10.mem = s8.mem := by rw [u10.mem, u9.mem]
    refine (h8.of_rest r10 m10).ldrM (m8.of_rest r10 m10) (hw8.rest r10) (d := sUni) (by simp) (r := .r2) (by decide)
      fun s11 h11 hw11 m11 u11 => ?_
    refine h11.ldrM m11 hw11 (d := sChk) (by simp [hChk]) (r := .r3) (by decide) fun s12 h12 hw12 m12 u12 => ?_
    refine wp_dp (op2_reg _ _) fun s13 u13 => wp_mov (op2_lsr (by decide)) fun s14 u14 =>
      wp_dp (op2_reg _ _) fun s15 u15 => wp_dp (op2_lsl (by decide)) fun s16 u16 =>
        wp_dp (op2_imm (by decide)) fun s17 u17 => ?_
    have x10 : s10.gpr .r1 = BitVec.ofNat 32 (b2n (decide (V σ sI + 1 < 17))) := by
      rw [u10.gpr, u9.gpr, dpVal, u8.gpr, e7I, show (17 : BitVec 32) = BitVec.ofNat 32 17 from rfl]
      exact lt_bit' (by omega_using [bI]) (by decide)
    have x14 : s14.gpr .r2 = BitVec.ofNat 32 (b2n (decide (V σ sUni + V σ sU < V σ sChk))) := by
      rw [u14.gpr, u13.gpr, dpVal, u12.other _ (by decide), u11.gpr, u12.gpr, e7U, e7C]
      exact lt_bit' (by omega_using [bUni, bU]) (by omega_using [bChk])
    have x14' : s14.gpr .r1 = s10.gpr .r1 := by
      rw [u14.other _ (by decide), u13.other _ (by decide), u12.other _ (by decide), u11.other _ (by decide)]
    have x17 : s17.gpr .r1 = BitVec.ofNat 32
        (if (decide (V σ sI + 1 < 17) || decide (V σ sUni + V σ sU < V σ sChk)) then 4 else 1) := by
      rw [u17.gpr, dpVal, u16.gpr, dpVal, u15.gpr, dpVal, x14', x10, x14, b2n_or32]
      exact tri_b2n _
    have r17 : Rest [.r1, .r2, .r3] s12 s17 := (u13.rest (by simp)).trans ((u14.rest (by simp)).trans
      ((u15.rest (by simp)).trans ((u16.rest (by simp)).trans (u17.rest (by simp)))))
    have m17 : s17.mem = s12.mem := by rw [u17.mem, u16.mem, u15.mem, u14.mem, u13.mem]
    clear u17 u16 u15 u14 u13
    refine (h12.of_rest r17 m17).strM (m12.of_rest r17 m17) (hw12.rest r17) (d := sStat) (by decide)
      fun t ht hwt mt _ => WP.block_nil ⟨⟨e, ?_, hwt⟩, mt⟩
    have v17 : (BitVec.ofNat 32 (if (decide (V σ sI + 1 < 17) || decide (V σ sUni + V σ sU < V σ sChk)) then 4
        else 1)).toNat = if (decide (V σ sI + 1 < 17) || decide (V σ sUni + V σ sU < V σ sChk)) then 4 else 1 := by
      split <;> rfl
    rw [x17, v17] at ht
    exact ht

end

end VG.Proof.RsaKeyGen.Arm.Cand
