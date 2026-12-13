module

public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Exp7
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont2
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint0
public import VerifiedGarbage.Proof.RsaKeyGen.MrIter
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Instr
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Inv
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont5
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont7
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont8
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont9
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint6
import VerifiedGarbage.Proof.RsaKeyGen.MrMont
meta import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint0

/-! # A candidate on ARMv7: the Montgomery forms of 1 and −1 (`montB_vp`)

`R mod c` from `1 · R²` into the key arrays `mBase + 1` and `mBase + 9`
(Montgomery multiplication's array 9, the round's `one`), and
`c − R mod c` into `mBase + 10` (its `minusOne`): the stage `SM`. The
steps of the key working space keep `MS` (`copy_keepM`, `sub3_keepM`).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP sub32)

/-- `R mod c`. -/
abbrev Rm (P : CP) (σ : State) : Nat := 2 ^ (64 * P.w) % cv P σ

def AB2 (P : CP) (σ : State) : Nat → Nat :=
  upd (upd (AX P σ) (mBase + 9) (Rm P σ)) (mBase + 10) (cv P σ - Rm P σ)
abbrev LB2 : List Nat := [mBase + 10, mBase + 9, mBase + 27, aCm1, aTwo, aOne, aC]

/-- Montgomery multiplication modulo `c` ready, with the forms of 1 and −1. -/
abbrev SM (P : CP) (E : State → Prop) (σ s : State) : Prop := St P E (AB2 P) LB2 (V3 P) [sUsed] σ s ∧ MS P σ s

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

theorem St.inSp {σ s : State} (h : St P E A L V LS σ s) : In P σ ∧ s.sp = P.sp :=
  ⟨h.2.1.pre, h.2.1.sp.trans h.2.1.pre.sp⟩

theorem copy_keepM {o a : Nat} (ho : o < nArr) (ha : a ∈ L) (hoa : o ≠ a) (hM : MOk o) :
    ∀ σ s, St P E A L V LS σ s → WP isa (copy o a) s fun t => ∃ js ds, Keep P.B P.W js ds s.mem t.mem ∧
      (∀ j ∈ js, MOk j) ∧ (∀ d ∈ ds, d + 4 ≤ hdr) ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr :=
  fun _ _ ⟨_, h, hw⟩ => WP.mono (copy_ok hw ho (h.live_lt a ha) (by decide) hoa) fun _ ⟨_, k, _, r, _⟩ =>
    ⟨[o], [], k, by simp [hM], by simp, r.sp, r.rd, r.wr⟩

theorem sub3_keepM {o a b : Nat} (ho : o < nArr) (ha : a ∈ L) (hb : b ∈ L) (hoa : o ≠ a) (hob : o ≠ b)
    (hM : MOk o) :
    ∀ σ s, St P E A L V LS σ s → WP isa (sub3 o a b) s fun t => ∃ js ds, Keep P.B P.W js ds s.mem t.mem ∧
      (∀ j ∈ js, MOk j) ∧ (∀ d ∈ ds, d + 4 ≤ hdr) ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr :=
  fun _ _ ⟨_, h, hw⟩ => WP.mono (sub3_ok hw ho (h.live_lt a ha) (h.live_lt b hb) (by decide) hoa hob)
    fun _ ⟨_, k, _, _, r⟩ => ⟨[o], [], k, by simp [hM], by simp, r.sp, r.rd, r.wr⟩

theorem Rm_lt {σ : State} (pre : In P σ) : Rm P σ < cv P σ := Nat.mod_lt _ (by have := cv_gt pre; omega_using [this])

theorem R_coprime {σ : State} (pre : In P σ) : Nat.Coprime (2 ^ (64 * P.w)) (cv P σ) := by
  have hodd := (cv_shape (σ := σ) pre).1
  exact Nat.Coprime.pow_left _ (by show Nat.gcd 2 (cv P σ) = 1; rw [Nat.gcd_rec, hodd]; rfl)

theorem key_lt_R {σ : State} (pre : In P σ) {x : Nat} (hx : x < cv P σ) : x < 2 ^ (32 * P.W) := by
  have := cv_lt pre
  have : 2 ^ (64 * P.w) ≤ 2 ^ (32 * P.W) := Nat.pow_le_pow_right (by decide) (by have := pre.W_eq; omega_using [this])
  omega_arith

theorem montB_vp (A : CallOp) : VP (fun σ s => SX P E σ s ∧ MS P σ s) (montB A.op) (SM P E) := by
  simp only [montB, seqs]
  refine VP.seq (VP.withMS (St.pcopy (E := E) (A := AX P) (L := LX) (V := V3 P) (LS := [sUsed]) copy1One_taint
    (by decide) (by simp) (by decide)) (fun σ s h => h.inSp)
    (copy_keepM (by decide) (by simp) (by decide) (by decide))) ?_
  refine VP.seq St.pmont0 ?_
  refine VP.seq ((St.pmontOp A (o := 1) (a := 1) (b := 4) (L' := LX) ⟨by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide) (by decide) (na := fun _ => 1) (nb := r2v P) (fun σ s h m => ⟨?_, m.r2⟩) (fun σ e pre => ?_)
    (fun j hj => ⟨by mem_sub, by mem_sub, by mem_sub, by mem_sub⟩)).mono (fun _ _ h => h)
    fun σ s ⟨k, m, lt, val⟩ => (⟨k, m, by
      have pre := k.2.pre
      refine VG.Proof.RsaKeyGen.mont_inj (R_coprime pre) lt (Rm_lt pre) ?_
      rw [val, Nat.one_mul]
      show 2 ^ (128 * P.w) % cv P σ % cv P σ = 2 ^ (64 * P.w) % cv P σ * 2 ^ (64 * P.w) % cv P σ
      rw [Nat.mod_mod, Nat.mod_mul_mod, ← Nat.pow_add, show 64 * P.w + 64 * P.w = 128 * P.w by omega_using []]⟩ :
      (E σ ∧ KS P σ _ LX (V3 P σ) [sUsed] s) ∧ MS P σ s ∧ numAt s.mem (State.addr P.M0) P.w 1 = Rm P σ)) ?_
  · have pre := h.2.1.pre
    have e := h.2.1.arrs (mBase + 1) (by simp)
    have v1 : AX P σ aOne = 1 := by simp (config := {decide := true}) only [AX, A3, A0, upd, ↓reduceIte]
    simp only [upd_self, v1] at e
    rw [pre.numAt_eq (by rw [e]; exact Nat.one_lt_two_pow (by have := pre.w4; omega_using [this])), e]
  · exact Nat.mod_lt _ (by have := cv_gt pre; omega_using [this])
  refine VP.seq (St.pctxClr clrTop1_taint (by decide) (by decide)) ?_
  refine VP.seq (VP.withMS (St.pcopy copy9_taint (by decide) (by simp) (by decide)) (fun σ s h => h.inSp)
    (copy_keepM (by decide) (by simp) (by decide) (by decide))) ?_
  refine (VP.withMS (St.psub3 sub10_taint (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun σ s h => h.inSp) (sub3_keepM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).mono
    (fun _ _ h => h) fun σ s ⟨h, m⟩ => ⟨h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => ⟨hd, rfl⟩), m⟩
  have pre := h.2.1.pre
  have hlt := Rm_lt pre
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AB2, AX, A3, A0]
    have c1 : cv P σ < 2 ^ (32 * P.W) := by
      have := cv_lt pre
      have : 2 ^ (64 * P.w) ≤ 2 ^ (32 * P.W) := Nat.pow_le_pow_right (by decide) (by have := pre.W_eq; omega_using [this])
      omega_arith
    rw [sub32_val c1 (key_lt_R pre hlt), ite_eq_right (by omega_using [hlt])]
  all_goals simp (config := {decide := true}) only [upd, ↓reduceIte, AB2, AX]

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

/-! ### `RsaKeyGen.Arm.Cand.Mr1`, which the modules that import this one used -/

section

/-! # A candidate on ARMv7: the stages of Miller–Rabin

`resP`: Miller–Rabin's result on the octets after the candidate's; under
`EM` (the candidate is neither too close to `p`, nor obviously composite,
and `gcd(c − 1, e) = 1`), the branches `P.sch` has its shape (`mr_facts`).
`MRI P E j`: before an iteration of the witnesses' loop, `j` of them left
(`MrAt`, the witness `k = Nt P + 1 − j` next); `mrInit_vp` starts it.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP sub32)
open VG.Proof.RsaKeyGen (MrAt mrS wit goS shapeOf itersOf)

/-- Miller–Rabin's result, after the candidate's octets. -/
def resP (P : CP) (σ : State) : Option (Bool × Spec.RsaKeyGen.Rand) :=
  Spec.RsaKeyGen.primalityTest (cv P σ) ((rB P σ).drop P.L)

/-- The checks, `a` and `m` of `c − 1 = 2^a m`. -/
abbrev chP (P : CP) : Nat := Spec.RsaKeyGen.checksForSize (64 * P.w)
abbrev taP (P : CP) (σ : State) : Nat := (Spec.Rsa.splitTwos (cv P σ - 1)).1
abbrev tmP (P : CP) (σ : State) : Nat := (Spec.Rsa.splitTwos (cv P σ - 1)).2

/-- The iterations of the witnesses' loop, but one, from the branches. -/
def Nt (P : CP) : Nat := itersOf P.L P.rl P.sch.mr P.L - 1

/-- The candidate goes on to Miller–Rabin. -/
abbrev EM (P : CP) (σ : State) : Prop := P.L ≤ P.rl ∧ clv P σ = false ∧ compv P σ = false ∧ gv P σ = true

/-- The header words before the iteration of witness `k`. -/
def VI (P : CP) (k : Nat) (σ : State) : Nat → Nat :=
  upd (upd (upd (upd (V3 P σ) sChk (checksW P.w)) sUsed (P.L * (k + 1))) sI (mrS (cv P σ) P.L (rB P σ) k).1)
    sUni (mrS (cv P σ) P.L (rB P σ) k).2
abbrev LSI : List Nat := [sUni, sI, sUsed, sChk]

/-- Before an iteration, `j` left. -/
def MRI (P : CP) (E : State → Prop) (j : Nat) (σ s : State) : Prop :=
  1 ≤ j ∧ j ≤ Nt P + 1 ∧ MrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.L (rB P σ) (Nt P + 1 - j) (j - 1) ∧
    St P E (AB2 P) LB2 (VI P (Nt P + 1 - j)) LSI σ s ∧ MS P σ s

section
variable {P : CP}

theorem rB_length (P : CP) (σ : State) : (rB P σ).length = P.rl := bytesAt_length _ _ _

theorem take_rB {σ : State} (hLr : P.L ≤ P.rl) : (rB P σ).take P.L = xB P σ := by
  rw [xB_seg hLr]; simp [VG.Proof.RsaKeyGen.seg]

/-- The facts of Miller–Rabin's loop for the candidate. -/
theorem mr_facts {σ : State} (pre : In P σ) (hm : EM P σ) :
    P.sch.mr = shapeOf (resP P σ) ∧ Spec.RsaKeyGen.witnessBytes (cv P σ) = P.L ∧
      resP P σ = Spec.RsaKeyGen.loop (Spec.RsaKeyGen.mrStep (cv P σ) (chP P) (taP P σ) (tmP P σ)) (1, 0)
        ((rB P σ).drop P.L) ∧ chP P = checksW P.w := by
  obtain ⟨hLr, hcl, hco, hg⟩ := hm
  have hw := pre.w4
  have hL := pre.L_eq
  have sh : VG.Proof.RsaKeyGen.PrimeShape (64 * P.w) (cv P σ) := by
    have := cv_shape (σ := σ) pre; rwa [show 8 * P.L = 64 * P.w by omega_using [hL]] at this
  have ec : Spec.RsaKeyGen.candidate (8 * P.L) (Spec.Rsa.os2ip ((rB P σ).take P.L)) = cv P σ := by
    rw [take_rB hLr]; rfl
  refine ⟨?_, by rw [(VG.Proof.RsaKeyGen.cand_bits (by omega_using [hw]) sh).2.2]; omega_using [hL],
    VG.Proof.RsaKeyGen.primalityTest_cand (by omega_using [hw]) sh _, VG.Proof.RsaKeyGen.checksW_eq _ (by omega_using [hw]) (by omega_using [hw])⟩
  rw [← pre.sch hLr, VG.Proof.RsaKeyGen.sched_mr (by rw [ec]; exact hcl) (by rw [ec]; exact hco)
    (by rw [ec]; unfold gv at hg; simp [hg]), ec]
  rfl

/-- The checks from the comparisons of `W`. -/
theorem checks_cmp : ∀ w < 65, 3 + VG.Proof.Rsa.b2n (decide (2 * w + 2 < 120)) + VG.Proof.Rsa.b2n (decide (2 * w + 2 < 46)) +
    VG.Proof.Rsa.b2n (decide (2 * w + 2 < 18)) + VG.Proof.Rsa.b2n (decide (2 * w + 2 < 16)) +
    VG.Proof.Rsa.b2n (decide (2 * w + 2 < 14)) + 19 * VG.Proof.Rsa.b2n (decide (2 * w + 2 < 12)) = checksW w := by
  decide

theorem lt_bit {x k : Nat} (hx : x < 2 ^ 31) (hk : k < 2 ^ 31) :
    ((BitVec.ofNat 32 x - BitVec.ofNat 32 k) >>> 31).toNat = VG.Proof.Rsa.b2n (decide (x < k)) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := x) (by omega_using [hx]), Nat.mod_eq_of_lt (a := k) (by omega_using [hk])]
  unfold VG.Proof.Rsa.b2n
  by_cases h : x < k <;> simp [h] <;> omega_arith

/-- `ltAdd k`: `r1 +=` whether `W < k`. -/
theorem ltAdd_ok {u : State} {W x k : Nat} (r9 : u.gpr .r9 = BitVec.ofNat 32 W) (hW : W < 2 ^ 31) (hk : k < 256)
    (r1 : u.gpr .r1 = BitVec.ofNat 32 x) (hx : x < 2 ^ 30) {rest : List Instr} {Q : State → Prop}
    (kk : ∀ u', Rest [.r1, .r2] u u' → u'.mem = u.mem →
      u'.gpr .r1 = BitVec.ofNat 32 (x + VG.Proof.Rsa.b2n (decide (W < k))) → WP isa (.block rest) u' Q) :
    WP isa (.block (ltAdd k ++ rest)) u Q := by
  simp only [ltAdd, List.cons_append, List.nil_append]
  refine wp_dp (op2_imm (VG.Proof.Rsa.Arm.Keys.encodable_lt hk)) fun u1 v1 => wp_mov (op2_lsr (by decide)) fun u2 v2 =>
    wp_dp (op2_reg _ _) fun u3 v3 => kk u3 ((v1.rest (by simp)).trans ((v2.rest (by simp)).trans (v3.rest (by simp))))
      (by rw [v3.mem, v2.mem, v1.mem]) ?_
  have x2 : u2.gpr .r1 = BitVec.ofNat 32 x := by rw [v2.other _ (by decide), v1.other _ (by decide), r1]
  have b2 : u2.gpr .r2 = (BitVec.ofNat 32 W - BitVec.ofNat 32 k) >>> 31 := by rw [v2.gpr, v1.gpr, dpVal, r9]
  rw [v3.gpr, dpVal, x2, b2]
  apply BitVec.eq_of_toNat_eq
  have hb := VG.Proof.Rsa.b2n_le (decide (W < k))
  rw [BitVec.toNat_add, lt_bit hW (by omega_using [hk]), ofNat_toNat_lt (by omega_using [hx]), ofNat_toNat_lt (by omega_using [hx, hb]),
    Nat.mod_eq_of_lt (by omega_using [hx, hb])]

/-- `str r, [r8, #d]` of a header word, keeping `MS`. -/
theorem KS.strM {σ s : State} {A : Nat → Nat} {live : List Nat} {V : Nat → Nat} {ls : List Nat}
    (h : KS P σ A live V ls s) (m : MS P σ s) (hw : Ws s P.B P.Z P.W nArr) {d : Nat} (hd : LsOk d) {r : Reg}
    {rest : List Instr} {Q : State → Prop}
    (k : ∀ t, KS P σ A live (upd V d (s.gpr r).toNat) (d :: ls) t → Ws t P.B P.Z P.W nArr → MS P σ t →
      t.gpr = s.gpr → WP isa (.block rest) t Q) :
    WP isa (.block (.str r .r8 d :: rest)) s Q :=
  h.str hw hd fun t ht hwt mt => k t ht hwt (m.of_keep h.pre (js := []) (ds := [d])
    (by rw [mt.mem]; exact keep_write _ _ (by simp) (by have := hd.1; simp only [hdr] at this; omega_using [this]))
    (by simp) (by simp; have := hd.1; omega_using [this]) mt.sp mt.rd mt.wr (h.sp.trans h.pre.sp)) mt.gpr

/-- `KS.ldr` with `MS`. -/
theorem KS.ldrM {σ s : State} {A : Nat → Nat} {live : List Nat} {V : Nat → Nat} {ls : List Nat}
    (h : KS P σ A live V ls s) (m : MS P σ s) (hw : Ws s P.B P.Z P.W nArr) {d : Nat} (hd : d ∈ ls) {r : Reg}
    (hr : r ∉ [.r7, .r8, .r9]) {rest : List Instr} {Q : State → Prop}
    (k : ∀ t, KS P σ A live V ls t → Ws t P.B P.Z P.W nArr → MS P σ t → Upd s t r (BitVec.ofNat 32 (V d)) →
      WP isa (.block rest) t Q) :
    WP isa (.block (.ldr r .r8 d :: rest)) s Q :=
  h.ldr hw hd hr fun t ht hwt u => k t ht hwt ⟨m.toMSp.of_same u.mem u.sp u.rd u.wr, by rw [u.mem]; exact m.stride⟩ u

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

end

/-! # A candidate on ARMv7: the taint analysis of Miller–Rabin -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate
open VG.Impl.RsaKeyGen.Arm.Key (andNotS isOne)

theorem mrInit_taint : Cert (.block mrInit) := ⟨_, by taint_decide⟩
theorem avUsed_taint : Cert (.block [.ldr .r2 .r8 sUsed, .dp .sub .r1 .r1 (.reg .r2)]) := ⟨_, by taint_decide⟩
theorem stat0_taint : Cert (.block (setS sStat 0)) := ⟨_, by taint_decide⟩
theorem stat3_taint : Cert (.block (setS sStat 3)) := ⟨_, by taint_decide⟩
theorem wl1_taint : Cert (.block [.ldr .r1 .r8 sUsed, .dp .add .r4 .r4 (.reg .r1)]) := ⟨_, by taint_decide⟩
theorem wl2_taint : Cert (.block [.dp .add .r1 .r1 (.reg .r6), .str .r1 .r8 sUsed]) := ⟨_, by taint_decide⟩
theorem ltA_taint : Cert (seqs (ltS sA aX aTwo)) := ⟨_, by taint_decide⟩
theorem ltB_taint : Cert (seqs (ltS sBb aX aCm1)) := ⟨_, by taint_decide⟩
theorem andNotU_taint : Cert (.block (andNotS sU sA sBb)) := ⟨_, by taint_decide⟩
theorem copyXf_taint : Cert (copy aXf aX) := ⟨_, by taint_decide⟩
theorem orTwoXf_taint : Cert (.block (orTwo aXf)) := ⟨_, by taint_decide⟩
theorem clrTopBitXf_taint : Cert (.block (clrTopBit aXf)) := ⟨_, by taint_decide⟩
theorem selX_taint : Cert (sel aH1 aXf aX sU) := ⟨_, by taint_decide⟩
theorem copy1X_taint : Cert (copy (mBase + 1) aH1) := ⟨_, by taint_decide⟩
theorem wsTail_taint : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs []) (.block [.mov .r2 (.shifted .r2 .lsr 3),
    .mov .r3 (.imm 21), .mul .r2 .r2 .r3, .dp .add .r2 .r2 (.imm 30), .dp .sub .r1 .r1 (.reg .r2)]) hc).isSome = true :=
  ⟨_, by taint_decide⟩
theorem strF_taint : Cert (.block [.str .r0 .r8 sF]) := ⟨_, by taint_decide⟩
theorem isOneF_taint : Cert (.block (isOne sF)) := ⟨_, by taint_decide⟩
theorem onPass_taint : Cert (.block onPass) := ⟨_, by taint_decide⟩
theorem cmp4_taint : Cert (.block [.ldr .r1 .r8 sStat, .cmp .r1 (.imm 4)]) := ⟨_, by taint_decide⟩

end VG.Proof.RsaKeyGen.Arm.Cand
