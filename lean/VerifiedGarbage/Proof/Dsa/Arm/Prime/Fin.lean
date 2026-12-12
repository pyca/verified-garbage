module

public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.Bignum.Arm.DoubleBackend
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont1
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mr1
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mr6
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.St
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Taint8
public import VerifiedGarbage.Proof.Dsa.ProbablePrimeContract
public import VerifiedGarbage.Proof.MillerRabin.Arm.Backend
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Exp7
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Instr
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont5
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont8
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mr2
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Seqs
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Taint7
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Trial2
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Vals
import VerifiedGarbage.Proof.Dsa.Generation.Primality
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MillerRabin.Arm.Body
import VerifiedGarbage.Proof.Rc2.PairMem
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St

/-! # A candidate on ARMv7: the pieces of an iteration of Miller–Rabin

`avFlag_vp`: Z iff `rand` is too short for the witness of iteration `k`;
the header words set with `MS` kept (`St.psetSM`); `isOne` with `MS` kept
(`St.pisOneM`); the counts `mrS` (`mrS_fst`, `mrS_snd_le`); and the stage
after the loop (`QS`): `sStat` is 0 if `rand` was too short, 1 for a
probable prime and 3 for a composite, and `sUsed` the octets read.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Operand)
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.RsaKeyGen (goS shapeOf itersOf)
open VG.Proof.Dsa.Generation (DMrAt dmrS dwit dres)
open VG.Impl.RsaKeyGen.Arm.Key (isOne)

/-- The status after Miller–Rabin. -/
def statQ (P : CP) (σ : State) : Nat :=
  match resP P σ with
  | none => 0
  | some (true, _) => 1
  | some (false, _) => 3

/-- The octets read after Miller–Rabin. -/
def usedQ (P : CP) (σ : State) : Nat :=
  match resP P σ with
  | some (_, rest) => P.rl - rest.length
  | none => P.D * Nt P

/-- After Miller–Rabin. -/
abbrev QS (P : CP) (E : State → Prop) : State → State → Prop :=
  St P E (AB2 P) LB2 (fun σ => upd (upd (V3 P σ) sUsed (usedQ P σ)) sStat (statQ P σ)) [sStat, sUsed]

/-- Before an iteration, at the witness `k`. -/
abbrev SI (P : CP) (E : State → Prop) (k : Nat) (σ s : State) : Prop :=
  St P E (AB2 P) LB2 (VI P k) LSI σ s ∧ MS P σ s

theorem avFlag_eq : Impl.Dsa.Arm.ProbablePrime.avFlag = ([(Reg.r1, aoRl)].map fun p => Instr.ldrSp p.1 p.2) ++
    (([.ldr .r2 .r8 sUsed, .dp .sub .r1 .r1 (.reg .r2)] : List Instr) ++
      (([(Reg.r2, aoPl)].map fun p => Instr.ldrSp p.1 p.2) ++ carryTail)) := rfl

theorem mrS_fst (c D : Nat) (r : Spec.RsaKeyGen.Rand) : ∀ k, (dmrS c D r k).1 = k + 1
  | 0 => rfl
  | k + 1 => by simp only [dmrS, mrS_fst c D r k]

theorem mrS_snd_le (c D : Nat) (r : Spec.RsaKeyGen.Rand) : ∀ k, (dmrS c D r k).2 ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    simp only [dmrS]
    have := mrS_snd_le c D r k
    split <;> omega_using [this]

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `setS d v`, keeping `MS`. -/
theorem St.psetSM {d v : Nat} (cert : Cert (.block (setS d v))) (hd : LsOk d)
    (hv : encodable (BitVec.ofNat 32 v) = true) (hv' : v < 2 ^ 32) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (.block (setS d v))
      (fun σ s => St P E A L (fun σ => upd (V σ) d v) (d :: LS) σ s ∧ MS P σ s) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m⟩ => by
    unfold setS
    refine wp_mov (op2_imm hv) fun s1 u1 => ?_
    have h1 := h.of_rest (u1.rest (ws := [.r1]) (by simp)) u1.mem
    have hw1 := hw.of_upd u1 (by decide) (by decide) (by decide)
    refine h1.strM (m.of_upd u1) hw1 hd fun t ht hwt mt _ => WP.block_nil ⟨⟨e, ?_, hwt⟩, mt⟩
    rwa [u1.gpr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv'] at ht

/-- `St.pisOne`, keeping `MS`. -/
theorem St.pisOneM {d : Nat} (cert : Cert (.block (isOne d))) (hd : d ∈ LS) (bit : ∀ σ, E σ → V σ d ≤ 1) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (.block (isOne d))
      fun σ s => (St P E A L V LS σ s ∧ MS P σ s) ∧ s.z = decide (V σ d = 1) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m⟩ => by
    unfold isOne
    refine h.ldrM m hw hd (r := .r1) (by decide) fun s1 h1 hw1 m1 u1 => ?_
    refine wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil ⟨⟨⟨e, h1.of_rest (f.rest []) f.mem,
      hw1.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩, m1.of_rest (f.rest []) f.mem⟩, ?_⟩
    rw [z, u1.gpr]
    have := bit σ e
    rcases (by omega_using [this] : V σ d = 0 ∨ V σ d = 1) with h0 | h0 <;> rw [h0] <;> decide

/-- `avFlag`: Z iff `rand` is too short for the witness of iteration `k`. -/
theorem avFlag_vp {k : Nat} (hk : ∀ σ, E σ → P.D * k ≤ P.rl) :
    VP (SI P E k) (.block Impl.Dsa.Arm.ProbablePrime.avFlag)
      (fun σ s => SI P E k σ s ∧ s.z = decide (¬ P.D * k + P.D ≤ P.rl)) := by
  have vU : ∀ σ, VI P k σ sUsed = P.D * k := fun σ => by
    simp (config := {decide := true}) only [VI, upd, ↓reduceIte]
  rw [avFlag_eq]
  refine VP.block_append (G := fun σ s => SI P E k σ s ∧ s.gpr .r1 = BitVec.ofNat 32 P.rl) ?_
    (VP.block_append (G := fun σ s => SI P E k σ s ∧ s.gpr .r1 = BitVec.ofNat 32 (P.rl - P.D * k)) ?_
    (VP.block_append (G := fun σ s => SI P E k σ s ∧ s.gpr .r1 = BitVec.ofNat 32 (P.rl - P.D * k) ∧
      s.gpr .r2 = BitVec.ofNat 32 P.D) ?_ ?_))
  · refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by
      rw [h₁.1.2.1.sp, h₁.1.2.1.pre.sp, h₂.1.2.1.sp, h₂.1.2.1.pre.sp]) fun σ s ⟨⟨e, h, hw⟩, m⟩ => ?_
    refine h.ldrSp (o := aoRl) (by decide) fun s1 u1 => WP.block_nil ?_
    have r1 := u1.rest (ws := [.r1]) (by simp)
    exact ⟨⟨⟨e, h.of_rest r1 u1.mem, hw.rest r1⟩, m.of_upd u1⟩, by rw [u1.gpr, h.pre.aRl]⟩
  · refine VP.kv avUsed_taint (fun _ _ h => h.1.1.2.2) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p1⟩ => ?_
    have pre := h.pre
    have rlt := pre.rlt
    have hk' := hk σ e
    refine h.ldrM m hw (d := sUsed) (by decide) (by decide) fun t ht hwt mt u => ?_
    refine wp_dp (op2_reg _ _) fun t2 u2 => WP.block_nil ?_
    have r2 := u2.rest (ws := [.r1]) (by simp)
    refine ⟨⟨⟨e, ht.of_rest r2 u2.mem, hwt.rest r2⟩, mt.of_upd u2⟩, ?_⟩
    rw [u2.gpr, dpVal, u.other _ (by decide), p1, u.gpr, vU]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hk']
  · refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by
      rw [h₁.1.1.2.1.sp, h₁.1.1.2.1.pre.sp, h₂.1.1.2.1.sp, h₂.1.1.2.1.pre.sp])
      fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p1⟩ => ?_
    refine h.ldrSp (o := aoPl) (by decide) fun s1 u1 => WP.block_nil ?_
    have r1 := u1.rest (ws := [.r2]) (by simp)
    exact ⟨⟨⟨e, h.of_rest r1 u1.mem, hw.rest r1⟩, m.of_upd u1⟩, by rw [u1.other _ (by decide), p1],
      by rw [u1.gpr, h.pre.aPl]⟩
  · refine VP.taint [.r1, .r2] carryTail_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p1, p2⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · rw [h₁.2.1, h₂.2.1]
      · rw [h₁.2.2, h₂.2.2]
    have pre := h.pre
    have hr : P.rl < 2 ^ 32 := pre.rlt
    have hl : P.D < 2 ^ 32 := by have := pre.k2; have := pre.sizes; omega_arith
    have hk' := hk σ e
    refine carry_ok fun s1 r1' m1 v1 => wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil
      ⟨⟨⟨e, (h.of_rest r1' m1).of_rest (f.rest []) f.mem,
        (hw.rest r1').of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩,
        (m.of_rest r1' m1).of_rest (f.rest []) f.mem⟩, ?_⟩
    rw [z, v1, p1, p2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P.rl - P.D * k < 2 ^ 32 by omega_using [hr]),
      Nat.mod_eq_of_lt hl]
    by_cases hc : P.D ≤ P.rl - P.D * k
    · simp [hc]; omega_using [hk', hc]
    · simp [hc]; omega_using [hc]

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: a witness that passed (`St.ponPass`)

`i += 1`, `uniform +=` the witness's flag, and `sStat := 4` if more
witnesses are needed (`i ≤ 16` or `uniform < checks`), else 1.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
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

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: after the round (`tail_vp`)

Whether the witness passed is public (`rv_pass`: it is whether Miller–Rabin
did not end there with a composite, `passS`); if it did, the counts are
advanced, and the iteration goes on (`MRS`, `sStat = 4`) or ends with a
probable prime; if not, it ends with a composite (`QS`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.RsaKeyGen (goS shapeOf itersOf)
open VG.Proof.Dsa.Generation (DMrAt dmrS dwit dres)
open VG.Impl.RsaKeyGen.Arm.Key (isOne)

/-- After an iteration that goes on: `sStat = 4`. -/
abbrev MRS (P : CP) (E : State → Prop) (n : Nat) (σ s : State) : Prop :=
  1 ≤ n ∧ n ≤ Nt P + 1 ∧ DMrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.D (rB P σ) (Nt P + 1 - n) (n - 1) ∧
    St P E (AB2 P) LB2 (fun σ => upd (VI P (Nt P + 1 - n) σ) sStat 4) (sStat :: LSI) σ s ∧ MS P σ s

/-- After an iteration, before its comparison. -/
abbrev GQ (P : CP) (E : State → Prop) (n : Nat) (σ s : State) : Prop :=
  (n = 0 ∧ QS P E σ s) ∨ (0 < n ∧ MRS P E n σ s)

theorem go_iff (a b c : Nat) :
    (decide (a + 1 < 17) || decide (b < c)) = decide (a + 1 ≤ Spec.RsaKeyGen.blindedChecks ∨ b < c) := by
  by_cases h1 : a + 1 < 17 <;> by_cases h2 : b < c <;> simp [h1, h2, Spec.RsaKeyGen.blindedChecks] <;> omega_using [h1]

section
variable {P : CP} {E : State → Prop}

/-- Whether witness `k` passes, from the public candidate and tape. -/
def passQ (P : CP) (k : Nat) : Bool := Proof.MillerRabin.Round.round P.cand (dwit P.cand P.D P.rnd (P.D * k)).1

theorem rv_pass {σ : State} (pre : In P σ) (k : Nat) :
    Proof.MillerRabin.Round.round (cv P σ) (wf P σ k).1 = passQ P k := by
  unfold passQ wf; rw [pre.cand, pre.rnd]

theorem round_eq (c b : Nat) : Proof.MillerRabin.Round.round c b =
    Spec.RsaKeyGen.mrIteration c (Spec.Rsa.splitTwos (c - 1)).1 (Spec.Rsa.splitTwos (c - 1)).2 b := rfl

/-- The values of the header words in an iteration. -/
theorem vF_vals (σ : State) (k : Nat) :
    upd (VF P k σ) sF (rv P σ k) sI = (dmrS (cv P σ) P.D (rB P σ) k).1 ∧
    upd (VF P k σ) sF (rv P σ k) sUni = (dmrS (cv P σ) P.D (rB P σ) k).2 ∧
    upd (VF P k σ) sF (rv P σ k) sU = b2n (wf P σ k).2 ∧
    upd (VF P k σ) sF (rv P σ k) sChk = chP P ∧
    upd (VF P k σ) sF (rv P σ k) sUsed = P.D * k + P.D ∧
    upd (VF P k σ) sF (rv P σ k) sF = rv P σ k := by
  simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]

/-- The iteration's end, after the round. -/
theorem tail_vp {n : Nat} (hE : ∀ σ, E σ → In P σ ∧ EM P σ) (hn : n ≤ Nt P) :
    VP (fun σ s => St P (EK P E (Nt P - n) n) (AF P (Nt P - n)) LF
        (fun σ => upd (VF P (Nt P - n) σ) sF (rv P σ (Nt P - n))) (sF :: LSF) σ s ∧ MS P σ s)
      (seqs [.block (isOne sF), .ite .eq (.block onPass) (.block (setS sStat 3))]) (GQ P E n) := by
  have hk1 : Nt P + 1 - n = Nt P - n + 1 := by omega_using [hn]
  simp only [seqs]
  refine VP.seq (St.pisOneM isOneF_taint (by simp) fun σ _ => by
    simp only [upd_self]; exact VG.Proof.Rsa.b2n_le _) ?_
  refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) ?_ ?_
  · obtain ⟨e₁, mr₁, av₁⟩ := h₁.1.1.1
    obtain ⟨e₂, mr₂, av₂⟩ := h₂.1.1.1
    rw [isa_eq, isa_eq, h₁.2, h₂.2]
    simp only [upd_self, rv]
    rw [rv_pass (hE σ₁ e₁).1, rv_pass (hE σ₂ e₂).1]
  · refine VP.ofImp (p := passQ P (Nt P - n) = true) (fun σ s h => ?_) fun hp => ?_
    · obtain ⟨e, mr, av⟩ := h.1.1.1.1
      have z := h.1.2
      rw [isa_eq, z] at h
      have h1 := h.2
      simp only [upd_self, rv, Option.some.injEq, decide_eq_true_eq] at h1
      rw [← rv_pass (hE σ e).1 (Nt P - n)]
      revert h1; unfold b2n; split <;> simp_all
    refine (St.ponPass (by simp) (by simp) (by simp) (by simp) fun σ ek => ?_).mono (fun σ s h => h.1.1)
      fun σ s ⟨⟨⟨e, mr, av⟩, h, hw⟩, m⟩ => ?_
    · have e := ek.1
      obtain ⟨vI, vUni, vU, vChk, -, -⟩ := vF_vals (P := P) σ (Nt P - n)
      rw [vI, vUni, vU, vChk, mrS_fst]
      have := mrS_snd_le (cv P σ) P.D (rB P σ) (Nt P - n)
      have hc : chP P ≤ 128 := by simp only [chP, Spec.Dsa.primeChecks]; split <;> decide
      have := VG.Proof.Rsa.b2n_le (wf P σ (Nt P - n)).2
      have av := ek.2.2
      have sz := (hE σ e).1.sizes
      have := (hE σ e).1.rlt
      have : Nt P - n + 1 ≤ P.rl / 24 := by
        rw [Nat.le_div_iff_mul_le (by decide)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (show 24 ≤ P.D by omega_using [sz]))
          (by rw [Nat.mul_comm, Nat.mul_succ]; omega_using [av])
      refine ⟨by omega_arith, by omega_arith, by omega_arith, by omega_using [hc]⟩
    · obtain ⟨pre, hm⟩ := hE σ e
      obtain ⟨-, hwb, -⟩ := mr_facts pre hm
      have hpass : Spec.RsaKeyGen.mrIteration (cv P σ) (taP P σ) (tmP P σ) (dwit (cv P σ) P.D (rB P σ)
          (P.D * (Nt P - n))).1 = true := by
        have := rv_pass pre (Nt P - n)
        rw [hp, round_eq] at this
        exact this
      obtain ⟨vI, vUni, vU, vChk, vUsed, -⟩ := vF_vals (P := P) σ (Nt P - n)
      have hgo : ((decide ((dmrS (cv P σ) P.D (rB P σ) (Nt P - n)).1 + 1 < 17) ||
          decide ((dmrS (cv P σ) P.D (rB P σ) (Nt P - n)).2 + b2n (wf P σ (Nt P - n)).2 < chP P)) = true) ↔
          goS (chP P) (dmrS (cv P σ) P.D (rB P σ) (Nt P - n + 1)) := by
        rw [go_iff, decide_eq_true_eq]
        exact Iff.rfl
      have hAF : ∀ j ∈ LB2, j ∈ LF ∧ AF P (Nt P - n) σ j = AB2 P σ j := fun j hj =>
        ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj),
          by simp only [AF, AW]; rw [upd_ne _ _ (by revert hj; revert j; decide),
          upd_ne _ _ (by revert hj; revert j; decide)]⟩
      have hD : 0 < P.D := by have := pre.sizes; omega_using [this]
      by_cases hg : goS (chP P) (dmrS (cv P σ) P.D (rB P σ) (Nt P - n + 1))
      · obtain ⟨hn0, mr'⟩ := VG.Proof.Dsa.Generation.dmrAt_next mr hwb hD (by rw [rB_length]; exact av) hpass hg
        refine .inr ⟨hn0, by omega_using [hn0], by omega_using [hn], by rw [hk1, show n - 1 = n - 1 from rfl]; exact
          (show Nt P - n + 1 = Nt P + 1 - n by omega_using [hn]) ▸ mr', ?_, m⟩
        rw [hk1]
        refine ⟨e, h.mono hAF fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          split
          · rfl
          · exact absurd (hgo.mpr hg) ‹_›
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          simp only [Nat.mul_succ]
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
      · obtain ⟨hn0, hres⟩ := VG.Proof.Dsa.Generation.dmrAt_done mr hwb hD (by rw [rB_length]; exact av) hpass hg
        have hres' : resP P σ = some (true, (rB P σ).drop (P.D * (Nt P - n) + P.D)) := hres
        refine .inl ⟨hn0, e, h.mono hAF fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          split
          · exact absurd (hgo.mp ‹_›) hg
          · unfold statQ; rw [hres']
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW]
          unfold usedQ; rw [hres']
          dsimp only
          rw [List.length_drop, rB_length]
          omega_using [av]
  · refine VP.ofImp (p := passQ P (Nt P - n) = false) (fun σ s h => ?_) fun hp => ?_
    · obtain ⟨e, mr, av⟩ := h.1.1.1.1
      have z := h.1.2
      rw [isa_eq, z] at h
      have h1 := h.2
      simp only [upd_self, rv, Option.some.injEq, decide_eq_false_iff_not] at h1
      rw [← rv_pass (hE σ e).1 (Nt P - n)]
      revert h1; unfold b2n; split <;> simp_all
    refine (St.psetSM stat3_taint (by decide) (by decide) (by decide)).mono (fun σ s h => h.1.1)
      fun σ s ⟨⟨⟨e, mr, av⟩, h, hw⟩, m⟩ => ?_
    obtain ⟨pre, hm⟩ := hE σ e
    obtain ⟨-, hwb, -⟩ := mr_facts pre hm
    have hfail : Spec.RsaKeyGen.mrIteration (cv P σ) (taP P σ) (tmP P σ) (dwit (cv P σ) P.D (rB P σ)
        (P.D * (Nt P - n))).1 = false := by
      have := rv_pass pre (Nt P - n)
      rw [hp, round_eq] at this
      exact this
    obtain ⟨-, -, -, -, vUsed, -⟩ := vF_vals (P := P) σ (Nt P - n)
    obtain ⟨hn0, hres⟩ := VG.Proof.Dsa.Generation.dmrAt_fail mr hwb (by have := pre.sizes; omega_using [this])
      (by rw [rB_length]; exact av) hfail
    have hres' : resP P σ = some (false, (rB P σ).drop (P.D * (Nt P - n) + P.D)) := hres
    have hAF : ∀ j ∈ LB2, j ∈ LF ∧ AF P (Nt P - n) σ j = AB2 P σ j := fun j hj =>
      ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj),
        by simp only [AF, AW]; rw [upd_ne _ _ (by revert hj; revert j; decide),
          upd_ne _ _ (by revert hj; revert j; decide)]⟩
    refine .inl ⟨hn0, e, h.mono hAF fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp (config := {decide := true}) only [upd, ↓reduceIte]
      unfold statQ; rw [hres']
    · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW]
      unfold usedQ; rw [hres']
      dsimp only
      rw [List.length_drop, rB_length]
      omega_using [av]

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: the round on the witness (`mrCall_vp`)

The witness into Montgomery multiplication's array 1, times `R² mod c` into
its array 5 (its Montgomery form), the round's working space (`wsLen_vp`),
the round (`round_vp`), the context, and its result into `sF`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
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

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: Miller–Rabin (`millerRabin_vp`)

An iteration (`mrBody_vp`): Z iff it goes on, which the branches decide; and
the loop of iterations from `mrInit`, to the stage `QS`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.RsaKeyGen (goS shapeOf itersOf)
open VG.Proof.Dsa.Generation (DMrAt dmrS dwit dres)
open VG.Proof.MillerRabin.Arm (RoundImpl)

section
variable {P : CP} {E : State → Prop}

/-- The comparison ending an iteration: Z iff it goes on. -/
theorem cmp4_vp {n : Nat} : VP (GQ P E n) (.block [.ldr .r1 .r8 sStat, .cmp .r1 (.imm 4)])
    (fun σ s => isa.eval .eq s = some (decide (0 < n)) ∧ (n = 0 → QS P E σ s) ∧ (0 < n → MRI P E n σ s)) :=
  VP.kv cmp4_taint (fun _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩; exacts [h.2.2, h.2.2.2.1.2.2]) fun σ s h => by
    rcases h with ⟨h0, e, k, hw⟩ | ⟨hp, h1, h2, mr, ⟨e, k, hw⟩, m⟩
    · refine k.ldr hw (d := sStat) (by simp) (r := .r1) (by decide) fun s1 k1 hw1 u1 => ?_
      refine wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil ⟨?_, fun _ => ⟨e, k1.of_rest (f.rest []) f.mem,
        hw1.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩, fun h => absurd h (by omega_using [h0])⟩
      rw [isa_eq, z, u1.gpr, h0]
      simp only [upd_self]
      unfold statQ
      split <;> decide
    · refine k.ldr hw (d := sStat) (by simp) (r := .r1) (by decide) fun s1 k1 hw1 u1 => ?_
      refine wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil ⟨?_, fun h => absurd h (by omega_using [hp]),
        fun _ => ⟨h1, h2, mr, ⟨e, (k1.of_rest (f.rest []) f.mem).mono (fun j hj => ⟨hj, rfl⟩)
          (fun d hd => ⟨List.mem_cons_of_mem _ hd, upd_ne _ _ (by revert hd; revert d; decide)⟩),
          hw1.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩,
          (m.of_rest (u1.rest (ws := [.r1]) (by simp)) u1.mem).of_rest (f.rest []) f.mem⟩⟩
      rw [isa_eq, z, u1.gpr]
      simp only [upd_self, decide_eq_true hp]
      rfl

/-- An iteration of Miller–Rabin, `n + 1` of them left. -/
theorem mrBody_vp (v : RoundImpl) (M : CallOp) (hE : ∀ σ, E σ → In P σ ∧ EM P σ) (n : Nat) :
    VP (MRI P E (n + 1)) (Impl.Dsa.Arm.ProbablePrime.mrBody v.name v.code M.op)
      (fun σ s => isa.eval .eq s = some (decide (0 < n)) ∧ (n = 0 → QS P E σ s) ∧ (0 < n → MRI P E n σ s)) := by
  refine VP.ofImp (p := n ≤ Nt P) (fun σ s h => by have := h.2.1; omega_using [this]) fun hn => ?_
  have hk : Nt P + 1 - (n + 1) = Nt P - n := by omega_using []
  simp only [Impl.Dsa.Arm.ProbablePrime.mrBody, seqs]
  refine (VP.seq (avFlag_vp (E := fun σ => E σ ∧ DMrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.D (rB P σ) (Nt P - n) n)
    (k := Nt P - n) (fun σ e => by have := e.2.used; rwa [rB_length] at this))
    (VP.seq (VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [isa_eq, isa_eq, h₁.2, h₂.2]) ?_ ?_) cmp4_vp)).mono
    (fun σ s ⟨_, _, mr, st, m⟩ => by
      rw [hk, Nat.add_sub_cancel] at mr
      rw [hk] at st
      exact ⟨⟨⟨st.1, mr⟩, st.2.1, st.2.2⟩, m⟩) (fun _ _ h => h)
  · refine VP.ofImp (p := ¬ P.D * (Nt P - n) + P.D ≤ P.rl) (fun σ s h => by
      have := h.2; rw [isa_eq, h.1.2] at this; simpa using this) fun hna => ?_
    refine (St.psetSM stat0_taint (by decide) (by decide) (by decide)).mono (fun σ s h => h.1.1)
      fun σ s ⟨⟨⟨e, mr⟩, h, hw⟩, m⟩ => ?_
    obtain ⟨pre, hm⟩ := hE σ e
    obtain ⟨-, hwb, -⟩ := mr_facts pre hm
    obtain ⟨hn0, hres⟩ := VG.Proof.Dsa.Generation.dmrAt_short mr hwb (by have := pre.sizes; omega_using [this])
      (by rw [rB_length]; exact hna)
    have hres' : resP P σ = none := hres
    refine .inl ⟨hn0, e, h.mono (fun j hj => ⟨hj, rfl⟩) fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp (config := {decide := true}) only [upd, ↓reduceIte]
      unfold statQ; rw [hres']
    · simp (config := {decide := true}) only [upd, ↓reduceIte, VI]
      unfold usedQ; rw [hres', hn0, Nat.sub_zero]
  · refine VP.ofImp (p := P.D * (Nt P - n) + P.D ≤ P.rl) (fun σ s h => by
      have := h.2; rw [isa_eq, h.1.2] at this; simpa using this) fun hav => ?_
    rw [List.append_assoc, List.append_assoc]
    exact (VP.seqs_app (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (witnessLoad_vp (E := EK P E (Nt P - n) n) (k := Nt P - n) fun σ e => ⟨(hE σ e.1).1, e.2.2⟩)
      (VP.seqs_app (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (witnessFix_vp fun σ e => e.2.2)
        (VP.seqs_app (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (mrCall_vp v M) (tail_vp hE hn)))).mono
      (fun σ s ⟨⟨⟨⟨⟨e, mr⟩, h, hw⟩, m⟩, _⟩, _⟩ => ⟨⟨⟨e, mr, hav⟩, h, hw⟩, m⟩) (fun _ _ h => h)

/-- Miller–Rabin on the candidate, from its Montgomery forms of 1 and −1. -/
theorem millerRabin_vp (v : RoundImpl) (M : CallOp) (hE : ∀ σ, E σ → In P σ ∧ EM P σ) :
    VP (SM P E) (Impl.Dsa.Arm.ProbablePrime.millerRabin v.name v.code M.op) (QS P E) :=
  (mrInit_vp hE).seq (VP.loop (I := MRI P E) (mrBody_vp v M hE) (Nt P))

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # DSA's probable-prime test on ARMv7: the result

`finish r` writes the octets read in `r3` to `used` and returns `r`
(`finish_vp`). After Miller–Rabin (`mrResult_vp`) its status 0, 1 or 3 is
the test's 0, 1 or 2, with the octets read; a candidate that trial division
rejects returns 2 having read none. Both are the specification's: the status
`statD` and the octets read `usedD` of `probablePrime` (`res`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.MillerRabin.Arm (RoundImpl)

/-- The test's status and the octets it read. -/
def statD (P : CP) (σ : State) : Nat := Proof.Dsa.ProbablePrime.status (res P σ)
def usedD (P : CP) (σ : State) : Nat :=
  match res P σ with
  | some (_, rest) => P.rl - rest.length
  | none => 0

/-- The end: the status `st` and `used`. -/
abbrev RF (P : CP) (E : State → Prop) (st : State → Nat) (used : State → Nat) (σ s : State) : Prop :=
  E σ ∧ Bk P σ s ∧ (s.gpr .r0).toNat = st σ ∧ Spec.Rsa.wordsAt s.mem (State.addr P.uP) 1 = [BitVec.ofNat 64 (used σ)]

theorem finish_eq (r : Nat) : finish r = ([.ldrSp .r2 foUsed] : List Instr) ++ finTail r := rfl

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

theorem In.uW {σ : State} (pre : In P σ) : P.rU ∈ σ.wr := by rw [pre.wr]; simp

/-- `used := r3`, and `r` returned. -/
theorem finish_vp {r : Nat} {u : State → Nat}
    (cert : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [.r2]) (.block (finTail r)) hc).isSome = true)
    (henc : encodable (BitVec.ofNat 32 r) = true) (hr : r < 2 ^ 32) :
    VP (fun σ s => (E σ ∧ Bk P σ s) ∧ s.gpr .r3 = BitVec.ofNat 32 (u σ) ∧ u σ < 2 ^ 32)
      (.block (finish r)) (RF P E (fun _ => r) u) := by
  rw [finish_eq]
  refine VP.block_append (G := fun σ s => ((E σ ∧ Bk P σ s) ∧
    s.gpr .r3 = BitVec.ofNat 32 (u σ) ∧ u σ < 2 ^ 32) ∧ s.gpr .r2 = P.uP) ?_ ?_
  · show VP _ (.block ([(Reg.r2, foUsed)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h⟩, p3, hu⟩ => ?_
    · rw [h₁.1.2.sp, h₁.1.2.pre.sp, h₂.1.2.sp, h₂.1.2.pre.sp]
    refine h.ldrSp (o := foUsed) (by decide) fun t u1 => WP.block_nil ⟨⟨⟨e, h.of_upd u1⟩,
      by rw [u1.other _ (by decide), p3], hu⟩, by rw [u1.gpr, h.pre.wU]⟩
  · refine VP.taint [.r2] cert (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨⟨e, h⟩, p3, hu⟩, p2⟩ => ?_
    · simp only [List.mem_singleton]; rintro r rfl; rw [h₁.2, h₂.2]
    have pre := h.pre
    have fU := pre.fU
    have wa : InRegions s.wr (State.addr P.uP) 4 :=
      ⟨_, by rw [h.wr]; exact pre.uW, by
        simpa using Offset.contains_base (State.addr P.uP) (d := 0) (n := 4) (k := 8) (by decide) (by decide)⟩
    have wb : InRegions s.wr (State.addr P.uP + BitVec.ofNat 64 4) 4 :=
      ⟨_, by rw [h.wr]; exact pre.uW, Offset.contains_base (State.addr P.uP) (d := 4) (n := 4) (k := 8) (by decide)
        (by decide)⟩
    refine wp_str (a := State.addr P.uP) (by decide) (by rw [p2, BitVec.add_zero]) wa fun s1 m1 => ?_
    refine wp_mov (op2_imm (by decide)) fun s2 u2 => ?_
    refine wp_str (a := State.addr P.uP + BitVec.ofNat 64 4) (by decide)
      (by rw [u2.other _ (by decide), m1.gpr, p2]; exact addr_add (by omega_using [fU])) (by rw [u2.wr, m1.wr]; exact wb)
      fun s3 m3 => ?_
    refine wp_mov (op2_imm henc) fun t u4 => WP.block_nil ?_
    have mt : t.mem = s.mem.writeW (State.addr P.uP) (0#32 ++ BitVec.ofNat 32 (u σ)) := by
      rw [u4.mem, m3.mem, u2.gpr, u2.mem, m1.mem, ← p3, VG.Proof.Rc2.Word32.write64_pair]
      rfl
    have fr : Frame [P.rU] s.mem t.mem := by
      rw [mt]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have rt : Rest [.r0, .r1] s t := (m1.rest _).trans ((u2.rest (by simp)).trans ((m3.rest _).trans (u4.rest (by simp))))
    refine ⟨e, h.of_frame (fr.mono fun r' hr => by simp only [List.mem_singleton] at hr; subst hr; simp)
      rt.sp rt.rd rt.wr, ?_, ?_⟩
    · rw [u4.gpr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
    · simp only [Spec.Rsa.wordsAt, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, BitVec.add_zero]
      rw [mt, Mem.readW_writeW_self64]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
      simp
      omega_using [hu]

/-- The status from Miller–Rabin's result. -/
def statS : Option (Bool × Spec.RsaKeyGen.Rand) → Nat
  | none => 0
  | some (true, _) => 1
  | some (false, _) => 3

theorem statQ_eq {σ : State} (pre : In P σ) : statQ P σ = statS (resQ P) := by
  unfold statQ; rw [resP_eq pre]
  rcases resQ P with _ | ⟨_ | _, _⟩ <;> rfl

/-- The comparison of `sStat` with `c`, keeping `X`. -/
theorem statCmp_vp {c : BitVec 32} {k : Nat} {X : State → State → Prop}
    (cert : Cert (.block [.ldr .r1 .r8 sStat, .cmp .r1 (.imm c)]))
    (hc : encodable c = true) (hz : ∀ v ∈ [0, 1, 3], (BitVec.ofNat 32 v - c == 0) = decide (v = k))
    (hX : ∀ σ s t, X σ s → t.mem = s.mem → Rest [.r1] s t → X σ t) :
    VP (fun σ s => QS P E σ s ∧ X σ s) (.block [.ldr .r1 .r8 sStat, .cmp .r1 (.imm c)])
      (fun σ s => (QS P E σ s ∧ X σ s) ∧ s.z = decide (statQ P σ = k)) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, x⟩ => by
    refine h.ldr hw (d := sStat) (by simp) (r := .r1) (by decide) fun s1 h1 hw1 u1 => ?_
    refine wp_cmp (op2_imm hc) fun t f z => WP.block_nil ⟨⟨⟨e, h1.of_rest (f.rest []) f.mem,
      hw1.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩,
      hX σ s t x (by rw [f.mem, u1.mem]) ((u1.rest (by simp)).trans (f.rest [.r1]))⟩, ?_⟩
    rw [z, u1.gpr]
    simp only [upd_self]
    unfold statQ
    split
    · exact hz 0 (by simp)
    · exact hz 1 (by simp)
    · exact hz 3 (by simp)

theorem stat_of {σ s : State} {k : Nat} (pre : In P σ) (z : s.z = decide (statQ P σ = k))
    {b : Bool} (t : isa.eval .eq s = some b) : decide (statS (resQ P) = k) = b := by
  rw [isa_eq, z, statQ_eq pre] at t
  simpa using t

/-- The test's result is the public one. -/
theorem res_eq (hE : ∀ σ, E σ → In P σ ∧ EM P σ) {σ : State} (e : E σ) : res P σ = resQ P := by
  rw [(mr_facts (hE σ e).1 (hE σ e).2).1, resP_eq (hE σ e).1]

theorem usedQ_some {σ : State} (pre : In P σ) {b : Bool} {r : Spec.RsaKeyGen.Rand} (h : resQ P = some (b, r)) :
    usedQ P σ = P.rl - r.length := by
  unfold usedQ; rw [resP_eq pre, h]

/-- `r3 := [sUsed]` and the comparison of the status with 1. -/
theorem usedCmp_vp :
    VP (QS P E) (.block [.ldr .r3 .r8 sUsed, .ldr .r1 .r8 sStat, .cmp .r1 (.imm 1)])
      (fun σ s => (QS P E σ s ∧ s.gpr .r3 = BitVec.ofNat 32 (usedQ P σ)) ∧ s.z = decide (statQ P σ = 1)) := by
  show VP _ (.block (([.ldr .r3 .r8 sUsed] : List Instr) ++ [.ldr .r1 .r8 sStat, .cmp .r1 (.imm 1)])) _
  refine VP.block_append (VP.kv ldrUsed_taint (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ =>
    h.ldr hw (d := sUsed) (by simp) (r := .r3) (by decide) fun t ht hwt u => WP.block_nil
      ⟨⟨e, ht, hwt⟩, by rw [u.gpr]; simp (config := {decide := true}) only [upd, ↓reduceIte]⟩)
    (statCmp_vp stat1_cmp_taint (by decide) (by decide) fun σ s t x _ r => by rw [r.gpr _ (by decide), x])

/-- The end from `QS`, with `r3 := u`. -/
theorem qsFinish_vp {r : Nat} {u : State → Nat} {X : State → State → Prop}
    (cert : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [.r2]) (.block (finTail r)) hc).isSome = true)
    (henc : encodable (BitVec.ofNat 32 r) = true) (hr : r < 2 ^ 32) (hu : ∀ σ, E σ → u σ < 2 ^ 32)
    (hst : ∀ σ, E σ → statD P σ = r) (hus : ∀ σ, E σ → usedD P σ = u σ) :
    VP (fun σ s => QS P E σ s ∧ s.gpr .r3 = BitVec.ofNat 32 (u σ) ∧ X σ s) (.block (finish r))
      (RF P E (statD P) (usedD P)) :=
  (finish_vp cert henc hr).mono (fun σ s ⟨⟨e, h, _⟩, p3, _⟩ => ⟨⟨e, h.bk⟩, p3, hu σ e⟩)
    fun σ s ⟨e, b, r0, w⟩ => ⟨e, b, by rw [r0, hst σ e], by rw [w, hus σ e]⟩

/-- Miller–Rabin's result. -/
theorem mrResult_vp (hE : ∀ σ, E σ → In P σ ∧ EM P σ) :
    VP (QS P E) Impl.Dsa.Arm.ProbablePrime.mrResult (RF P E (statD P) (usedD P)) := by
  have hs : ∀ σ, E σ → statD P σ = Proof.Dsa.ProbablePrime.status (resQ P) := fun σ e => by
    unfold statD; rw [res_eq hE e]
  have hu : ∀ σ, E σ → usedD P σ = match resQ P with | some (_, rest) => P.rl - rest.length | none => 0 :=
    fun σ e => by unfold usedD; rw [res_eq hE e]
  simp only [Impl.Dsa.Arm.ProbablePrime.mrResult]
  refine VP.seq (G := fun σ s => QS P E σ s ∧ s.z = decide (statQ P σ = 0))
    ((statCmp_vp (X := fun _ _ => True) (k := 0) stat0_cmp_taint (by decide) (by decide)
      fun _ _ _ _ _ _ => trivial).mono (fun σ s h => ⟨h, trivial⟩) fun _ _ h => ⟨h.1.1, h.2⟩) ?_
  refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) ?_ ?_
  · rw [isa_eq, isa_eq, h₁.2, h₂.2, statQ_eq (hE σ₁ h₁.1.1).1, statQ_eq (hE σ₂ h₂.1.1).1]
  · refine VP.ofImp (p := statS (resQ P) = 0) (fun σ s h => by
      have := stat_of (hE σ h.1.1.1).1 h.1.2 h.2; simpa using this) fun h0 => ?_
    have hn : resQ P = none := by
      revert h0; rcases resQ P with _ | ⟨_ | _, _⟩ <;> simp [statS]
    refine VP.block_append (G := fun σ s => QS P E σ s ∧ s.gpr .r3 = BitVec.ofNat 32 0 ∧ True)
      (VP.taint [] mov30_taint (fun _ _ _ _ _ _ r hr => absurd hr List.not_mem_nil)
        fun σ s ⟨⟨⟨e, h, hw⟩, _⟩, _⟩ => wp_mov (op2_imm (by decide)) fun t u => WP.block_nil
          ⟨⟨e, h.of_rest (u.rest (ws := [.r3]) (by simp)) u.mem, hw.of_upd u (by decide) (by decide) (by decide)⟩, u.gpr, trivial⟩)
      (qsFinish_vp (u := fun _ => 0) finTail0_taint (by decide) (by decide) (fun _ _ => by decide)
        (fun σ e => by rw [hs σ e, hn]; rfl) fun σ e => by rw [hu σ e, hn])
  · refine VP.ofImp (p := statS (resQ P) ≠ 0) (fun σ s h => by
      have := stat_of (hE σ h.1.1.1).1 h.1.2 h.2; simpa using this) fun hs0 => ?_
    obtain ⟨b, rest, hq⟩ : ∃ b rest, resQ P = some (b, rest) := by
      revert hs0; rcases resQ P with _ | ⟨b, rest⟩ <;> simp [statS]
    have hul : ∀ σ, E σ → usedQ P σ < 2 ^ 32 := fun σ e => by
      rw [usedQ_some (hE σ e).1 hq]; have := (hE σ e).1.rlt; omega_using [this]
    have hus : ∀ σ, E σ → usedD P σ = usedQ P σ := fun σ e => by
      rw [hu σ e, hq, usedQ_some (hE σ e).1 hq]
    refine VP.seq (usedCmp_vp.mono (fun σ s h => h.1.1) fun _ _ h => h) ?_
    refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) ?_ ?_
    · rw [isa_eq, isa_eq, h₁.2, h₂.2, statQ_eq (hE σ₁ h₁.1.1.1).1, statQ_eq (hE σ₂ h₂.1.1.1).1]
    · refine VP.ofImp (p := b = true) (fun σ s h => by
        have := stat_of (hE σ h.1.1.1.1).1 h.1.2 h.2; rw [hq] at this
        revert this; cases b <;> simp [statS]) fun hb => ?_
      subst hb
      exact qsFinish_vp (X := fun _ _ => True) finTail1_taint (by decide) (by decide) hul
        (fun σ e => by rw [hs σ e, hq]; rfl) hus |>.mono (fun σ s h => ⟨h.1.1.1, h.1.1.2, trivial⟩) fun _ _ h => h
    · refine VP.ofImp (p := b = false) (fun σ s h => by
        have := stat_of (hE σ h.1.1.1.1).1 h.1.2 h.2; rw [hq] at this
        revert this; cases b <;> simp [statS]) fun hb => ?_
      subst hb
      exact qsFinish_vp (X := fun _ _ => True) finTail2_taint (by decide) (by decide) hul
        (fun σ e => by rw [hs σ e, hq]; rfl) hus |>.mono (fun σ s h => ⟨h.1.1.1, h.1.1.2, trivial⟩) fun _ _ h => h

/-- Once the candidate passed trial division. -/
theorem mrPart_vp (v : RoundImpl) (M : CallOp) (D : CallDbl) (hE : ∀ σ, E σ → In P σ ∧ EM P σ) :
    VP (S2 P E) (Impl.Dsa.Arm.ProbablePrime.mrPart v.name v.code M.op D.dbl) (RF P E (statD P) (usedD P)) :=
  VP.seqs_app (a := [sub3 aCm1 aC aOne]) (List.cons_ne_nil _ _) (by simp) cm1_vp
    (VP.seqs_app (b := [montA M.op D.dbl, montB M.op, Impl.Dsa.Arm.ProbablePrime.millerRabin v.name v.code M.op,
        Impl.Dsa.Arm.ProbablePrime.mrResult]) (by simp [expSetup]) (List.cons_ne_nil _ _)
      (expSetup_vp fun σ e => (hE σ e).1)
      ((montA_vp M D).seq ((montB_vp M).seq ((millerRabin_vp v M hE).seq (mrResult_vp hE)))))

/-- Trial division rejected the candidate: 2, having read nothing. -/
theorem composite_vp (hE : ∀ σ, E σ → In P σ ∧ compv P σ = true) :
    VP (S2 P E) (.block (([.mov .r3 (.imm 0)] : List Instr) ++ Impl.Dsa.Arm.ProbablePrime.done 2)) (RF P E (statD P) (usedD P)) := by
  have hr : ∀ σ, E σ → res P σ = some (false, rB P σ) := fun σ e => by
    have pre := (hE σ e).1
    have sz := pre.sizes
    obtain ⟨hodd, hlo, -⟩ := cv_shape (σ := σ) pre
    have h3 : 3 < cv P σ := by
      have : 2 ^ 2 ≤ 2 ^ (P.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega_using [sz])
      omega
    unfold res
    rw [VG.Proof.Dsa.Generation.probablePrime_large h3 hodd, pre.bl]
    have hc := (hE σ e).2
    unfold compv at hc
    rw [hc]; rfl
  refine VP.block_append (G := fun σ s => (E σ ∧ Bk P σ s) ∧ s.gpr .r3 = BitVec.ofNat 32 0 ∧ 0 < 2 ^ 32)
    (VP.taint [] mov30_taint (fun _ _ _ _ _ _ r hr => absurd hr List.not_mem_nil)
      fun σ s ⟨e, h, _⟩ => wp_mov (op2_imm (by decide)) fun t u => WP.block_nil
        ⟨⟨e, h.bk.of_upd u⟩, u.gpr, by decide⟩)
    ((finish_vp (u := fun _ => 0) finTail2_taint (by decide) (by decide)).mono (fun _ _ h => h)
      fun σ s ⟨e, b, r0, w⟩ => ⟨e, b, by rw [r0]; unfold statD; rw [hr σ e]; rfl, by
        rw [w]; unfold usedD; rw [hr σ e]; simp only [rB_length, Nat.sub_self]⟩)

end

end VG.Proof.Dsa.Arm.Prime
