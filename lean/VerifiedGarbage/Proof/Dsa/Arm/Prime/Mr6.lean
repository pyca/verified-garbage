module

public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont10
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mr1
public import VerifiedGarbage.Proof.MillerRabin.Arm.Backend
public import VerifiedGarbage.Proof.MillerRabin.Arm.Contract
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont4
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont5
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mr2
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Seqs
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Taint7
import VerifiedGarbage.Proof.Dsa.Arm.Prime.TaintD
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Vals
import VerifiedGarbage.Proof.Dsa.Generation.Primality
import VerifiedGarbage.Proof.Dsa.Generation.WitnessSlice
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MillerRabin.Arm.Body
import VerifiedGarbage.Proof.Rsa.Arm.KeyWord
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.Octets
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St
import VerifiedGarbage.Proof.RsaKeyGen.MrMont

/-! # A candidate on ARMv7: a witness's octets (`witnessLoad_vp`)

In the iteration of witness `k` (`EK`: it is drawn, at offset `L (k + 1)`
of `rand`): its octets into `[aX]` (`xw`), and `used` advanced.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP sub32)
open VG.Proof.RsaKeyGen (goS shapeOf itersOf)
open VG.Proof.Dsa.Generation (DMrAt dmrS dwit dres)
open VG.Proof.Rsa (b2n)

/-- In the iteration of witness `k`, `n + 1` iterations left, the witness drawn. -/
abbrev EK (P : CP) (E : State → Prop) (k n : Nat) (σ : State) : Prop :=
  E σ ∧ DMrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.D (rB P σ) k n ∧ P.D * k + P.D ≤ P.rl

/-- The offset of the witness's octets that are loaded: the last `len` of its `D`. -/
abbrev wo (P : CP) (k : Nat) : Nat := P.D * k + (P.D - P.len)

/-- The witness's number: its loaded octets. -/
def xw (P : CP) (σ : State) (k : Nat) : Nat := Spec.Rsa.os2ip (VG.Proof.RsaKeyGen.seg (rB P σ) (wo P k) P.len)

section
variable {P : CP}

theorem xw_lt (P : CP) (σ : State) (k : Nat) : xw P σ k < 2 ^ (8 * P.len) := by
  have := VG.Proof.Rsa.lt_of_os2ip (VG.Proof.RsaKeyGen.seg (rB P σ) (wo P k) P.len)
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
  have hl : (VG.Proof.RsaKeyGen.seg (rB P σ) (wo P k) P.len).length ≤ P.len := by
    simp [VG.Proof.RsaKeyGen.seg, Nat.min_le_left]
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega_using [hl]))

/-- The witness's octets. -/
theorem xw_bytes {σ : State} (pre : In P σ) {u : Nat} (hu : u + P.len ≤ P.rl) :
    Spec.Rsa.os2ip (Spec.Rsa.bytesAt σ.mem (State.addr (P.nP + BitVec.ofNat 32 u)) P.len) =
      Spec.Rsa.os2ip (VG.Proof.RsaKeyGen.seg (rB P σ) u P.len) := by
  have := pre.fR; have := pre.sizes
  rw [addr_add (by omega_arith), seg_bytesAt _ _ hu]

/-- The witness's octets are in `rand`. -/
theorem In.witIn {σ : State} (pre : In P σ) {u : Nat} (hu : u + P.len ≤ P.rl) :
    InRegions (σ.rd ++ σ.wr) (State.addr (P.nP + BitVec.ofNat 32 u)) P.len ∧
      (∀ r ∈ P.chg, Region.Disjoint ⟨State.addr (P.nP + BitVec.ofNat 32 u), P.len⟩ r) ∧
      (P.nP + BitVec.ofNat 32 u).toNat + P.len ≤ 2 ^ 32 ∧ 0 < P.len ∧ P.len ≤ P.L := by
  have fR := pre.fR; have sz := pre.sizes; have rlt := pre.rlt
  have ea : State.addr (P.nP + BitVec.ofNat 32 u) = State.addr P.nP + BitVec.ofNat 64 u := addr_add (by omega_using [hu, fR, sz])
  refine ⟨?_, ?_, ?_, by omega_using [sz], sz.2.2.2.1⟩
  · rw [ea]; exact CallLay.inRegions_sub (off := u) (l := P.len) pre.rdR hu (by omega_using [fR])
  · have sub : Region.Sub ⟨State.addr (P.nP + BitVec.ofNat 32 u), P.len⟩ P.rR := by
      rw [ea]; exact Offset.sub_base (State.addr P.nP) (d := u) (n := P.len) (k := P.rl) hu
    intro r hr
    simp only [CP.chg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pre.sR.symm.sub_left sub
    · exact pre.uR.symm.sub_left sub
    · exact pre.rC.sub_left sub
    · exact (pre.rF.sub_right (Offset.sub_base _ (d := 0) (n := 4) (k := 56) (by decide) |> fun s => by
        simpa only [BitVec.add_zero] using s)).sub_left sub
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := u) (by omega_using [hu, fR, sz]), Nat.mod_eq_of_lt (by omega_using [hu, fR, sz])]
    omega_using [hu, fR]

theorem wlBlock_eq : ([.ldrSp .r4 aoR, .ldr .r1 .r8 sUsed, .dp .add .r4 .r4 (.reg .r1), .ldrSp .r6 aoPl,
    .dp .add .r4 .r4 (.reg .r6), .dp .add .r1 .r1 (.reg .r6), .str .r1 .r8 sUsed, .ldrSp .r6 aoEl,
    .dp .sub .r4 .r4 (.reg .r6)] : List Instr) =
    ([(Reg.r4, aoR)].map fun p => Instr.ldrSp p.1 p.2) ++ (([.ldr .r1 .r8 sUsed, .dp .add .r4 .r4 (.reg .r1)] : List Instr) ++
      (([(Reg.r6, aoPl)].map fun p => Instr.ldrSp p.1 p.2) ++
        (([.dp .add .r4 .r4 (.reg .r6), .dp .add .r1 .r1 (.reg .r6), .str .r1 .r8 sUsed] : List Instr) ++
          (([(Reg.r6, aoEl)].map fun p => Instr.ldrSp p.1 p.2) ++ ([.dp .sub .r4 .r4 (.reg .r6)] : List Instr))))) :=
  rfl

/-- The witness's octets into `[aX]`, and `used` advanced by `D`. -/
theorem witnessLoad_vp {E : State → Prop} {k : Nat} (hE : ∀ σ, E σ → In P σ ∧ P.D * k + P.D ≤ P.rl) :
    VP (fun σ s => St P E (AB2 P) LB2 (VI P k) LSI σ s ∧ MS P σ s) (seqs Impl.Dsa.Arm.ProbablePrime.witnessLoad)
      (fun σ s => St P E (fun σ => upd (AB2 P σ) aX (xw P σ k)) (aX :: LB2)
        (fun σ => upd (VI P k σ) sUsed (P.D * k + P.D)) (sUsed :: LSI) σ s ∧ MS P σ s) := by
  simp only [Impl.Dsa.Arm.ProbablePrime.witnessLoad, seqs]
  rw [wlBlock_eq]
  have vU : ∀ σ, VI P k σ sUsed = P.D * k := fun σ => by
    simp (config := {decide := true}) only [VI, upd, ↓reduceIte]
  let S0 := fun σ s => St P E (AB2 P) LB2 (VI P k) LSI σ s ∧ MS P σ s
  let S1 := fun σ s => St P E (AB2 P) LB2 (fun σ => upd (VI P k σ) sUsed (P.D * k + P.D)) (sUsed :: LSI) σ s ∧
    MS P σ s
  refine VP.seq (VP.block_append (G := fun σ s => S0 σ s ∧ s.gpr .r4 = P.nP) ?_
    (VP.block_append (G := fun σ s => S0 σ s ∧
      s.gpr .r4 = P.nP + BitVec.ofNat 32 (P.D * k) ∧ s.gpr .r1 = BitVec.ofNat 32 (P.D * k)) ?_
    (VP.block_append (G := fun σ s => S0 σ s ∧
      s.gpr .r4 = P.nP + BitVec.ofNat 32 (P.D * k) ∧ s.gpr .r1 = BitVec.ofNat 32 (P.D * k) ∧
      s.gpr .r6 = BitVec.ofNat 32 P.D) ?_
    (VP.block_append (G := fun σ s => S1 σ s ∧ s.gpr .r4 = P.nP + BitVec.ofNat 32 (P.D * k + P.D)) ?_
    (VP.block_append (G := fun σ s => S1 σ s ∧ s.gpr .r4 = P.nP + BitVec.ofNat 32 (P.D * k + P.D) ∧
      s.gpr .r6 = BitVec.ofNat 32 P.len) ?_
      (H := fun σ s => S1 σ s ∧ s.gpr .r4 = P.nP + BitVec.ofNat 32 (wo P k) ∧
        s.gpr .r6 = BitVec.ofNat 32 P.len) ?_))))) ?_
  · refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by
      rw [h₁.1.2.1.sp, h₁.1.2.1.pre.sp, h₂.1.2.1.sp, h₂.1.2.1.pre.sp]) fun σ s ⟨⟨e, h, hw⟩, m⟩ => ?_
    refine h.ldrSp (o := aoR) (by decide) fun s1 u1 => WP.block_nil ?_
    have r1 := u1.rest (ws := [.r4]) (by simp)
    exact ⟨⟨⟨e, h.of_rest r1 u1.mem, hw.rest r1⟩, m.of_upd u1⟩, by rw [u1.gpr, h.pre.aR]⟩
  · refine VP.kv wl1_taint (fun _ _ h => h.1.1.2.2) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p4⟩ => ?_
    refine h.ldrM m hw (d := sUsed) (by decide) (by decide) fun t ht hwt mt u => ?_
    refine wp_dp (op2_reg _ _) fun t2 u2 => WP.block_nil ?_
    have r2 := u2.rest (ws := [.r4]) (by simp)
    refine ⟨⟨⟨e, ht.of_rest r2 u2.mem, hwt.rest r2⟩, mt.of_upd u2⟩, ?_, ?_⟩
    · rw [u2.gpr, dpVal, u.other _ (by decide), p4, u.gpr, vU]
    · rw [u2.other _ (by decide), u.gpr, vU]
  · refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by
      rw [h₁.1.1.2.1.sp, h₁.1.1.2.1.pre.sp, h₂.1.1.2.1.sp, h₂.1.1.2.1.pre.sp])
      fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p4, p1⟩ => ?_
    refine h.ldrSp (o := aoPl) (by decide) fun s1 u1 => WP.block_nil ?_
    have r1 := u1.rest (ws := [.r6]) (by simp)
    exact ⟨⟨⟨e, h.of_rest r1 u1.mem, hw.rest r1⟩, m.of_upd u1⟩, by rw [u1.other _ (by decide), p4],
      by rw [u1.other _ (by decide), p1], by rw [u1.gpr, h.pre.aPl]⟩
  · refine VP.kv wl2d_taint (fun _ _ h => h.1.1.2.2) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p4, p1, p6⟩ => ?_
    have pre := h.pre
    have hu := (hE σ e).2; have rlt := pre.rlt
    refine wp_dp (op2_reg _ _) fun t0 u0 => wp_dp (op2_reg _ _) fun t u => ?_
    have r0 := u0.rest (ws := [.r4]) (by simp)
    have r := u.rest (ws := [.r1]) (by simp)
    have v1 : (t.gpr .r1).toNat = P.D * k + P.D := by
      rw [u.gpr, dpVal, u0.other _ (by decide), u0.other _ (by decide), p1, p6, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := P.D * k) (by omega_using [hu, rlt]),
        Nat.mod_eq_of_lt (a := P.D) (by omega_using [hu, rlt]), Nat.mod_eq_of_lt (by omega_using [hu, rlt])]
    have v4 : t.gpr .r4 = P.nP + BitVec.ofNat 32 (P.D * k + P.D) := by
      rw [u.other _ (by decide), u0.gpr, dpVal, p4, p6, BitVec.add_assoc, BitVec.ofNat_add]
    have h0 := (h.of_rest r0 u0.mem).of_rest r (by rw [u.mem])
    refine h0.strM ((m.of_upd u0).of_upd u) ((hw.of_upd u0 (by decide) (by decide) (by decide)).of_upd u
      (by decide) (by decide) (by decide)) (d := sUsed)
      (by decide) fun t2 h2 hw2 m2 g2 => WP.block_nil ⟨⟨⟨e, by rw [v1] at h2; exact h2, hw2⟩, m2⟩, ?_⟩
    rw [g2, v4]
  · refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by
      rw [h₁.1.1.2.1.sp, h₁.1.1.2.1.pre.sp, h₂.1.1.2.1.sp, h₂.1.1.2.1.pre.sp])
      fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p4⟩ => ?_
    refine h.ldrSp (o := aoEl) (by decide) fun s1 u1 => WP.block_nil ?_
    have r1 := u1.rest (ws := [.r6]) (by simp)
    exact ⟨⟨⟨e, h.of_rest r1 u1.mem, hw.rest r1⟩, m.of_upd u1⟩, by rw [u1.other _ (by decide), p4],
      by rw [u1.gpr, h.pre.aEl]⟩
  · refine VP.kv wl3d_taint (fun _ _ h => h.1.1.2.2) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p4, p6⟩ => ?_
    have pre := h.pre
    have hu := (hE σ e).2; have sz := pre.sizes
    refine wp_dp (op2_reg _ _) fun t u => WP.block_nil ?_
    have r := u.rest (ws := [.r4]) (by simp)
    refine ⟨⟨⟨e, h.of_rest r u.mem, hw.rest r⟩, m.of_upd u⟩, ?_, by rw [u.other _ (by decide), p6]⟩
    rw [u.gpr, dpVal, p4, p6, show P.D * k + P.D = wo P k + P.len by simp only [wo]; omega_using [sz],
      BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · refine ((VP.withMS (P := P) (St.pload (E := E) (A := AB2 P) (L := LB2)
      (V := fun σ => upd (VI P k σ) sUsed (P.D * k + P.D)) (LS := sUsed :: LSI)
      (src := fun P => P.nP + BitVec.ofNat 32 (wo P k)) (k := fun P => P.len) loadX_taint (by decide)
      fun σ e pre => pre.witIn (by have := (hE σ e).2; have := pre.sizes; simp only [wo]; omega_arith))
      (fun σ s h => h.1.inSp) ?_).mono
      (fun σ s ⟨⟨h, m⟩, p4, p6⟩ => ⟨⟨h, p4, p6⟩, m⟩) fun σ s ⟨h, m⟩ => ⟨h.mono ?_ fun d hd => ⟨hd, rfl⟩, m⟩)
    · intro σ s ⟨⟨e, h, hw⟩, p4, p6⟩
      obtain ⟨rd, sC, fit, hk, hkL⟩ := h.pre.witIn (u := wo P k)
        (by have := (hE σ e).2; have := h.pre.sizes; simp only [wo]; omega_arith)
      exact WP.mono (load_okC h.bk hw (by decide) rd sC fit hk hkL p4 p6) fun t ⟨_, _, kp, _, r⟩ =>
        ⟨[aX], [], kp, by simp only [List.mem_singleton, forall_eq]; decide, by simp, r.sp, r.rd, r.wr⟩
    · intro j hj
      refine ⟨hj, ?_⟩
      show upd (AB2 P σ) aX _ j = upd (AB2 P σ) aX _ j
      rw [xw_bytes h.2.1.pre (by have := (hE σ h.1).2; have := h.2.1.pre.sizes; simp only [wo]; omega_arith)]
      rfl

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: the witness (`witnessFix_vp`)

From its octets `x` in `[aX]`: `sU := 2 ≤ x < c − 1`, and the witness into
`[aH1]`, `x` if `sU` is set, else `x` with bit 1 set and its top bit cleared
(`witness_arm`). The operations keeping `MS` on the way (`St.pltSM`, …).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP sub32 sub32_of)
open VG.Proof.RsaKeyGen (goS shapeOf itersOf)
open VG.Proof.Dsa.Generation (DMrAt dmrS dwit dres)
open VG.Proof.Rsa (b2n)
open VG.Impl.RsaKeyGen.Arm.Key (andNotS)
open VG.Proof.RsaKeyGen.Arm.Key (b2n_xor b2n_and b2n_lt)

/-- The stage after the witness's octets. -/
abbrev AW (P : CP) (k : Nat) (σ : State) : Nat → Nat := upd (AB2 P σ) aX (xw P σ k)
abbrev VW (P : CP) (k : Nat) (σ : State) : Nat → Nat := upd (VI P k σ) sUsed (P.D * k + P.D)
abbrev LSW : List Nat := sUsed :: LSI

/-- The witness of iteration `k`, and whether it was uniform. -/
abbrev wf (P : CP) (σ : State) (k : Nat) : Nat × Bool := dwit (cv P σ) P.D (rB P σ) (P.D * k)

/-- The witness from `x < 2^bits`, for `c − 1` of `bits` bits. -/
theorem witness_dsa {c x bits : Nat} (hb : Spec.RsaKeyGen.bitLength (c - 1) = bits) (hx : x < 2 ^ bits) :
    Spec.RsaKeyGen.witness (c - 1) x =
      (if (!decide (x < 2) && decide (x < c - 1)) = true then x else (x ||| 2) % 2 ^ (bits - 1),
        !decide (x < 2) && decide (x < c - 1)) := by
  unfold Spec.RsaKeyGen.witness
  simp only [hb, Nat.mod_eq_of_lt hx]
  by_cases h1 : x < 2 <;> by_cases h2 : x < c - 1 <;> simp [h1, h2] <;> omega

/-- `c − 1` has `8 len` bits. -/
theorem In.cm1_bits {P : CP} {σ : State} (pre : In P σ) : Spec.RsaKeyGen.bitLength (cv P σ - 1) = 8 * P.len := by
  have sz := pre.sizes
  rw [VG.Proof.Dsa.Generation.predecessor_bits (n := P.bits) (by omega_using [sz]) pre.odd pre.bl]
  omega_using [sz]

/-- The witness is that of the loaded octets, the last `len` of its draw. -/
theorem wf_eq {P : CP} {σ : State} (pre : In P σ) {k : Nat} (hu : P.D * k + P.D ≤ P.rl) :
    wf P σ k = Spec.RsaKeyGen.witness (cv P σ - 1) (xw P σ k) := by
  have sz := pre.sizes
  unfold wf dwit xw
  exact VG.Proof.Dsa.Generation.witness_slice (by omega_using [sz]) (by rw [rB_length]; exact hu) pre.cm1_bits

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- A step writing one array `j` that Montgomery multiplication leaves alone keeps `MS`. -/
theorem MS.of_k1 {σ s t : State} (m : MS P σ s) {A' : Nat → Nat} {L' : List Nat} {V' : Nat → Nat}
    {LS' : List Nat} (h : KS P σ A' L' V' LS' s) {j : Nat} (hj : MOk j) (k : Keep P.B P.W [j] [] s.mem t.mem)
    (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : MS P σ t :=
  m.of_keep h.pre k (by simpa using hj) (by simp) sp rd wr (h.sp.trans h.pre.sp)

/-- `St.pltS`, keeping `MS`. -/
theorem St.pltSM {d a b : Nat} (cert : Cert (seqs (ltS d a b))) (ha : a ∈ L) (hb : b ∈ L) (hTa : aTmp ≠ a)
    (hTb : aTmp ≠ b) (hd : LsOk d) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (seqs (ltS d a b))
      (fun σ s => St P E (fun σ => upd (A σ) aTmp (sub32 P.W (A σ a) (A σ b))) (aTmp :: L)
        (fun σ => upd (V σ) d (b2n (decide (A σ a < A σ b)))) (d :: LS) σ s ∧ MS P σ s) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m⟩ => by
    simp only [ltS, seqs]
    rw [WP.seq_iff]
    refine WP.mono (sub3_ok hw (by decide) (h.live_lt a ha) (h.live_lt b hb) (by decide) hTa hTb)
      fun t ⟨ht, k, v, bo, r⟩ => ?_
    obtain ⟨e1, e2⟩ := sub32_of (val32_lt _ _ _ _) (val32_lt _ _ _ _) v bo
    have ea : val32 s.mem (State.addr P.B) (arr P.W a) P.W = A σ a := h.arrs a ha
    have eb : val32 s.mem (State.addr P.B) (arr P.W b) P.W = A σ b := h.arrs b hb
    simp only [num, ea, eb] at e1 e2
    have h1 := h.write1 k (by decide) (by simp) r.sp r.rd r.wr e1 (by simp)
    have m1 := m.of_k1 h (j := aTmp) (by decide) k r.sp r.rd r.wr
    exact h1.strM m1 ht hd fun u hu hwu mu _ => WP.block_nil ⟨⟨e, by rw [e2] at hu; exact hu, hwu⟩, mu⟩

/-- `St.pandNotS`, keeping `MS`. -/
theorem St.pandNotSM {d a b : Nat} {X Y : State → Bool} (cert : Cert (.block (andNotS d a b))) (ha : a ∈ LS)
    (hb : b ∈ LS) (hd : LsOk d) (hX : ∀ σ, E σ → V σ a = b2n (X σ)) (hY : ∀ σ, E σ → V σ b = b2n (Y σ)) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (.block (andNotS d a b))
      (fun σ s => St P E A L (fun σ => upd (V σ) d (b2n (!X σ && Y σ))) (d :: LS) σ s ∧ MS P σ s) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m⟩ => by
    unfold andNotS
    refine h.ldrM m hw ha (r := .r1) (by decide) fun s1 h1 hw1 m1 u1 => ?_
    refine wp_dp (op2_imm (by decide)) fun s2 u2 => ?_
    have h2 := h1.of_rest (u2.rest (ws := [.r1]) (by simp)) u2.mem
    have hw2 := hw1.of_upd u2 (by decide) (by decide) (by decide)
    refine h2.ldrM (m1.of_upd u2) hw2 hb (r := .r2) (by decide) fun s3 h3 hw3 m3 u3 => ?_
    refine wp_dp (op2_reg _ _) fun s4 u4 => ?_
    have h4 := h3.of_rest (u4.rest (ws := [.r1]) (by simp)) u4.mem
    have hw4 := hw3.of_upd u4 (by decide) (by decide) (by decide)
    refine h4.strM (m3.of_upd u4) hw4 hd fun t ht hwt mt _ => WP.block_nil ⟨⟨e, ?_, hwt⟩, mt⟩
    have x1 : s3.gpr .r1 = BitVec.ofNat 32 (b2n (!X σ)) := by
      rw [u3.other _ (by decide), u2.gpr, dpVal, u1.gpr, hX σ e]
      apply BitVec.eq_of_toNat_eq; rw [b2n_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b2n_lt _)]
    rwa [u4.gpr, dpVal, u3.gpr, x1, hY σ e, b2n_and] at ht

/-- `St.porTwo`, keeping `MS`. -/
theorem St.porTwoM {j : Nat} (cert : Cert (.block (orTwo j))) (hj : j ∈ L) (hM : MOk j) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (.block (orTwo j))
      (fun σ s => St P E (fun σ => upd (A σ) j (A σ j ||| 2)) (j :: L) V LS σ s ∧ MS P σ s) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m⟩ => by
    unfold orTwo
    rw [← List.append_nil (ptr .r0 j ++ _), List.append_assoc]
    have hj' := h.live_lt j hj
    refine lowOp_ok (ops := [.dp .orr .r1 .r1 (.imm 2)]) (f := fun x => x ||| 2) hw hj' (by decide)
      (fun u R k' => wp_dp (op2_imm (by decide)) fun u' up => WP.block_nil (k' u' up))
      fun t ht k v r _ => WP.block_nil ⟨⟨e, h.write1 k hj' (by simp) r.sp r.rd r.wr ?_ (by simp), ht⟩,
        m.of_k1 h hM k r.sp r.rd r.wr⟩
    rw [v, h.arrs j hj, or_low (b := 2) (by decide), BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_mod]
    rfl

/-- `St.phiOpM` with the word's offset in `r2`. -/
theorem St.phiOpRM {j : Nat} {i : CP → Nat} {ops : List Instr} {f : BitVec 32 → BitVec 32} {g : State → Nat}
    (cert : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [.r2, .r7, .r8, .r9]) (.block (ptr .r0 j ++
      .dp .add .r0 .r0 (.reg .r2) :: .dp .sub .r0 .r0 (.imm 4) :: .ldr .r1 .r0 0 ::
      (ops ++ ([.str .r1 .r0 0] : List Instr)))) hc).isSome = true)
    (hj : j ∈ L) (hM : MOk j) (hi : ∀ σ, E σ → In P σ → i P < P.W)
    (hops : ∀ u : State, ∀ R : State → Prop, (∀ u', Upd u u' .r1 (f (u.gpr .r1)) → R u') →
      WP isa (.block ops) u R)
    (hg : ∀ σ, E σ → In P σ → A σ j % 2 ^ (32 * i P) +
        2 ^ (32 * i P) * (f (BitVec.ofNat 32 (A σ j / 2 ^ (32 * i P) % 2 ^ 32))).toNat +
        2 ^ (32 * (i P + 1)) * (A σ j / 2 ^ (32 * (i P + 1))) = g σ)
    (hl : ∀ σ, E σ → In P σ → P.len = 4 * (i P + 1)) :
    VP (fun σ s => (St P E A L V LS σ s ∧ MS P σ s) ∧ s.gpr .r2 = BitVec.ofNat 32 P.len)
      (.block (ptr .r0 j ++ .dp .add .r0 .r0 (.reg .r2) ::
      .dp .sub .r0 .r0 (.imm 4) :: .ldr .r1 .r0 0 :: (ops ++ ([.str .r1 .r0 0] : List Instr))))
      (fun σ s => St P E (fun σ => upd (A σ) j (g σ)) (j :: L) V LS σ s ∧ MS P σ s) :=
  VP.taint [.r2, .r7, .r8, .r9] cert (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl)
    · rw [h₁.2, h₂.2]
    · rw [h₁.1.1.2.2.r7, h₂.1.1.2.2.r7]
    · rw [h₁.1.1.2.2.r8, h₂.1.1.2.2.r8]
    · rw [h₁.1.1.2.2.r9, h₂.1.1.2.2.r9]) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, r2⟩ => by
    have hj' := h.live_lt j hj
    have i2 := hi σ e h.pre
    rw [hl σ e h.pre] at r2
    exact hiOpR_ok hw hj' (by decide) r2 i2 hops fun t ht k v r => WP.block_nil
      ⟨⟨e, h.write1 k hj' (by simp) r.sp r.rd r.wr (by rw [v, h.arrs j hj]; exact hg σ e h.pre) (by simp), ht⟩,
        m.of_k1 h hM k r.sp r.rd r.wr⟩

/-- `St.psel`, keeping `MS`. -/
theorem St.pselM {o a b sl : Nat} (cert : Cert (sel o a b sl)) (ho : o < nArr) (ha : a ∈ L) (hb : b ∈ L)
    (hoa : o ≠ a) (hob : o ≠ b) (hsl : sl ∈ LS) (bit : ∀ σ, E σ → V σ sl ≤ 1) (hM : MOk o) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (sel o a b sl)
      (fun σ s => St P E (fun σ => upd (A σ) o (if V σ sl = 0 then A σ a else A σ b)) (o :: L) V LS σ s ∧
        MS P σ s) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ _ ⟨⟨e, h, hw⟩, m⟩ => by
    have hs := h.sl sl hsl
    refine WP.mono (sel_ok hw ho (h.live_lt a ha) (h.live_lt b hb) (by decide) hoa hob (h.ls_ok sl hsl).1
      (by rw [hs]; exact bit σ e)) fun _ ⟨ht, k, v, r⟩ =>
        ⟨⟨e, h.write1 k ho (by simp) r.sp r.rd r.wr ?_ (by simp), ht⟩, m.of_k1 h hM k r.sp r.rd r.wr⟩
    rw [v, hs, h.arrs a ha, h.arrs b hb]

/-- `ldr r2, [sp, #aoEl]`: the candidate's bytes into `r2`. -/
theorem St.plenM : VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s)
      (.block ([(Reg.r2, aoEl)].map fun p => Instr.ldrSp p.1 p.2))
      (fun σ s => (St P E A L V LS σ s ∧ MS P σ s) ∧ s.gpr .r2 = BitVec.ofNat 32 P.len) := by
  refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h, hw⟩, m⟩ => ?_
  · rw [h₁.1.2.1.sp, h₁.1.2.1.pre.sp, h₂.1.2.1.sp, h₂.1.2.1.pre.sp]
  · refine h.ldrSp (o := aoEl) (by decide) fun t u => WP.block_nil ?_
    have r := u.rest (ws := [.r2]) (by simp)
    exact ⟨⟨⟨e, h.of_rest r u.mem, hw.rest r⟩, m.of_upd u⟩, by rw [u.gpr, h.pre.aEl]⟩

theorem witnessFix_eq : Impl.Dsa.Arm.ProbablePrime.witnessFix = ltS sA aX aTwo ++ (ltS sBb aX aCm1 ++
    ([.block (andNotS sU sA sBb), copy aXf aX, .block (orTwo aXf ++
      (([(Reg.r2, aoEl)].map fun p => Instr.ldrSp p.1 p.2) ++ (ptr .r0 aXf ++ .dp .add .r0 .r0 (.reg .r2) ::
      .dp .sub .r0 .r0 (.imm 4) :: .ldr .r1 .r0 0 ::
      (([.mov .r1 (.shifted .r1 .lsl 1), .mov .r1 (.shifted .r1 .lsr 1)] : List Instr) ++
        ([.str .r1 .r0 0] : List Instr))))),
    sel aH1 aXf aX sU] : List (Prog isa))) := rfl

/-- The witness into `[aH1]`, and whether it was uniform into `sU`. -/
theorem witnessFix_vp {k : Nat} (hE : ∀ σ, E σ → P.D * k + P.D ≤ P.rl) :
    VP (fun σ s => St P E (AW P k) (aX :: LB2) (VW P k) LSW σ s ∧ MS P σ s)
      (seqs Impl.Dsa.Arm.ProbablePrime.witnessFix)
      (fun σ s => St P E (fun σ => upd (AW P k σ) aH1 (wf P σ k).1) (aH1 :: aX :: LB2)
        (fun σ => upd (VW P k σ) sU (b2n (wf P σ k).2)) (sU :: LSW) σ s ∧ MS P σ s) := by
  rw [witnessFix_eq]
  refine VP.seqs_app (by simp [ltS]) (by simp [ltS]) (St.pltSM ltA_taint (by simp) (by simp) (by decide) (by decide)
    (by decide)) (VP.seqs_app (by simp [ltS]) (by simp) (St.pltSM ltB_taint (by simp) (by simp) (by decide)
    (by decide) (by decide)) ?_)
  simp only [seqs]
  refine VP.seq (St.pandNotSM (X := fun σ => decide (xw P σ k < 2)) (Y := fun σ => decide (xw P σ k < cv P σ - 1))
    andNotU_taint (by simp) (by simp) (by decide) (fun σ _ => ?_) (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AW, AB2, AX, A3, A0]
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AW, AB2, AX, A3]
  refine VP.seq (VP.withMS (St.pcopy copyXf_taint (by decide) (by simp) (by decide)) (fun σ s h => h.inSp)
    (copy_keepM (by decide) (by simp) (by decide) (by decide))) ?_
  refine VP.seq (VP.block_append (St.porTwoM orTwoXf_taint (by simp) (by decide))
    (VP.block_append St.plenM
    (St.phiOpRM (i := fun P => P.len / 4 - 1) (f := fun x => (x <<< 1) >>> 1)
      (g := fun σ => (xw P σ k ||| 2) % 2 ^ (8 * P.len - 1))
      clrBitXf_taint (by simp) (by decide)
      (fun σ _ pre => by have := pre.wge; have := pre.sizes; have := pre.W_eq; have := pre.L_eq; omega_arith)
      (fun u R k' => wp_mov (op2_lsl (by decide)) fun u1 v1 => wp_mov (op2_lsr (by decide)) fun u2 v2 =>
        WP.block_nil (k' u2 ⟨by rw [v2.gpr, v1.gpr], fun r hr => by rw [v2.other r hr, v1.other r hr],
          v2.mem.trans v1.mem, v2.rd.trans v1.rd, v2.wr.trans v1.wr, v2.sp.trans v1.sp⟩))
      (fun σ _ pre => ?_) (fun σ _ pre => by have := pre.sizes; omega_using [this])))) ?_
  · have sz := pre.sizes
    simp (config := {decide := true}) only [upd, ↓reduceIte]
    rw [show 8 * P.len - 1 = 32 * (P.len / 4 - 1) + 31 by omega_using [sz]]
    refine clrTop_val ?_
    rw [show 32 * (P.len / 4 - 1) + 32 = 8 * P.len by omega_using [sz]]
    exact Nat.or_lt_two_pow (xw_lt P σ k) (Nat.lt_of_lt_of_le (show 2 < 2 ^ 2 by decide)
      (Nat.pow_le_pow_right (by decide) (show 2 ≤ 8 * P.len by omega_using [sz])))
  refine (St.pselM selX_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    (fun σ _ => ?_) (by decide)).mono (fun _ _ h => h) fun σ s ⟨h, m⟩ =>
      ⟨h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => ⟨by revert hd; revert d; decide, ?_⟩), m⟩
  · simp (config := {decide := true}) only [upd, ↓reduceIte]
    exact VG.Proof.Rsa.b2n_le _
  · have pre := h.2.1.pre
    have ew := wf_eq pre (k := k) (hE σ h.1)
    have hx : xw P σ k < 2 ^ (8 * P.len) := xw_lt P σ k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [upd, ↓reduceIte, AW]
    rw [ew, witness_dsa pre.cm1_bits hx]
    cases (!decide (xw P σ k < 2) && decide (xw P σ k < cv P σ - 1)) <;> rfl
  · have pre := h.2.1.pre
    have ew := wf_eq pre (k := k) (hE σ h.1)
    have hx : xw P σ k < 2 ^ (8 * P.len) := xw_lt P σ k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [upd, ↓reduceIte]
    rw [ew, witness_dsa pre.cm1_bits hx]

end

end VG.Proof.Dsa.Arm.Prime

end

/-! ### `Dsa.Arm.Prime.Mr5`, which only this module used -/

section

/-! # A candidate on ARMv7: the call of the round (`round_vp`)

The round, any implementation of it (`RoundImpl`), called on the rest of
the working space from Montgomery multiplication's (`lenR` words): its
precondition from the stage (`round_pre`); it writes, of the key arrays,
only those of Montgomery multiplication's header and of its own arrays
(`rJs`, `outJ_of_round`), and keeps `MS` (`MS.of_round`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout)
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.MillerRabin.Arm (KeepsLite LayoutLite PreparedLite roundPre roundPost roundPub RoundImpl)

/-- The key arrays the round may write: those of Montgomery multiplication's
header, and its arrays `wJs`. -/
abbrev rJs : List Nat := [15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
  43, 44, 45, 46, 47]

theorem rJs_wJs : ∀ j ∈ VG.Proof.MillerRabin.Arm.wJs, mBase + j ∈ rJs := by decide

theorem wJs_ne4 : ∀ j ∈ VG.Proof.MillerRabin.Arm.wJs, j ≠ 4 := by decide

section
variable {P : CP} {σ s t : State} {A : Nat → Nat} {live : List Nat} {V : Nat → Nat} {ls : List Nat}

/-- An offset in Montgomery multiplication's header is in one of the key arrays 15–20. -/
theorem In.inHdr (pre : In P σ) {X : Nat} (h1 : P.oM ≤ X) (h2 : X < P.oM + 256)
    (hx : ∀ r ∈ ranges P.W rJs [], X < r.1 ∨ r.1 + r.2 ≤ X) : False := by
  have l := pre.oM_le
  have e := pre.oM_eq
  have hS : 0 < S P.W := by simp only [S]; omega_arith
  have hd := Nat.div_add_mod (X - hdr) (S P.W)
  have hr := Nat.mod_lt (X - hdr) hS
  generalize (X - hdr) / S P.W = q at hd
  generalize (X - hdr) % S P.W = r at hd hr
  have h15 : hdr + 15 * S P.W ≤ P.oM := l
  have h21 : P.oM + 256 = hdr + 21 * S P.W := e
  have hq : X = hdr + q * S P.W + r := by rw [Nat.mul_comm] at hd; omega_arith
  have q1 : 15 * S P.W < (q + 1) * S P.W := by rw [Nat.add_mul]; omega_arith
  have q2 : q * S P.W < 21 * S P.W := by omega_arith
  have qa := Nat.lt_of_mul_lt_mul_right q1
  have qb := Nat.lt_of_mul_lt_mul_right q2
  have hm : q ∈ rJs := by
    rcases (by omega_arith : q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have := hx (arr P.W q, S P.W) (by
    simp only [ranges, List.map_nil, List.append_nil]; exact List.mem_map_of_mem hm)
  simp only [arr] at this
  omega_arith

/-- An offset outside the key array `mBase + j` of `rJs`. -/
theorem In.inArr (pre : In P σ) {X j : Nat} (hj : mBase + j ∈ rJs)
    (hx : ∀ r ∈ ranges P.W rJs [], X < r.1 ∨ r.1 + r.2 ≤ X) :
    X < P.oM + arrAt P.w j ∨ P.oM + arrAt P.w j + 8 * (P.w + 2) ≤ X := by
  have := hx (arr P.W (mBase + j), S P.W) (by
    simp only [ranges, List.map_nil, List.append_nil]; exact List.mem_map_of_mem hj)
  rw [← pre.oM_arrAt j, pre.S_eq] at this
  exact this

/-- The round's region is in the working space. -/
theorem In.subR (pre : In P σ) : Region.Sub ⟨State.addr P.M0, 8 * P.lenR⟩ P.rS := by
  show Region.Sub ⟨State.addr P.M0, 8 * P.lenR⟩ ⟨State.addr P.B, P.Z⟩
  rw [pre.M0_addr]
  exact Offset.sub_base _ (by rw [pre.lenR_fit])

/-- The round writes, of the key arrays, only those of `rJs`. -/
theorem outJ_of_round (pre : In P σ) {m m' : Mem}
    (keeps : KeepsLite (State.addr P.M0) P.lenR P.w m m')
    (fr : Frame [⟨State.addr P.M0, 8 * P.lenR⟩, P.rC] m m') :
    Outs (State.addr P.B) (ranges P.W rJs [] ++ [(P.Z, 2 ^ 64)]) m m' := by
  have hM := pre.M0_addr
  have lr := pre.lenR_fit
  have zl := pre.Z_le
  intro x hx
  have hz : ofs (State.addr P.B) x < P.Z := by
    have := hx (P.Z, 2 ^ 64) (by simp)
    have := (x - State.addr P.B).isLt
    simp only [ofs] at *; omega_arith
  have hx' : ∀ r ∈ ranges P.W rJs [], ofs (State.addr P.B) x < r.1 ∨ r.1 + r.2 ≤ ofs (State.addr P.B) x :=
    fun r hr => hx r (List.mem_append_left _ hr)
  by_cases hin : P.oM ≤ ofs (State.addr P.B) x
  · obtain ⟨i, hi⟩ : ∃ i, ofs (State.addr P.B) x = P.oM + i := ⟨_, (Nat.add_sub_cancel' hin).symm⟩
    have ex : x = State.addr P.M0 + BitVec.ofNat 64 i := by
      rw [hM, Offset.add_add, ← hi]
      simp only [ofs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have h256 : 256 ≤ i := by
      refine Nat.le_of_not_lt fun hl => pre.inHdr (X := ofs (State.addr P.B) x) hin (by omega_arith) hx'
    rw [ex]
    refine keeps i (by omega_arith) (fun k hk => ?_) (fun j hj => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> omega_arith
    · have := pre.inArr (rJs_wJs j hj) hx'
      omega_arith
  · refine fr x fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [Region.Contains] at hc
      rw [hM] at hc
      have hlt : P.oM + 8 * P.lenR ≤ 2 ^ 64 := by omega_arith
      have hc' : (x - (State.addr P.B + BitVec.ofNat 64 P.oM)).toNat < 8 * P.lenR := by
        simp only [off] at hc; omega_arith
      exact hin ((Offset.lt_iff x (State.addr P.B) (d := P.oM) (n := 8 * P.lenR) hlt).mp hc').1
    · exact pre.sC x (by simp only [Region.Contains]; simp only [ofs] at hz; omega_arith) hc

/-- The round keeps `MS`. -/
theorem MS.of_round (pre : In P σ) (h : MS P σ s) (spw : s.sp = P.sp)
    (keeps : KeepsLite (State.addr P.M0) P.lenR P.w s.mem t.mem)
    (fr : Frame [⟨State.addr P.M0, 8 * P.lenR⟩, P.rC] s.mem t.mem)
    (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : MS P σ t := by
  have hw := pre.w4
  have lg := pre.lenR_ge
  have kb : ∀ i, i < 8 * P.lenR → (i < 128 ∨ (224 ≤ i ∧ i < 232) ∨
      (arrAt P.w 0 ≤ i ∧ i < arrAt P.w 0 + 8 * P.w) ∨ (arrAt P.w 4 ≤ i ∧ i < arrAt P.w 4 + 8 * P.w)) →
      t.mem (State.addr P.M0 + BitVec.ofNat 64 i) = s.mem (State.addr P.M0 + BitVec.ofNat 64 i) := by
    intro i hi hr
    refine keeps i hi (fun k hk => ?_) (fun j hj => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at hr
      rcases hk with rfl | rfl | rfl | rfl <;> omega_arith
    · obtain ⟨j2, -⟩ := VG.Proof.MillerRabin.Arm.wJs_lt j hj
      have j4 := wJs_ne4 j hj
      simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at hr ⊢
      rcases (by omega_arith : j ≤ 3 ∨ 5 ≤ j) with c | c
      · have a := Nat.mul_le_mul_right (8 * (P.w + 2)) (show 2 ≤ j by omega_arith)
        have b := Nat.mul_le_mul_right (8 * (P.w + 2)) (show j + 1 ≤ 4 by omega_arith)
        rw [Nat.add_mul] at b
        omega_arith
      · have a := Nat.mul_le_mul_right (8 * (P.w + 2)) c
        omega_arith
  have h4 : 8 * 4 * (P.w + 2) = 4 * (8 * (P.w + 2)) := by omega_arith
  refine h.of_read (fun d n hd => ?_) ?_ ?_ sp rd wr
  · refine Mem.read_congr fun i hi => ?_
    simp only [off]; rw [Offset.add_add]
    simp only [MRd, mHd, arrAt, Proof.Rsa.Mont.hdrBytes] at hd
    exact kb _ (by omega_arith) (by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_arith)
  · unfold numAt
    exact congrArg BitVec.toNat (Mem.read_congr fun i hi => by
      rw [Offset.add_add]
      exact kb _ (by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_arith) (.inr (.inr (.inr ⟨by omega_arith, by omega_arith⟩))))
  · rw [sp]
    have hc : (⟨State.addr s.sp, 4⟩ : Region).Contains (State.addr s.sp) (32 / 8) := by
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide
    refine fr.readW hc (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [spw]
    rcases hr with rfl | rfl
    · exact (pre.sF.sub_right (Offset.sub_base (State.addr P.sp) (d := 0) (n := 4) (k := 88) (by decide) |>
        fun h => by simpa using h)).symm.sub_right pre.subR
    · have spf := pre.spFit
      rw [pre.rC_eq]
      have := Offset.disjoint_below (State.addr P.sp) (n := 104) (d := 0) (k := 4) (by omega_arith)
      simpa using this

/-- After the round: the stage, and `MS`. -/
theorem round_after (h : KS P σ A live V ls s) (m : MS P σ s) (hl : ∀ j ∈ live, j ∉ rJs)
    (keeps : KeepsLite (State.addr P.M0) P.lenR P.w s.mem t.mem)
    (fr : Frame [⟨State.addr P.M0, 8 * P.lenR⟩, P.rC] s.mem t.mem)
    (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : KS P σ A live V ls t ∧ MS P σ t := by
  have pre := h.pre
  have spw : s.sp = P.sp := h.sp.trans pre.sp
  refine ⟨h.of_outJ (outJ_of_round pre keeps fr) hl (h.frame.trans (fr.sub fun r hr => ?_)) sp rd wr,
    m.of_round pre spw keeps fr sp rd wr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨P.rS, by simp, pre.subR⟩
  · exact ⟨P.rC, by simp, fun _ h => h⟩

/-- The round's exponent and the word `2^(t mod 64)` after it, from the key array `mBase + 27`. -/
theorem exp_facts (pre : In P σ) {m : Mem} (e27 : num m P.B P.W (mBase + 27) = EX P σ) :
    numAt m (State.addr P.M0) P.w 27 = Proof.MillerRabin.Round.exponent (cv P σ) ∧
      m.readW (State.addr P.M0 + BitVec.ofNat 64 (arrAt P.w 27 + 8 * P.w)) 64 =
        BitVec.twoPow 64 ((Spec.Rsa.splitTwos (cv P σ - 1)).1 % 64) := by
  have hW := pre.W_eq
  have eL : 32 * (P.W - 2) = 64 * P.w := by omega_arith
  have eLt : Proof.MillerRabin.Round.exponent (cv P σ) < 2 ^ (32 * (P.W - 2)) := by
    rw [eL]; exact Nat.lt_of_le_of_lt (exponent_le _) (cv_lt pre)
  have k64 : (Spec.Rsa.splitTwos (cv P σ - 1)).1 % 64 < 64 := Nat.mod_lt _ (by decide)
  have kLt : 2 ^ ((Spec.Rsa.splitTwos (cv P σ - 1)).1 % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) k64
  have g1 : numAt m (State.addr P.M0) P.w 27 = val32 m (State.addr P.B) (arr P.W (mBase + 27)) (P.W - 2) :=
    pre.numAt_val32 m 27
  have g2 : (m.readW (State.addr P.M0 + BitVec.ofNat 64 (arrAt P.w 27 + 8 * P.w)) 64).toNat =
      val32 m (State.addr P.B) (arr P.W (mBase + 27) + 4 * (P.W - 2)) 2 := by
    have e := word_eq_w32 m (State.addr P.M0) (arrAt P.w 27 + 8 * P.w)
    have d : P.oM + (arrAt P.w 27 + 8 * P.w) = arr P.W (mBase + 27) + 4 * (P.W - 2) := by
      rw [← Nat.add_assoc, pre.oM_arrAt]; omega_arith
    simp only [VG.Proof.Mont.word, w32, pre.M0_off, d] at e
    rw [show P.oM + (arrAt P.w 27 + 8 * P.w + 4) = arr P.W (mBase + 27) + 4 * (P.W - 2) + 4 by omega_arith] at e
    have e' : m.readW (State.addr P.M0 + BitVec.ofNat 64 (arrAt P.w 27 + 8 * P.w)) 64 =
        m.readW (off (State.addr P.B) (arr P.W (mBase + 27) + 4 * (P.W - 2))) 64 := by
      rw [← d, ← pre.M0_off]
    rw [e', e]
    simp only [val32, w32]
    omega_arith
  have split := val32_append m (State.addr P.B) (arr P.W (mBase + 27)) (P.W - 2) 2
  rw [show P.W - 2 + 2 = P.W by omega_arith] at split
  have e2 : num m P.B P.W (mBase + 27) = val32 m (State.addr P.B) (arr P.W (mBase + 27)) (P.W - 2) +
      2 ^ (32 * (P.W - 2)) * val32 m (State.addr P.B) (arr P.W (mBase + 27) + 4 * (P.W - 2)) 2 := split
  rw [e27] at e2
  unfold EX at e2
  rw [← g1] at e2
  rw [← g2] at e2
  have lo : numAt m (State.addr P.M0) P.w 27 < 2 ^ (32 * (P.W - 2)) := by
    rw [g1]; exact val32_lt _ _ _ _
  generalize numAt m (State.addr P.M0) P.w 27 = x at e2 lo ⊢
  generalize (m.readW (State.addr P.M0 + BitVec.ofNat 64 (arrAt P.w 27 + 8 * P.w)) 64) = y at e2 ⊢
  generalize 2 ^ (32 * (P.W - 2)) = R at e2 eLt lo
  have hR : 0 < R := by omega_arith
  have ex : x = Proof.MillerRabin.Round.exponent (cv P σ) := by
    have := congrArg (· % R) e2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt eLt] at this
    exact this.symm
  refine ⟨ex, ?_⟩
  rw [ex] at e2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt kLt]
  exact (Nat.eq_of_mul_eq_mul_left hR (Nat.add_left_cancel e2)).symm

/-- The round's precondition. -/
theorem round_pre (h : KS P σ A live V ls s) (m : MS P σ s) (r0 : s.gpr .r0 = P.M0)
    (r1 : s.gpr .r1 = BitVec.ofNat 32 P.lenR) (x5 : numAt s.mem (State.addr P.M0) P.w 5 < cv P σ)
    (one : numAt s.mem (State.addr P.M0) P.w 9 = Rm P σ)
    (m1 : numAt s.mem (State.addr P.M0) P.w 10 = cv P σ - Rm P σ)
    (e27 : num s.mem P.B P.W (mBase + 27) = EX P σ) :
    roundPre (s.callEntry.withRegions [] [⟨State.addr P.M0, 8 * P.lenR⟩]) := by
  have pre := h.pre
  have sp : s.sp = P.sp := h.sp.trans pre.sp
  have hw := pre.w4
  have lg := pre.lenR_ge
  have lt : P.lenR < 2 ^ 32 := by have := pre.lenR_fit; have := pre.Z_le; omega_arith
  have e0 : (s.callEntry.withRegions [] [⟨State.addr P.M0, 8 * P.lenR⟩]).gpr .r0 = P.M0 := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r0]
  have e1 : (s.callEntry.withRegions [] [⟨State.addr P.M0, 8 * P.lenR⟩]).gpr .r1 = BitVec.ofNat 32 P.lenR := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r1]
  dsimp only [roundPre]
  rw [e0, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pre.M0_toNat]; have := pre.lenR_fit; have := pre.fS; omega_arith
  · show 104 ≤ s.sp.toNat
    rw [sp]; exact pre.spLo
  · show (FrameStack.belowA s.sp 104).Disjoint ⟨State.addr P.M0, 8 * P.lenR⟩
    rw [sp]; exact pre.sC.symm.sub_right pre.subR
  · show LayoutLite s.mem (State.addr P.M0) P.lenR
    have wd := m.width
    obtain ⟨l1, l2, l3, l4⟩ := m.layout
    rw [wd] at l1 l2 l3 l4
    unfold LayoutLite Layout
    rw [wd]
    refine ⟨⟨l1, l2, ?_, l4⟩, by omega_arith, by omega_arith, ?_⟩ <;>
      simp only [arrAt, Proof.Rsa.Mont.hdrBytes, VG.Proof.MillerRabin.Arm.nArr] at l3 ⊢ <;> omega_arith
  · show PreparedLite s.mem (State.addr P.M0)
    have hodd := (cv_shape (σ := σ) pre).1
    have hg := cv_gt pre
    dsimp only [PreparedLite]
    rw [m.width, m.n0]
    obtain ⟨ex, lo⟩ := exp_facts pre e27
    exact ⟨by omega_arith, hodd, m.inverse, x5, one, m1, ex, lo⟩

end

end VG.Proof.Dsa.Arm.Prime

end

end

/-! # A candidate on ARMv7: the round on the witness (`mrCall_vp`)

The witness in Montgomery form into Montgomery multiplication's array 5,
the round on it (`round_vp`, as a piece: correct and leaking only the
public parameters), the context, and its result into the header word `sF`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Operand)
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.MillerRabin.Arm (KeepsLite roundPost roundPub RoundImpl)

/-- The stage after the witness. -/
abbrev AF (P : CP) (k : Nat) (σ : State) : Nat → Nat := upd (AW P k σ) aH1 (wf P σ k).1
abbrev VF (P : CP) (k : Nat) (σ : State) : Nat → Nat := upd (VW P k σ) sU (b2n (wf P σ k).2)
abbrev LF : List Nat := aH1 :: aX :: LB2
abbrev LSF : List Nat := sU :: LSW

/-- The round's result on the witness of iteration `k`. -/
abbrev rv (P : CP) (σ : State) (k : Nat) : Nat := b2n (Proof.MillerRabin.Round.round (cv P σ) (wf P σ k).1)

/-- The witness in Montgomery form from its product with `R² mod c`. -/
theorem x5_val {c R n a : Nat} (hR : Nat.Coprime R c) (hn : n < c) (hc : 0 < c)
    (h : n * R % c = a * (R * R % c) % c) : n = a % c * R % c := by
  refine VG.Proof.RsaKeyGen.mont_inj hR hn (Nat.mod_lt _ hc) ?_
  rw [h, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mod_mul_mod]

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- A witness is below `2^(bitLength (c − 1))`. -/
theorem witness_lt (w1 x : Nat) : (Spec.RsaKeyGen.witness w1 x).1 < 2 ^ Spec.RsaKeyGen.bitLength w1 := by
  unfold Spec.RsaKeyGen.witness
  dsimp only
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega_using []))

theorem wf_lt {σ : State} (pre : In P σ) (k : Nat) : (wf P σ k).1 < 2 ^ (64 * P.w) := by
  have sz := pre.sizes; have lE := pre.L_eq
  have := witness_lt (cv P σ - 1) (Spec.Rsa.os2ip (VG.Proof.RsaKeyGen.seg (rB P σ) (P.D * k) P.D))
  rw [pre.cm1_bits] at this
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega_using [sz, lE]))

/-- The working space's context, keeping `X`. -/
theorem VP.ctx {X : State → State → Prop}
    (hX : ∀ σ s t, X σ s → t.mem = s.mem → Rest [.r7, .r8, .r9] s t → X σ t) :
    VP (fun σ s => (E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ X σ s) (.block ctx)
      (fun σ s => St P E A L V LS σ s ∧ X σ s) := by
  rw [show VG.Impl.RsaKeyGen.Arm.Candidate.ctx = [.ldrSp .r8 aoS] ++ ctxW from rfl]
  refine VP.block_append (G := fun σ s => ((E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ X σ s) ∧ s.gpr .r8 = P.B) ?_ ?_
  · show VP _ (.block ([(Reg.r8, aoS)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, k⟩, x⟩ => ?_
    · rw [h₁.1.2.sp, h₁.1.2.pre.sp, h₂.1.2.sp, h₂.1.2.pre.sp]
    refine k.ldrSp (o := aoS) (by decide) fun t u => WP.block_nil ⟨⟨⟨e, k.of_rest (u.rest (ws := [.r8])
      (by simp)) u.mem⟩, hX σ s t x u.mem (u.rest (by simp))⟩, by rw [u.gpr, k.pre.aS]⟩
  · refine VP.taint [.r8] ctxW_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => ?_) fun σ s ⟨⟨⟨e, k⟩, x⟩, r8⟩ => ?_
    · simp only [List.mem_singleton] at hr; subst hr; rw [h₁.2, h₂.2]
    have pre := k.pre
    have hz := pre.hdr_Z
    have hf := pre.fS
    have ea : State.addr (s.gpr .r8 + BitVec.ofNat 32 16) = off (State.addr P.B) 16 := by
      rw [r8]; exact addr_add (by simp only [hdr] at hz; omega_using [hz, hf])
    have rd : InRegions (s.rd ++ s.wr) (off (State.addr P.B) 16) 4 :=
      ⟨P.rS, List.mem_append_right _ (by rw [k.wr]; exact pre.rS_mem),
        Offset.contains_base _ (by simp only [hdr] at hz; omega_using [hz]) (by omega_using [])⟩
    simp only [ctxW, stride, List.cons_append, List.nil_append]
    refine wp_ldr (by decide) ea rd fun s2 u2 => ?_
    refine wp_dp (op2_imm (by decide)) fun s3 u3 => wp_mov (op2_lsl (by decide)) fun s4 u4 => WP.block_nil ?_
    have m4 : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem]
    have r4 : Rest [.r7, .r9] s s4 := (u2.rest (by simp)).trans ((u3.rest (by simp)).trans (u4.rest (by simp)))
    have wl := pre.wle
    have e9 : s4.gpr .r9 = BitVec.ofNat 32 P.W := by
      rw [u4.other _ (by decide), u3.other _ (by decide), u2.gpr]
      apply BitVec.eq_of_toNat_eq
      have := k.cnt
      simp only [slot, w32] at this
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [wl])]
    have e7 : s4.gpr .r7 = BitVec.ofNat 32 (S P.W) := by
      rw [u4.gpr, u3.gpr, dpVal, u2.gpr]
      apply BitVec.eq_of_toNat_eq
      have := k.cnt
      simp only [slot, w32] at this
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, this, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : BitVec 32).toNat = 2 from rfl, S]
      omega_using []
    have e8 : s4.gpr .r8 = P.B := by rw [r4.gpr _ (by decide), r8]
    have k4 := k.of_rest r4 m4
    exact ⟨⟨e, k4, k4.ws e7 e8 e9⟩, hX σ s s4 x m4 (r4.mono (by simp))⟩

/-- The round on Montgomery multiplication's array 5, the witness `b σ` in
Montgomery form. -/
theorem round_vp (v : RoundImpl) {b : State → Nat} (h9 : mBase + 9 ∈ L) (h10 : mBase + 10 ∈ L)
    (h27 : mBase + 27 ∈ L) (hL : ∀ j ∈ L, j ∉ rJs) (a9 : ∀ σ, E σ → A σ (mBase + 9) = Rm P σ)
    (a10 : ∀ σ, E σ → A σ (mBase + 10) = cv P σ - Rm P σ) (a27 : ∀ σ, E σ → A σ (mBase + 27) = EX P σ) :
    VP (fun σ s => ((E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ MS P σ s ∧
        numAt s.mem (State.addr P.M0) P.w 5 < cv P σ ∧
        numAt s.mem (State.addr P.M0) P.w 5 = b σ % cv P σ * 2 ^ (64 * P.w) % cv P σ) ∧
        s.gpr .r0 = P.M0 ∧ s.gpr .r1 = BitVec.ofNat 32 P.lenR)
      (.call v.name v.code)
      (fun σ s => (E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ MS P σ s ∧
        (s.gpr .r0).toNat = if Proof.MillerRabin.Round.round (cv P σ) (b σ) then 1 else 0) := by
  have nums : ∀ σ s, E σ → KS P σ (A σ) L (V σ) LS s →
      numAt s.mem (State.addr P.M0) P.w 9 = Rm P σ ∧
        numAt s.mem (State.addr P.M0) P.w 10 = cv P σ - Rm P σ := by
    intro σ s e h
    have pre := h.pre
    have lt := Rm_lt pre
    have cl := cv_lt pre
    refine ⟨?_, ?_⟩
    · rw [pre.numAt_eq (by rw [h.arrs _ h9, a9 σ e]; omega_using [lt, cl]), h.arrs _ h9, a9 σ e]
    · rw [pre.numAt_eq (by rw [h.arrs _ h10, a10 σ e]; omega_using [cl]), h.arrs _ h10, a10 σ e]
  have cov : ∀ σ s, KS P σ (A σ) L (V σ) LS s → Covers [⟨State.addr P.M0, 8 * P.lenR⟩] s.wr := by
    intro σ s h
    have pre := h.pre
    refine Covers.of_sub fun r hr => ⟨P.rS, by rw [h.wr]; exact pre.rS_mem, P.oM, ?_, ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact pre.M0_addr
    · simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [pre.lenR_fit]
  have e0 : ∀ s : State, s.gpr .r0 = P.M0 →
      (s.callEntry.withRegions [] [⟨State.addr P.M0, 8 * P.lenR⟩]).gpr .r0 = P.M0 := fun s r0 => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r0]
  have e1 : ∀ s : State, s.gpr .r1 = BitVec.ofNat 32 P.lenR →
      (s.callEntry.withRegions [] [⟨State.addr P.M0, 8 * P.lenR⟩]).gpr .r1 = BitVec.ofNat 32 P.lenR := fun s r1 => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), r1]
  refine VP.of_ct (fun σ₁ σ₂ => RelCT.call v.verified.1 v.verified.2.1 [] [⟨State.addr P.M0, 8 * P.lenR⟩]
    fun s₁ s₂ ⟨⟨⟨⟨e₁, h₁⟩, m₁, x₁, _⟩, r0₁, r1₁⟩, ⟨⟨⟨e₂, h₂⟩, m₂, x₂, _⟩, r0₂, r1₂⟩⟩ =>
      ⟨round_pre h₁ m₁ r0₁ r1₁ x₁ (nums σ₁ s₁ e₁ h₁).1 (nums σ₁ s₁ e₁ h₁).2 ((h₁.arrs _ h27).trans (a27 σ₁ e₁)),
        round_pre h₂ m₂ r0₂ r1₂ x₂ (nums σ₂ s₂ e₂ h₂).1 (nums σ₂ s₂ e₂ h₂).2 ((h₂.arrs _ h27).trans (a27 σ₂ e₂)), ?_,
        (cov σ₁ s₁ h₁).right, cov σ₁ s₁ h₁, (cov σ₂ s₂ h₂).right, cov σ₂ s₂ h₂⟩)
    fun σ s ⟨⟨⟨e, h⟩, m, x5, xv⟩, r0, r1⟩ => ?_
  · refine ⟨?_, by rw [e0 _ r0₁, e0 _ r0₂], by rw [e1 _ r1₁, e1 _ r1₂], ?_⟩
    · simp only [State.withRegions_sp, State.callEntry_sp]
      rw [h₁.sp, h₁.pre.sp, h₂.sp, h₂.pre.sp]
    · rw [e0 _ r0₁, e0 _ r0₂]
      simp only [State.withRegions_mem, State.callEntry_mem]
      rw [m₁.width, m₂.width]
  have pre := h.pre
  have spw : s.sp = P.sp := h.sp.trans pre.sp
  have lt : P.lenR < 2 ^ 32 := by have := pre.lenR_fit; have := pre.Z_le; omega_arith
  refine FrameStack.WP.callF v.verified.1
    (round_pre h m r0 r1 x5 (nums σ s e h).1 (nums σ s e h).2 ((h.arrs _ h27).trans (a27 σ e)))
    (cov σ s h).right (cov σ s h) (by rw [spw]; have := v.stack; have := pre.spLo; omega_arith)
    fun s' hrd hwr hsp hf _ hpost => ?_
  have fr : Frame [⟨State.addr P.M0, 8 * P.lenR⟩, P.rC] s.mem s'.mem := hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · refine ⟨P.rC, by simp, ?_⟩
      have := FrameStack.belowA_sub (sp := s.sp) (a := FrameStack.armStack v.code) (b := 104) v.stack
        (by rw [spw]; exact pre.spLo)
      rw [spw] at this ⊢; exact this
  change roundPost _ _ at hpost
  dsimp only [roundPost] at hpost
  rw [e0 _ r0, e1 _ r1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at hpost
  simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_gpr] at hpost
  simp only [m.width, m.n0] at hpost
  obtain ⟨hr, keeps⟩ := hpost
  obtain ⟨k', m'⟩ := round_after h m hL keeps fr hsp hrd hwr
  exact ⟨⟨e, k'⟩, m', hr (b σ) xv⟩

end

end VG.Proof.Dsa.Arm.Prime
