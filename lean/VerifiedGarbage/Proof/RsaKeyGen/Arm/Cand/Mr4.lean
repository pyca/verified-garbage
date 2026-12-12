module

public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint7
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Rsa.Arm.KeyWord
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Loads
import VerifiedGarbage.Proof.Rsa.Octets
import VerifiedGarbage.Proof.Rsa.Sub32
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Math
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr2
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Ops
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Seqs
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Words
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Loads
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St

/-! # A candidate on ARMv7: a witness's octets (`witnessLoad_vp`)

In the iteration of witness `k` (`EK`: it is drawn, at offset `L (k + 1)`
of `rand`): its octets into `[aX]` (`xw`), and `used` advanced.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP sub32)
open VG.Proof.RsaKeyGen (MrAt mrS wit goS shapeOf itersOf)
open VG.Proof.Rsa (b2n)

/-- In the iteration of witness `k`, `n + 1` iterations left, the witness drawn. -/
abbrev EK (P : CP) (E : State → Prop) (k n : Nat) (σ : State) : Prop :=
  E σ ∧ MrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.L (rB P σ) k n ∧ P.L * (k + 1) + P.L ≤ P.rl

/-- The witness's number. -/
def xw (P : CP) (σ : State) (k : Nat) : Nat := Spec.Rsa.os2ip (VG.Proof.RsaKeyGen.seg (rB P σ) (P.L * (k + 1)) P.L)

section
variable {P : CP}

theorem xw_lt (P : CP) (σ : State) (k : Nat) : xw P σ k < 2 ^ (8 * P.L) := by
  have := VG.Proof.Rsa.lt_of_os2ip (VG.Proof.RsaKeyGen.seg (rB P σ) (P.L * (k + 1)) P.L)
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
  have hl : (VG.Proof.RsaKeyGen.seg (rB P σ) (P.L * (k + 1)) P.L).length ≤ P.L := by
    rw [VG.Proof.RsaKeyGen.seg, List.length_take]; exact Nat.min_le_left ..
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega_using [hl]))

/-- The witness's octets. -/
theorem xw_bytes {σ : State} (pre : In P σ) {u : Nat} (hu : u + P.L ≤ P.rl) :
    Spec.Rsa.os2ip (Spec.Rsa.bytesAt σ.mem (State.addr (P.nP + BitVec.ofNat 32 u)) P.L) =
      Spec.Rsa.os2ip (VG.Proof.RsaKeyGen.seg (rB P σ) u P.L) := by
  have := pre.fR; have := pre.k1
  rw [addr_add (by omega_arith), seg_bytesAt _ _ hu]

/-- The witness's octets are in `rand`. -/
theorem In.witIn {σ : State} (pre : In P σ) {u : Nat} (hu : u + P.L ≤ P.rl) :
    InRegions (σ.rd ++ σ.wr) (State.addr (P.nP + BitVec.ofNat 32 u)) P.L ∧
      (∀ r ∈ P.chg, Region.Disjoint ⟨State.addr (P.nP + BitVec.ofNat 32 u), P.L⟩ r) ∧
      (P.nP + BitVec.ofNat 32 u).toNat + P.L ≤ 2 ^ 32 ∧ 0 < P.L ∧ P.L ≤ P.L := by
  have fR := pre.fR; have k1 := pre.k1; have rlt := pre.rlt
  have ea : State.addr (P.nP + BitVec.ofNat 32 u) = State.addr P.nP + BitVec.ofNat 64 u := addr_add (by omega_using [hu, fR, k1])
  refine ⟨?_, ?_, ?_, by omega_using [k1], Nat.le_refl _⟩
  · rw [ea]; exact CallLay.inRegions_sub (off := u) (l := P.L) pre.rdR hu (by omega_using [fR])
  · have sub : Region.Sub ⟨State.addr (P.nP + BitVec.ofNat 32 u), P.L⟩ P.rR := by
      rw [ea]; exact Offset.sub_base (State.addr P.nP) (d := u) (n := P.L) (k := P.rl) hu
    intro r hr
    simp only [CP.chg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact pre.sR.symm.sub_left sub
    · exact pre.oR.symm.sub_left sub
    · exact pre.uR.symm.sub_left sub
    · exact pre.rC.sub_left sub
    · exact (pre.rF.sub_right (Offset.sub_base _ (d := 0) (n := 4) (k := 56) (by decide) |> fun s => by
        simpa only [BitVec.add_zero] using s)).sub_left sub
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := u) (by omega_using [hu, fR, k1]), Nat.mod_eq_of_lt (by omega_using [hu, fR, k1])]
    omega_using [hu, fR]

theorem wlBlock_eq : ([.ldrSp .r4 aoR, .ldr .r1 .r8 sUsed, .dp .add .r4 .r4 (.reg .r1), .ldrSp .r6 foL,
    .dp .add .r1 .r1 (.reg .r6), .str .r1 .r8 sUsed] : List Instr) =
    ([(Reg.r4, aoR)].map fun p => Instr.ldrSp p.1 p.2) ++ (([.ldr .r1 .r8 sUsed, .dp .add .r4 .r4 (.reg .r1)] : List Instr) ++
      (([(Reg.r6, foL)].map fun p => Instr.ldrSp p.1 p.2) ++ ([.dp .add .r1 .r1 (.reg .r6), .str .r1 .r8 sUsed] : List Instr))) :=
  rfl

/-- The witness's octets into `[aX]`, and `used` advanced. -/
theorem witnessLoad_vp {E : State → Prop} {k : Nat} (hE : ∀ σ, E σ → In P σ ∧ P.L * (k + 1) + P.L ≤ P.rl) :
    VP (fun σ s => St P E (AB2 P) LB2 (VI P k) LSI σ s ∧ MS P σ s) (seqs witnessLoad)
      (fun σ s => St P E (fun σ => upd (AB2 P σ) aX (xw P σ k)) (aX :: LB2)
        (fun σ => upd (VI P k σ) sUsed (P.L * (k + 1) + P.L)) (sUsed :: LSI) σ s ∧ MS P σ s) := by
  simp only [witnessLoad, seqs]
  rw [wlBlock_eq]
  have vU : ∀ σ, VI P k σ sUsed = P.L * (k + 1) := fun σ => by
    simp (config := {decide := true}) only [VI, upd, ↓reduceIte]
  refine VP.seq (VP.block_append
    (G := fun σ s => (St P E (AB2 P) LB2 (VI P k) LSI σ s ∧ MS P σ s) ∧ s.gpr .r4 = P.nP) ?_
    (VP.block_append (G := fun σ s => (St P E (AB2 P) LB2 (VI P k) LSI σ s ∧ MS P σ s) ∧
      s.gpr .r4 = P.nP + BitVec.ofNat 32 (P.L * (k + 1)) ∧ s.gpr .r1 = BitVec.ofNat 32 (P.L * (k + 1))) ?_
    (VP.block_append (G := fun σ s => (St P E (AB2 P) LB2 (VI P k) LSI σ s ∧ MS P σ s) ∧
      s.gpr .r4 = P.nP + BitVec.ofNat 32 (P.L * (k + 1)) ∧ s.gpr .r1 = BitVec.ofNat 32 (P.L * (k + 1)) ∧
      s.gpr .r6 = BitVec.ofNat 32 P.L) ?_
      (H := fun σ s => (St P E (AB2 P) LB2 (fun σ => upd (VI P k σ) sUsed (P.L * (k + 1) + P.L)) (sUsed :: LSI) σ s ∧
        MS P σ s) ∧ s.gpr .r4 = P.nP + BitVec.ofNat 32 (P.L * (k + 1)) ∧ s.gpr .r6 = BitVec.ofNat 32 P.L) ?_))) ?_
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
    refine h.ldrSp (o := foL) (by decide) fun s1 u1 => WP.block_nil ?_
    have r1 := u1.rest (ws := [.r6]) (by simp)
    exact ⟨⟨⟨e, h.of_rest r1 u1.mem, hw.rest r1⟩, m.of_upd u1⟩, by rw [u1.other _ (by decide), p4],
      by rw [u1.other _ (by decide), p1], by rw [u1.gpr, h.pre.wL]⟩
  · refine VP.kv wl2_taint (fun _ _ h => h.1.1.2.2) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, p4, p1, p6⟩ => ?_
    have pre := h.pre
    have hu := (hE σ e).2; have rlt := pre.rlt
    refine wp_dp (op2_reg _ _) fun t u => ?_
    have r := u.rest (ws := [.r1]) (by simp)
    have v1 : (t.gpr .r1).toNat = P.L * (k + 1) + P.L := by
      rw [u.gpr, dpVal, p1, p6, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := P.L * (k + 1)) (by omega_using [hu, rlt]), Nat.mod_eq_of_lt (a := P.L) (by omega_using [hu, rlt]),
        Nat.mod_eq_of_lt (by omega_using [hu, rlt])]
    refine (h.of_rest r u.mem).strM (m.of_upd u) (hw.of_upd u (by decide) (by decide) (by decide)) (d := sUsed)
      (by decide) fun t2 h2 hw2 m2 g2 => WP.block_nil ⟨⟨⟨e, by rw [v1] at h2; exact h2, hw2⟩, m2⟩, ?_, ?_⟩
    · rw [g2, u.other _ (by decide), p4]
    · rw [g2, u.other _ (by decide), p6]
  · refine ((VP.withMS (P := P) (St.pload (E := E) (A := AB2 P) (L := LB2)
      (V := fun σ => upd (VI P k σ) sUsed (P.L * (k + 1) + P.L)) (LS := sUsed :: LSI)
      (src := fun P => P.nP + BitVec.ofNat 32 (P.L * (k + 1))) (k := fun P => P.L) loadX_taint (by decide)
      fun σ e pre => pre.witIn (hE σ e).2) (fun σ s h => h.1.inSp) ?_).mono
      (fun σ s ⟨⟨h, m⟩, p4, p6⟩ => ⟨⟨h, p4, p6⟩, m⟩) fun σ s ⟨h, m⟩ => ⟨h.mono ?_ fun d hd => ⟨hd, rfl⟩, m⟩)
    · intro σ s ⟨⟨e, h, hw⟩, p4, p6⟩
      obtain ⟨rd, sC, fit, hk, hkL⟩ := h.pre.witIn (hE σ e).2
      exact WP.mono (load_okC h.bk hw (by decide) rd sC fit hk hkL p4 p6) fun t ⟨_, _, kp, _, r⟩ =>
        ⟨[aX], [], kp, by simp only [List.mem_singleton, forall_eq]; decide, by simp, r.sp, r.rd, r.wr⟩
    · intro j hj
      refine ⟨hj, ?_⟩
      show upd (AB2 P σ) aX _ j = upd (AB2 P σ) aX _ j
      rw [xw_bytes h.2.1.pre (hE σ h.1).2]
      rfl

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

/-! # A candidate on ARMv7: the witness (`witnessFix_vp`)

From its octets `x` in `[aX]`: `sU := 2 ≤ x < c − 1`, and the witness into
`[aH1]`, `x` if `sU` is set, else `x` with bit 1 set and its top bit cleared
(`witness_arm`). The operations keeping `MS` on the way (`St.pltSM`, …).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP sub32 sub32_of)
open VG.Proof.RsaKeyGen (MrAt mrS wit goS shapeOf itersOf)
open VG.Proof.Rsa (b2n)
open VG.Impl.RsaKeyGen.Arm.Key (andNotS)
open VG.Proof.RsaKeyGen.Arm.Key (b2n_xor b2n_and b2n_lt)

/-- The stage after the witness's octets. -/
abbrev AW (P : CP) (k : Nat) (σ : State) : Nat → Nat := upd (AB2 P σ) aX (xw P σ k)
abbrev VW (P : CP) (k : Nat) (σ : State) : Nat → Nat := upd (VI P k σ) sUsed (P.L * (k + 1) + P.L)
abbrev LSW : List Nat := sUsed :: LSI

/-- The witness of iteration `k`, and whether it was uniform. -/
abbrev wf (P : CP) (σ : State) (k : Nat) : Nat × Bool := wit (cv P σ) P.L (rB P σ) (P.L * (k + 1))

/-- The witness from `x < 2^(64 w)`, for `c − 1` of `64 w` bits. -/
theorem witness_arm {c x w : Nat} (hb : Spec.RsaKeyGen.bitLength (c - 1) = 64 * w) (hx : x < 2 ^ (64 * w)) :
    Spec.RsaKeyGen.witness (c - 1) x =
      (if (!decide (x < 2) && decide (x < c - 1)) = true then x else (x ||| 2) % 2 ^ (64 * w - 1),
        !decide (x < 2) && decide (x < c - 1)) := by
  unfold Spec.RsaKeyGen.witness
  simp only [hb, Nat.mod_eq_of_lt hx]
  by_cases h1 : x < 2 <;> by_cases h2 : x < c - 1 <;> simp [h1, h2] <;> omega_arith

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

/-- `orTwo j`: bit 1 of `[j]` set, keeping `MS`. -/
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

/-- `St.phiOp`, keeping `MS`. -/
theorem St.phiOpM {j c : Nat} {i : CP → Nat} {ops : List Instr} {f : BitVec 32 → BitVec 32} {g : State → Nat}
    (cert : Cert (.block (ptr .r0 j ++ .dp .add .r0 .r0 (.shifted .r9 .lsl 2) ::
      .dp .sub .r0 .r0 (.imm (BitVec.ofNat 32 c)) :: .ldr .r1 .r0 0 :: (ops ++ ([.str .r1 .r0 0] : List Instr)))))
    (hj : j ∈ L) (hM : MOk j) (hc : encodable (BitVec.ofNat 32 c) = true)
    (hi : ∀ σ, E σ → In P σ → P.W * 4 = 4 * i P + c ∧ i P < P.W)
    (hops : ∀ u : State, ∀ R : State → Prop, (∀ u', Upd u u' .r1 (f (u.gpr .r1)) → R u') →
      WP isa (.block ops) u R)
    (hg : ∀ σ, E σ → In P σ → A σ j % 2 ^ (32 * i P) +
        2 ^ (32 * i P) * (f (BitVec.ofNat 32 (A σ j / 2 ^ (32 * i P) % 2 ^ 32))).toNat +
        2 ^ (32 * (i P + 1)) * (A σ j / 2 ^ (32 * (i P + 1))) = g σ) :
    VP (fun σ s => St P E A L V LS σ s ∧ MS P σ s) (.block (ptr .r0 j ++ .dp .add .r0 .r0 (.shifted .r9 .lsl 2) ::
      .dp .sub .r0 .r0 (.imm (BitVec.ofNat 32 c)) :: .ldr .r1 .r0 0 :: (ops ++ ([.str .r1 .r0 0] : List Instr))))
      (fun σ s => St P E (fun σ => upd (A σ) j (g σ)) (j :: L) V LS σ s ∧ MS P σ s) :=
  VP.kv cert (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, m⟩ => by
    have hj' := h.live_lt j hj
    obtain ⟨i1, i2⟩ := hi σ e h.pre
    exact hiOp_ok hw hj' (by decide) hc i1 i2 hops fun t ht k v r => WP.block_nil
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

theorem witnessFix_eq : witnessFix = ltS sA aX aTwo ++ (ltS sBb aX aCm1 ++ ([.block (andNotS sU sA sBb),
    copy aXf aX, .block (orTwo aXf ++ (ptr .r0 aXf ++ .dp .add .r0 .r0 (.shifted .r9 .lsl 2) ::
      .dp .sub .r0 .r0 (.imm (BitVec.ofNat 32 12)) :: .ldr .r1 .r0 0 ::
      (([.mov .r1 (.shifted .r1 .lsl 1), .mov .r1 (.shifted .r1 .lsr 1)] : List Instr) ++ ([.str .r1 .r0 0] : List Instr)))),
    sel aH1 aXf aX sU] : List (Prog isa))) := rfl

theorem clrTopBit_eq : clrTopBit aXf = ptr .r0 aXf ++ .dp .add .r0 .r0 (.shifted .r9 .lsl 2) ::
      .dp .sub .r0 .r0 (.imm (BitVec.ofNat 32 12)) :: .ldr .r1 .r0 0 ::
      (([.mov .r1 (.shifted .r1 .lsl 1), .mov .r1 (.shifted .r1 .lsr 1)] : List Instr) ++ ([.str .r1 .r0 0] : List Instr)) := rfl

/-- The witness into `[aH1]`, and whether it was uniform into `sU`. -/
theorem witnessFix_vp {k : Nat} :
    VP (fun σ s => St P E (AW P k) (aX :: LB2) (VW P k) LSW σ s ∧ MS P σ s) (seqs witnessFix)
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
    (St.phiOpM (i := fun P => P.W - 3) (f := fun x => (x <<< 1) >>> 1)
      (g := fun σ => (xw P σ k ||| 2) % 2 ^ (32 * (P.W - 3) + 31))
      (by rw [← clrTopBit_eq]; exact clrTopBitXf_taint) (by simp) (by decide) (by decide)
      (fun σ _ pre => by have := pre.wge; omega_arith)
      (fun u R k' => wp_mov (op2_lsl (by decide)) fun u1 v1 => wp_mov (op2_lsr (by decide)) fun u2 v2 =>
        WP.block_nil (k' u2 ⟨by rw [v2.gpr, v1.gpr], fun r hr => by rw [v2.other r hr, v1.other r hr],
          v2.mem.trans v1.mem, v2.rd.trans v1.rd, v2.wr.trans v1.wr, v2.sp.trans v1.sp⟩))
      (fun σ _ pre => ?_))) ?_
  · have wE := pre.W_eq; have lE := pre.L_eq; have w4 := pre.w4
    simp (config := {decide := true}) only [upd, ↓reduceIte]
    refine clrTop_val ?_
    rw [show 32 * (P.W - 3) + 32 = 8 * P.L by omega_arith]
    exact Nat.or_lt_two_pow (xw_lt P σ k) (Nat.lt_of_lt_of_le (show 2 < 2 ^ 2 by decide)
      (Nat.pow_le_pow_right (by decide) (show 2 ≤ 8 * P.L by omega_arith)))
  refine (St.pselM selX_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    (fun σ _ => ?_) (by decide)).mono (fun _ _ h => h) fun σ s ⟨h, m⟩ =>
      ⟨h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => ⟨by revert hd; revert d; decide, ?_⟩), m⟩
  · simp (config := {decide := true}) only [upd, ↓reduceIte]
    exact VG.Proof.Rsa.b2n_le _
  · have pre := h.2.1.pre
    have lE := pre.L_eq; have w4 := pre.w4; have wE := pre.W_eq
    have sh : VG.Proof.RsaKeyGen.PrimeShape (64 * P.w) (cv P σ) := by
      have := cv_shape (σ := σ) pre; rwa [show 8 * P.L = 64 * P.w by omega_arith] at this
    have hb := (VG.Proof.RsaKeyGen.cand_bits (by omega_arith) sh).2.1
    have hx : xw P σ k < 2 ^ (64 * P.w) := by
      have := xw_lt P σ k; rwa [show 8 * P.L = 64 * P.w by omega_arith] at this
    have ew : wf P σ k = Spec.RsaKeyGen.witness (cv P σ - 1) (xw P σ k) := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [upd, ↓reduceIte, AW]
    rw [ew, witness_arm hb hx, show 32 * (P.W - 3) + 31 = 64 * P.w - 1 by omega_arith]
    cases (!decide (xw P σ k < 2) && decide (xw P σ k < cv P σ - 1)) <;> rfl
  · have pre := h.2.1.pre
    have lE := pre.L_eq; have w4 := pre.w4
    have sh : VG.Proof.RsaKeyGen.PrimeShape (64 * P.w) (cv P σ) := by
      have := cv_shape (σ := σ) pre; rwa [show 8 * P.L = 64 * P.w by omega_arith] at this
    have hb := (VG.Proof.RsaKeyGen.cand_bits (by omega_arith) sh).2.1
    have hx : xw P σ k < 2 ^ (64 * P.w) := by
      have := xw_lt P σ k; rwa [show 8 * P.L = 64 * P.w by omega_arith] at this
    have ew : wf P σ k = Spec.RsaKeyGen.witness (cv P σ - 1) (xw P σ k) := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [upd, ↓reduceIte]
    rw [ew, witness_arm hb hx]

end

end VG.Proof.RsaKeyGen.Arm.Cand
