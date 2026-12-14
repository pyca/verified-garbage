module

-- separate module: forsPk's assembled theorems, which only verify's FORS step needs, built apart from its constant-time lemmas

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsCT
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: `forsPk` is constant time, and `Verified`

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsV.lean`). The groups' loop and
`pkFors` in two runs (`groups_rel`, `pkfin_rel`), the whole function
(`forsPk_ct`); its code makes no frames (`forsPk_noFrames`); a state
satisfies its precondition (`forsPkSat_pre`); `forsPk_verified`, and its
calls (`forsPkcall_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (relSeq relLoop wpLoop)

variable {p : Params}

theorem gi_start (hF : FP p) {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t : State}
    (hK : FK p σ S sig pk a I t) (h22 : t.gpr .r22 = BitVec.ofNat 64 0) : GI p σ S sig pk a I (nG p) t :=
  ⟨by simp only [nG]; have := hF.k1; omega, Nat.le_refl _, hK, by rw [Nat.sub_self, h22],
    by rw [Nat.sub_self]; exact hF.k1, fun _ _ h => absurd h (by omega)⟩

theorem groups_rel (hF : FP p) (hA : As p) {σ₁ σ₂ : State} {S sig : Addr} (c₁ : Ctx p σ₁ S sig)
    (c₂ : Ctx p σ₂ S sig) {pk₁ a₁ pk₂ a₂ : List Byte} {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a)
    (hsp : σ₁.sp = σ₂.sp) (hkp : σ₁.gpr .r5 = σ₂.gpr .r5) (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code) :
    RelCT isa (fun a b => GI p σ₁ S sig pk₁ a₁ I (nG p) a ∧ GI p σ₂ S sig pk₂ a₂ I (nG p) b)
      (.loop (Impl.SlhDsa.PPC64LE.Verify.forsGroup p f) (.nonzero .d .r9)) fun _ _ => True :=
  RelCT.mono (relLoop (fun m => decide (m ≠ 1)) (· - 1)
    (fun m => RelCT.mono (group_rel hF hA c₁ c₂ hIa hsp hkp T ht (4 * (nG p - m))) (fun _ _ h => ⟨h.1.2.2, h.2.2.2⟩)
      fun _ _ h => h)
    (groups_step hF c₁ hIa T ht) (groups_step hF c₂ hIa T ht) (nG p)) (fun _ _ h => h) fun _ _ _ => trivial

/-- What `pkFors` needs. -/
structure PkPre (S : Addr) (sp₀ : BitVec 64) (t : State) : Prop where
  r19 : t.gpr .r19 = S
  kp : (t.gpr .r20).toNat < 2 ^ 32
  scr : (⟨S, 65536⟩ : Region) ∈ t.wr
  fit : S.toNat + 65536 ≤ 2 ^ 64
  sp : t.sp = sp₀
  sp_le : t4Stack ≤ sp₀.toNat
  stk : (below sp₀ t4Stack).Disjoint ⟨S, 65536⟩

theorem pkB_ok (hA : As p) : p.k * p.n + p.n + 32 ≤ Layout.strideB ∧ 0 < p.k := by
  rcases hA with ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ <;>
    rw [hn, hk] <;> decide

theorem PkPre.fields (hz : Sz p) {S : Addr} {sp : BitVec 64} {t : State} (h : PkPre S sp t) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0)) t
      (PkPre S sp) := by
  rw [← List.append_nil (_ ++ Impl.SlhDsa.PPC64LE.setField _ _ 0)]
  exact pkFields_ok hz.n32 h.r19 h.kp h.scr fun t₁ k₁ _ _ => WP.block_nil
    ⟨by rw [k₁.vg .r19, h.r19], by rw [k₁.vg .r20]; exact h.kp, by rw [k₁.wr]; exact h.scr, h.fit,
      by rw [k₁.sp, h.sp], h.sp_le, h.stk⟩

/-- `pkFors` and the restores, in two runs with `scratch` in `r19` and the same stack pointer. -/
theorem pkfin_rel (hz : Sz p) (hA : As p) (T : Thash4Impl p.family p.n) (name : String) {S : Addr} {sp : BitVec 64} :
    RelCT isa (fun a b => PkPre S sp a ∧ PkPre S sp b)
      (.seq (Impl.SlhDsa.PPC64LE.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code)
        (.block (Impl.SlhDsa.PPC64LE.restoreRegs 2 Impl.SlhDsa.PPC64LE.Verify.fsaved))) fun _ _ => True := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  obtain ⟨hk, hk0⟩ := pkB_ok hA
  have eSB : Layout.strideB = 2208 := rfl
  have hB : ∀ t, PkPre S sp t → WP isa (Impl.SlhDsa.PPC64LE.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code) t
      fun w => w.gpr .r19 = S ∧ w.sp = sp := fun t ht =>
    pk_ok hz T name hk hk0 ht.r19 ht.kp ht.scr ht.fit (by rw [ht.sp]; exact ht.sp_le) (by rw [ht.sp]; exact ht.stk)
      fun t' _ _ hs g _ _ => ⟨by rw [g .r19 (by decide), ht.r19], by rw [hs, ht.sp]⟩
  refine relSeq (B₁ := fun w => w.gpr .r19 = S ∧ w.sp = sp) (B₂ := fun w => w.gpr .r19 = S ∧ w.sp = sp) ?_ hB hB
    (ct_frestore fun a b ⟨ha, hb⟩ => ⟨by rw [ha.2, hb.2], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.1, hb.1]⟩)
  unfold Impl.SlhDsa.PPC64LE.Fors.pkFors
  refine relSeq (B₁ := PkPre S sp) (B₂ := PkPre S sp)
    (ct_pkFields hA fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.r19, hb.r19]⟩)
    (fun t ht => ht.fields hz) (fun t ht => ht.fields hz) ?_
  have hlm : (p.n + 32 + p.k * p.n) % 8 = 0 := by rw [Nat.add_mod, Nat.add_mod p.n, hn8, Nat.mul_mod, hn8]; simp
  have hw : ∀ t, PkPre S sp t → WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.code Layout.oB
      Layout.strideB (p.n + 32 + p.k * p.n)) t fun w => w.gpr .r19 = S ∧ w.sp = sp := fun t ht =>
    WP.mono (tcall_wp hz T name (Or.inr ⟨rfl, rfl⟩) (by omega) hlm (by rw [eSB] at hk; omega) hz.fok.lenK ht.r19
        ht.scr ht.fit (by rw [ht.sp]; exact ht.sp_le) (by rw [ht.sp]; exact ht.stk))
      fun w ⟨hs, _, g⟩ => ⟨by rw [g .r19 (by decide), ht.r19], by rw [hs, ht.sp]⟩
  refine relSeq (B₁ := fun w => w.gpr .r19 = S ∧ w.sp = sp) (B₂ := fun w => w.gpr .r19 = S ∧ w.sp = sp)
    ?_ hw hw (ct_pkCopy hA fun a b ⟨ha, hb⟩ => ⟨by rw [ha.2, hb.2], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.1, hb.1]⟩)
  by_cases hS : ∃ u, PkPre S sp u
  · obtain ⟨u₀, hu₀⟩ := hS
    exact tcall_ct hz T name (Or.inr ⟨rfl, rfl⟩) (fun h => ct_argsB hA h) (by omega) hlm
      (by rw [eSB] at hk; omega) hz.fok.lenK hu₀.fit
      (fun a h => ⟨h.r19, h.scr⟩) (fun b h => ⟨h.r19, h.scr⟩) (fun a b h h' => by rw [h.sp, h'.sp])
      (fun a h => ⟨by rw [h.sp]; exact h.sp_le, by rw [h.sp]; exact h.stk⟩)
      (fun b h => ⟨by rw [h.sp]; exact h.sp_le, by rw [h.sp]; exact h.stk⟩)
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hS ⟨a, h⟩

/-! ## Two runs of the whole function -/

theorem forsPk_ct (hz : Sz p) (hp : X86_64.ForsCT.P6 p) (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code) :
    ConstantTime isa (forsPkContract p).pre (forsPkContract p).pub (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) := by
  have hF := fp_of hz hp
  have hA : As p := hp
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨hp0, hp1, hp2, hsp, -, hdg⟩ := hpub
  obtain ⟨R₁, ⟨pk₁, a₁, E₁⟩, kp₁⟩ := h₁
  obtain ⟨R₂, ⟨pk₂, a₂, E₂⟩, kp₂⟩ := h₂
  obtain ⟨S, eS⟩ : ∃ S, s₁.gpr .r3 = S := ⟨_, rfl⟩
  obtain ⟨sig, eG⟩ : ∃ sig, s₁.gpr .r4 = sig := ⟨_, rfl⟩
  have c₁ : Ctx p s₁ S sig := ⟨eS, eG, by rw [← eS, ← eG]; exact R₁, kp₁⟩
  have c₂ : Ctx p s₂ S sig := ⟨by rw [← hp0, eS], by rw [← hp1, eG], by rw [← eS, ← eG, hp0, hp1]; exact R₂,
    kp₂⟩
  rw [eS] at E₁
  rw [← hp0, eS] at E₂ hdg
  let I := Ix p s₁.mem S
  have hIa : ∀ i < p.k, I i < 2 ^ p.a := fun i _ => ix_lt _ _ _
  have hI : ∀ i < p.k, Ix p s₂.mem S i = I i := fun i hi => by
    have hia : i * p.a / 8 + 3 ≤ p.mdLen + 2 := by
      rw [hF.md]; have := Nat.mul_le_mul_right p.a (show i + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this
      have := hF.a1; omega
    have hb : ∀ j, j < p.mdLen + 2 → s₂.mem (at' S (Layout.oDigest + j)) = s₁.mem (at' S (Layout.oDigest + j)) :=
      fun j hj => by
        rw [← TreeBase.at_add, ← TreeBase.getD_bytesAt s₁.mem _ hj, ← TreeBase.getD_bytesAt s₂.mem _ hj, hdg]
    simp only [I, Ix, ixv]
    rw [hb _ (by omega), show Layout.oDigest + i * p.a / 8 + 1 = Layout.oDigest + (i * p.a / 8 + 1) by omega,
      hb _ (by omega), show Layout.oDigest + i * p.a / 8 + 2 = Layout.oDigest + (i * p.a / 8 + 2) by omega,
      hb _ (by omega)]
  have hkp : s₁.gpr .r5 = s₂.gpr .r5 := hp2
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) fun _ _ => True := by
    unfold Impl.SlhDsa.PPC64LE.Verify.forsPk
    refine relSeq (B₁ := GI p s₁ S sig pk₁ a₁ I (nG p)) (B₂ := GI p s₂ S sig pk₂ a₂ I (nG p))
      (ct_fentry hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy, hsp], fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hx, hy, hp0]⟩)
      (fun x hx => by rw [hx]; exact WP.mono (entry_ok hF c₁ E₁) fun t ⟨hK, h22⟩ => gi_start hF hK h22)
      (fun y hy => by
        rw [hy]; exact WP.mono (entry_ok hF c₂ E₂) fun t ⟨hK, h22⟩ => gi_start hF (hK.ofI hI) h22) ?_
    refine relSeq (B₁ := fun v => FK p s₁ S sig pk₁ a₁ I v) (B₂ := fun v => FK p s₂ S sig pk₂ a₂ I v)
      (groups_rel hF hA c₁ c₂ hIa hsp hkp T ht)
      (fun x hx => WP.mono (wpLoop _ _ (groups_step hF c₁ hIa T ht) _ hx) fun _ h => h.1)
      (fun y hy => WP.mono (wpLoop _ _ (groups_step hF c₂ hIa T ht) _ hy) fun _ h => h.1) ?_
    rw [ht]
    refine RelCT.mono (P := fun a b => PkPre S s₁.sp a ∧ PkPre S s₁.sp b) (pkfin_rel hz hA T f.t4name)
      (fun a b ⟨ha, hb⟩ => ⟨⟨ha.r19, by rw [ha.r20]; exact c₁.kp, by rw [ha.wr]; exact c₁.scr, c₁.fit, ha.sp,
          ha.sp_le, ha.stk⟩,
        ⟨hb.r19, by rw [hb.r20]; exact c₂.kp, by rw [hb.wr]; exact c₂.scr, c₁.fit, by rw [hb.sp, hsp],
          by rw [hsp]; exact hb.sp_le, by rw [hsp]; exact hb.stk⟩⟩)
      fun _ _ h => h
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## Frames -/

/-- `forsPk` makes no frames, if its `thash4` makes none. -/
theorem forsPk_noFrames (p : Params) (f : Impl.SlhDsa.PPC64LE.Shake.Fns) (h : f.t4.noFrames = true) :
    (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true := by
  simp [Impl.SlhDsa.PPC64LE.Verify.forsPk, Impl.SlhDsa.PPC64LE.Verify.forsGroup,
    Impl.SlhDsa.PPC64LE.Verify.forsLeaves, Impl.SlhDsa.PPC64LE.Verify.forsUp,
    Impl.SlhDsa.PPC64LE.Verify.forsUpLane, Impl.SlhDsa.PPC64LE.Fors.pkFors, Impl.SlhDsa.PPC64LE.thashCall,
    Code.noFrames, h]

/-! ## A state satisfying the precondition -/

def pS : Addr := BitVec.ofNat 64 0x100000
def pSig : Addr := BitVec.ofNat 64 0x200000

/-- A state of the precondition: `scratch` and the signature apart, memory zero. -/
def forsPkSat (p : Params) : State where
  gpr r := match r with
    | .r3 => pS | .r4 => pSig | _ => 0
  lr := 0
  sp := 0x400000
  mem := fun _ => 0
  rd := [⟨pSig, p.forsSigLen⟩]
  wr := [⟨pS, scratchLen⟩, ⟨pS, 0⟩]

theorem bytes_zeroF (a : Addr) (n : Nat) : bytesAt (fun _ => 0) a n = List.replicate n 0 := by
  simp [bytesAt, List.map_const']

theorem forsPkSat_pre (hz : Sz p) (hp : X86_64.ForsCT.P6 p) : (forsPkContract p).pre (forsPkSat p) := by
  have hF := fp_of hz hp
  have hn32 := hF.n32
  have hSL : p.forsSigLen ≤ 35 * 15 * 32 := by
    simp only [Params.forsSigLen]
    exact Nat.mul_le_mul (Nat.mul_le_mul hF.k (by have := hF.a; omega)) hn32
  have eS : pS.toNat = 0x100000 := rfl
  have eG : pSig.toNat = 0x200000 := rfl
  have e : (below (forsPkSat p).sp t4Stack).base.toNat = 0x400000 := by
    show ((0x400000 : BitVec 64) - BitVec.ofNat 64 0).toNat = _; decide
  refine ⟨⟨rfl, rfl, by show pS.toNat + scratchLen ≤ 2 ^ 64; rw [eS]; decide,
    by show pS.toNat + 0 ≤ 2 ^ 64; rw [eS]; decide, fun x h _ => by simp [Region.Contains] at h,
    fun r hr => ?_, fun r hr => ?_, by show 0 ≤ (0x400000 : BitVec 64).toNat; decide, ?_,
    fun x _ h => by simp [Region.Contains] at h, fun r hr => ?_⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, fun k _ => bytes_zeroF _ _, fun k _ => bytes_zeroF _ _,
      fun k _ => bytes_zeroF _ _, fun k _ => bytes_zeroF _ _⟩, by show (0 : BitVec 64).toNat < 2 ^ 32; decide⟩
  · simp only [List.mem_singleton] at hr; subst hr
    show pSig.toNat + p.forsSigLen ≤ 2 ^ 64; rw [eG]; omega
  · simp only [List.mem_singleton] at hr; subst hr
    exact (Offset.disjoint_of_le (r₁ := ⟨pS, scratchLen⟩) (r₂ := ⟨pSig, p.forsSigLen⟩)
      (by show pS.toNat + scratchLen ≤ pSig.toNat; rw [eS, eG]; decide)
      (by show pSig.toNat + p.forsSigLen ≤ 2 ^ 64; rw [eG]; omega)).symm
  · exact (Offset.disjoint_of_le (r₁ := ⟨pS, scratchLen⟩) (by show pS.toNat + 65536 ≤ _; rw [eS, e]; decide)
      (by show _ + 0 ≤ _; rw [e]; decide)).symm
  · simp only [List.mem_singleton] at hr; subst hr
    exact (Offset.disjoint_of_le (r₁ := ⟨pSig, p.forsSigLen⟩) (by show pSig.toNat + p.forsSigLen ≤ _; rw [eG, e]; omega)
      (by show _ + 0 ≤ _; rw [e]; decide)).symm

/-! ## `Verified`, and calls of `forsPk` -/

/-- `forsPk` meets `forsPkContract`, for the six SHAKE parameter sets and every
implementation of `thash4`. -/
theorem forsPk_verified (hz : Sz p) (hp : X86_64.ForsCT.P6 p) (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p) :=
  ⟨forsPk_correct hz hp T ht, forsPk_ct hz hp T ht, ⟨forsPkSat p, forsPkSat_pre hz hp⟩⟩

/-- A call of `forsPk`, given its precondition at the call's entry (narrowed
to the regions `rd` and `wr`). -/
theorem forsPkcall_ok (hz : Sz p) (hp : X86_64.ForsCT.P6 p) (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code) (fn : String) {s : State} {rd wr : List Region}
    (hpre : (forsPkContract p).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      (forsPkContract p).post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call fn (Impl.SlhDsa.PPC64LE.Verify.forsPk p f)) s Q :=
  WP.call (forsPk_correct hz hp T ht) hpre hc hw (fun s' h₁ h₂ h₃ h₄ h₅ _ h₇ => hQ s' h₁ h₂ h₃ h₄ h₅ h₇)
    (forsPk_noFrames p f (by rw [ht]; exact T.noFrames))

end VG.Proof.SlhDsa.PPC64LE.ForsPk
