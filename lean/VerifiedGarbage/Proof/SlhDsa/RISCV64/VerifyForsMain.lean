module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyForsGroup
import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsChain
import VerifiedGarbage.Proof.SlhDsa.ForsSpec
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V, `forsPk`: the groups, the public key, the whole function

The groups' loop (`groups_step`); `T_k` of the roots, by the single-lane
`thash`, on lane 0 of `B`, to `oMsg` (`pkFors_ok`); the restores; and
`forsPk` meets `forsPkContract` (`forsPk_correct`), with the stack it takes
(`forsPk_sdepth_le`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsPk

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (layout)
open VG.Proof.SlhDsa (adrsOf)

variable {p : Params}

/-! ## The groups -/

/-- The number of groups. -/
abbrev nG (p : Params) : Nat := (p.k + 3) / 4

/-- The groups' loop at measure `m`: the group from `4(G - m)`. -/
def GI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ nG p ∧ GP p σ S sig pk a I (4 * (nG p - m)) u

theorem ite_ne (q : Prop) [Decidable q] :
    (BitVec.ofNat 64 (if q then 1 else 0) != 0) = decide q := by
  by_cases h : q <;> simp [h] <;> decide

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- A pass of the groups' loop. -/
theorem groups_step (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {f : Shake.Fns} (hv : Wots4.T4Ok p f.t4)
    (hd : sdepth f.t4 ≤ t4Stack) (m : Nat) (u : State) (hu : GI p σ S sig pk a I m u) :
    WP isa (Verify.forsGroup p f) u fun u' =>
      isa.eval (.nonzero .t0) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → FK p σ S sig pk a I u' ∧ RT p σ S sig pk a I p.k u'.mem) ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ GI p σ S sig pk a I (m - 1) u') := by
  obtain ⟨hm1, hmG, hg⟩ := hu
  have hk1 := hF.k14
  refine WP.mono (forsGroup_ok hF hIa hv hd hg) fun u' ⟨hK, h5, h0, hR⟩ => ?_
  have hmG' : m ≤ (p.k + 3) / 4 := hmG
  have hiff : (4 * (nG p - m) + 4 < p.k) ↔ m ≠ 1 := by simp only [nG]; omega
  refine ⟨by rw [Steps.eval_nonzero, h0, ite_ne]; exact congrArg some (decide_eq_decide.mpr hiff),
    fun hd => ⟨hK, fun c' hc _ => hR c' hc ?_⟩, fun hd => ?_⟩
  · have : m = 1 := by simpa using hd
    subst this; simp only [nG]; omega
  · have : m ≠ 1 := by simpa using hd
    exact ⟨by omega, by omega, by simp only [nG]; omega, hK, by rw [h5]; congr 1; simp only [nG]; omega,
      by simp only [nG]; omega,
      by rw [show 4 * (nG p - (m - 1)) = 4 * (nG p - m) + 4 by simp only [nG]; omega]; exact hR⟩

/-! ## `T_k` of the roots -/

/-- Lane 0 of `B`'s message for `thash`: `PK.seed`, `a16`, the fields, `M`. -/
theorem laneB_msg {m : Mem} (henv : Env p m S pk a) {fl M : List Byte} {L : Nat}
    (hf : bytesAt m (at' S (Layout.laneB 0 + p.n + 16)) 16 = fl)
    (hM : bytesAt m (at' S (Layout.laneB 0 + p.n + 32)) L = M) :
    bytesAt m (at' S (Layout.laneB 0)) (p.n + 32 + L) = pk ++ a ++ fl ++ M := by
  rw [show p.n + 32 + L = p.n + (16 + (16 + L)) by omega, Wots4.bytesAt_split, Wots4.bytesAt_split,
    Wots4.bytesAt_split, henv.adrsB 0 (by decide),
    show Layout.laneB 0 + p.n + 16 + 16 = Layout.laneB 0 + p.n + 32 by omega, hf, hM, henv.seedB 0 (by decide)]
  simp only [List.append_assoc]

/-- The fields of lane 0 of `B`'s address: `FORS_ROOTS`, `kp`, 0, 0. -/
theorem pkFields_ok (hF : FP p) {t : State} (hx : FK p σ S sig pk a I t) {N : Nat}
    (hR : RT p σ S sig pk a I N t.mem) :
    WP isa (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).adrsOff) ++ setField .t2 16 4 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0)) t fun u =>
      FK p σ S sig pk a I u ∧ RT p σ S sig pk a I N u.mem ∧
      bytesAt u.mem (at' S (Layout.laneB 0 + p.n + 16)) 16 = ufld 4 (σ.gpr .a2).toNat 0 0 := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have hkn := hF.kn
  have eB : Layout.laneB 0 = 3488 := rfl
  have hfit := hx.fit
  simp only [layout, Layout.adrsOff]
  rw [← List.append_nil (setField .t2 28 0)]
  simp only [List.append_assoc]
  refine lea_ok (Or.inr (by decide)) (by rw [eB]; omega) fun t₁ o₁ e₁ => ?_
  have e₁' : t₁.gpr .t2 = at' S (Layout.laneB 0 + p.n) := by rw [e₁, hx.s2]
  have al : ∀ i, i % 4 = 0 → i ≤ 28 → (t₁.gpr .t2 + BitVec.ofNat 64 i).toNat % 4 = 0 := fun i h₁ h₂ => by
    rw [e₁', at_add]; exact hx.al4 (by rw [eB]; omega) (by rw [eB]; omega)
  have inB : ∀ i, i ≤ 28 → InRegions t.wr (t₁.gpr .t2 + BitVec.ofNat 64 i) 4 := fun i h => by
    rw [e₁', at_add]; exact in_scr hx.wS (by rw [eB]; omega)
  refine setField_ok (b := .t2) (by decide) (d := 16) (v := 4) (by decide) (al 16 rfl (by decide))
    (by rw [o₁.wr]; exact inB 16 (by decide)) fun t₂ P₂ => ?_
  have g₂ : t₂.gpr .t2 = t₁.gpr .t2 := P₂.keep.get _ (by decide)
  refine setFieldR_ok (b := .t2) (r := .s3) (by decide) (by decide) (d := 20) (by decide)
    (by rw [g₂, P₂.keep.wr, o₁.wr]; exact inB 20 (by decide)) fun t₃ P₃ => ?_
  have g₃ : t₃.gpr .t2 = t₁.gpr .t2 := by rw [P₃.keep.get _ (by decide), g₂]
  refine setField_ok (b := .t2) (by decide) (d := 24) (v := 0) (by decide) (by rw [g₃]; exact al 24 rfl (by decide))
    (by rw [g₃, P₃.keep.wr, P₂.keep.wr, o₁.wr]; exact inB 24 (by decide)) fun t₄ P₄ => ?_
  have g₄ : t₄.gpr .t2 = t₁.gpr .t2 := by rw [P₄.keep.get _ (by decide), g₃]
  refine setField_ok (b := .t2) (by decide) (d := 28) (v := 0) (by decide) (by rw [g₄]; exact al 28 rfl (by decide))
    (by rw [g₄, P₄.keep.wr, P₃.keep.wr, P₂.keep.wr, o₁.wr]; exact inB 28 (by decide)) fun t₅ P₅ => WP.block_nil ?_
  have f₂ := P₂.frame
  have f₃ := P₃.frame
  have f₄ := P₄.frame
  have f₅ := P₅.frame
  have b₂ := P₂.bytes
  have b₃ := P₃.bytes
  have b₄ := P₄.bytes
  have b₅ := P₅.bytes
  rw [e₁', at_add] at f₂ b₂
  rw [g₂, e₁', at_add] at f₃ b₃
  rw [g₃, e₁', at_add] at f₄ b₄
  rw [g₄, e₁', at_add] at f₅ b₅
  rw [o₁.mem] at f₂
  have hs3 : t₂.gpr .s3 = σ.gpr .a2 := by rw [P₂.keep.get _ (by decide), o₁.get _ (by decide), hx.s3]
  rw [hs3] at b₃
  have F5 : Frame [(⟨at' S (Layout.laneB 0 + p.n + 16), 4⟩ : Region), ⟨at' S (Layout.laneB 0 + p.n + 20), 4⟩,
      ⟨at' S (Layout.laneB 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneB 0 + p.n + 28), 4⟩] t.mem t₅.mem :=
    (((f₂.mono (by simp)).trans (f₃.mono (by simp))).trans (f₄.mono (by simp))).trans (f₅.mono (by simp))
  have K5 : Keep [.t2, .t0] t t₅ := ((o₁.keep.trans ((P₂.keep.trans P₃.keep).trans (P₄.keep.trans P₅.keep)))).mono
    (by decide)
  refine ⟨hx.step hF (by decide) K5 F5 fun r hr => ?_, hR.keep hF F5 fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, .inr (.inr (.inr ⟨by omega, by rw [Layout.strideB, eB]; omega⟩))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact disj_scr S (by omega) (by rw [eB]; omega) (by rw [eB]; omega)
  · exact fld4 (by rw [eB]; omega)
      (by rw [show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega]; exact f₃)
      (by rw [show Layout.laneB 0 + p.n + 16 + 8 = Layout.laneB 0 + p.n + 24 by omega]; exact f₄)
      (by rw [show Layout.laneB 0 + p.n + 16 + 12 = Layout.laneB 0 + p.n + 28 by omega]; exact f₅)
      b₂ (by rw [show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega]; exact b₃)
      (by rw [show Layout.laneB 0 + p.n + 16 + 8 = Layout.laneB 0 + p.n + 24 by omega]; exact b₄)
      (by rw [show Layout.laneB 0 + p.n + 16 + 12 = Layout.laneB 0 + p.n + 28 by omega]; exact b₅)

/-- A call of the single-lane `thash` on lane 0 of `B`, with a message of `len` bytes. -/
theorem th1_ok (hF : FP p) {t1 : Prog isa} (hv : XmssPk.T1Ok p t1) (hd : sdepth t1 ≤ t4Stack) (name : String)
    {len : Nat} (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ Layout.strideB) (hlo : (famOf p).LenOk p.n len)
    {t : State} (hx : FK p σ S sig pk a I t) {Q : State → Prop}
    (k : ∀ t', FK p σ S sig pk a I t' →
      bytesAt t'.mem (at' S (Layout.laneB 0 + p.n + 32)) p.n =
        (famOf p).th pk (bytesAt t.mem (at' S (Layout.laneB 0)) len) p.n → Q t') :
    WP isa (thashCall (layout p) name t1 Layout.oB Layout.strideB len) t Q := by
  have hn := hF.n32
  have hn16 := hF.n16
  refine WP.seq (WP.mono (XmssPk.targs1_ok hF.sz (o := Layout.oB) (st := Layout.strideB) (.inr ⟨rfl, rfl⟩) hll hx.s2)
    fun u hu => ?_)
  obtain ⟨ou, u0, u1, u2, u3, u4⟩ := hu
  have xu : FK p σ S sig pk a I u := hx.regs hF (by decide) ou.keep ou.mem
  have hkey : bytesAt u.mem (at' S Layout.oB) p.n = pk := xu.env.seedB 0 (by decide)
  refine XmssPk.t1call_ok hv hd name (s := u) (S := S) (o := Layout.oB) (st := Layout.strideB) (len := len)
    xu.wS xu.fit xu.reg.scr_al (.inr ⟨rfl, rfl⟩) u0 u1 u2 u3 u4 hlp hlm hll
    (by simp only [Layout.strideB]; omega) hlo
    (by rw [xu.sp]; exact xu.reg.sp_al) (by rw [xu.sp]; exact xu.reg.sp_le) (by rw [xu.sp]; exact xu.reg.stk_scr)
    (by rw [hkey]; exact xu.env.ready) fun t' h₁ h₂ h₃ h₄ h₆ h₇ => ?_
  rw [hkey, ou.mem] at h₆
  rw [ou.mem, xu.sp] at h₇
  have hW : ∀ r ∈ [(⟨at' S (Layout.oB + p.n + 32), p.n⟩ : Region), ⟨at' S Layout.oW, workUsed⟩, below σ.sp t4Stack],
      (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have eB' : Layout.oB = 3488 := rfl
      exact .inl ⟨_, _, rfl, .inr (.inr (.inr ⟨by rw [laneB0_eq, eB']; omega,
        by rw [laneB0_eq, eB']; simp only [Layout.strideB]; omega⟩))⟩
    · exact .inl ⟨_, _, rfl, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
    · exact .inr rfl
  refine k t' (hx.ofFrame hF (h₁.trans ou.rd) (h₂.trans ou.wr) (h₃.trans ou.sp)
      (fun r hr => by rw [h₄ r (by revert hr; revert r; decide)]; exact ou.get _ (by revert hr; revert r; decide))
      h₇ hW) h₆

end

/-! ## The whole function -/

theorem restore_eq : restoreRegs 2 Verify.fsaved = restoreRegsAt 256 Verify.fsaved := rfl

/-- What `forsPk` leaves. -/
structure FPost (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (s : State) : Prop where
  abi : abiPreserved σ s
  env : Env p s.mem S pk a
  frame : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem s.mem
  msg : bytesAt s.mem (at' S Layout.oMsg) p.n = (famOf p).th pk (pk ++ a ++ ufld 4 (σ.gpr .a2).toNat 0 0 ++
    (List.range p.k).flatMap fun i => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I i p.a) p.n

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- `pkFors`: `T_k` of the roots, to `oMsg`. -/
theorem pkFors_ok (hF : FP p) {f : Shake.Fns} (hv1 : XmssPk.T1Ok p f.t1) (hd1 : sdepth f.t1 ≤ t4Stack) {t : State}
    (hK₂ : FK p σ S sig pk a I t) (hR₂ : RT p σ S sig pk a I p.k t.mem) :
    WP isa (Fors.pkFors (layout p) p.k f.t1name f.t1) t fun t' => FK p σ S sig pk a I t' ∧
      bytesAt t'.mem (at' S Layout.oMsg) p.n = (famOf p).th pk (pk ++ a ++ ufld 4 (σ.gpr .a2).toNat 0 0 ++
        (List.range p.k).flatMap fun i => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I i p.a) p.n := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have hkn := hF.kn
  have eB : Layout.laneB 0 = 3488 := rfl
  have eM : Layout.oMsg = 960 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  unfold Fors.pkFors
  refine WP.seq (WP.mono (pkFields_ok hF hK₂ hR₂) fun t₃ ⟨hK₃, hR₃, hf₃⟩ => ?_)
  simp only [layout]
  refine WP.seq (th1_ok hF hv1 hd1 f.t1name (len := p.n + 32 + p.k * p.n) (by omega)
    (by have : p.k * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero, Nat.zero_mod]
        omega) (by simp only [Layout.strideB]; omega)
    hF.sz.fok.lenK hK₃ fun t₄ hK₄ ho₄ => ?_)
  simp only [Layout.msgOff]
  refine lea_ok (Or.inr (by decide)) (by rw [eB]; omega) fun t₅ o₅ e₅ => ?_
  have hb₅ : t₅.gpr .s2 = S := by rw [o₅.get .s2 (by decide), hK₄.s2]
  have e₅' : t₅.gpr .t2 + BitVec.ofNat 64 0 = at' S (Layout.laneB 0 + p.n + 32) := by
    rw [BitVec.add_zero, e₅, hK₄.s2, Nat.add_assoc]
  have hw₅ : (⟨S, 65536⟩ : Region) ∈ t₅.wr := by rw [o₅.wr]; exact hK₄.wS
  rw [← List.append_nil (copyWords _ _ _ _ _)]
  refine copyWords_ok (t := .s2) (sr := .t2) (d₂ := Layout.oMsg) (d₁ := 0) (w := p.n / 8)
    (by decide) (by decide) (by omega) (by rw [eM]; omega)
    (by rw [e₅']; exact hK₄.al (by rw [eB]; omega) (by rw [eB]; omega))
    (by rw [hb₅]; exact hK₄.al (by rw [eM]; omega) (by decide))
    ⟨by rw [e₅', h8n]; exact in_scr' hw₅ (by rw [eB]; omega), by rw [hb₅, h8n]; exact in_scr hw₅ (by rw [eM]; omega),
      by rw [hb₅, e₅', h8n]; exact disj_scr S (by rw [eM, eB]; omega) (by rw [eM]; omega) (by rw [eB]; omega), by omega⟩
    fun t₆ k₆ f₆ c₆ => WP.block_nil ?_
  rw [hb₅, h8n] at f₆ c₆
  rw [e₅'] at c₆
  rw [o₅.mem] at f₆ c₆
  refine ⟨hK₄.step hF (R := [.t2, .t6]) (by decide) ((o₅.keep.trans k₆).mono (by decide))
    f₆ fun r hr => ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, _, rfl, .inr (.inl ⟨Nat.le_refl _, by rw [eM]; omega⟩)⟩
  have hM : bytesAt t₃.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n) =
      (List.range p.k).flatMap fun i => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I i p.a := by
    rw [XmssPk.bytesAt_flat]
    exact Proof.SlhDsa.flatMap_range_congr fun i hi => by rw [at_add]; exact hR₃ i hi hi
  rw [c₆, ho₄, laneB_msg hK₃.env hf₃ hM]

/-- The restores, from `FK`: the calling convention. -/
theorem restore_ok {t : State} (hK₆ : FK p σ S sig pk a I t) :
    WP isa (.block (restoreRegs 2 Verify.fsaved)) t fun t' => abiPreserved σ t' ∧ t'.mem = t.mem := by
  rw [restore_eq, ← List.append_nil (restoreRegsAt _ _)]
  refine restoreRegsAt_ok (by decide) (by decide) (by rw [hK₆.s2]; exact hK₆.al (by decide) (by decide))
    (by rw [hK₆.s2]; exact in_scr' hK₆.wS (by decide)) fun t' o' g' => WP.block_nil ?_
  have hg : ∀ (i : Nat) (h : i < 10), t'.gpr (Verify.fsaved[i]'h) = σ.gpr (Verify.fsaved[i]'h) := fun i h => by
    rw [g' i h, hK₆.s2]; exact hK₆.saved i h
  refine ⟨⟨fun r hr => ?_, by rw [o'.sp, hK₆.sp], hg 9 (by decide)⟩, o'.mem⟩
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [o'.gpr _ (by decide)]; exact hK₆.kept _ (by decide)
  · rw [o'.gpr _ (by decide)]; exact hK₆.kept _ (by decide)
  · exact hg 0 (by decide)
  · exact hg 1 (by decide)
  · exact hg 2 (by decide)
  · exact hg 3 (by decide)
  · exact hg 4 (by decide)
  · exact hg 5 (by decide)
  · exact hg 6 (by decide)
  · exact hg 7 (by decide)
  · exact hg 8 (by decide)
  · rw [o'.gpr _ (by decide)]; exact hK₆.kept _ (by decide)

end

section
variable {σ : State} {S sig : Addr} {pk a : List Byte}

theorem forsPk_wp (hF : FP p) (c : Ctx p σ S sig) (hE : Env p σ.mem S pk a) {f : Shake.Fns}
    (hv4 : Wots4.T4Ok p f.t4) (hd4 : sdepth f.t4 ≤ t4Stack) (hv1 : XmssPk.T1Ok p f.t1) (hd1 : sdepth f.t1 ≤ t4Stack) :
    WP isa (Verify.forsPk p f) σ (FPost p σ S sig pk a (Ix p σ.mem S)) := by
  have hk1 := hF.k14
  have hIa : ∀ i < p.k, Ix p σ.mem S i < 2 ^ p.a := fun i _ => ix_lt _ _ _
  unfold Verify.forsPk
  refine WP.seq (WP.mono (entry_ok hF c hE) fun t₁ ⟨hK₁, h5⟩ => ?_)
  have g₁ : GI p σ S sig pk a (Ix p σ.mem S) (nG p) t₁ :=
    ⟨by simp only [nG]; omega, Nat.le_refl _, hK₁, by rw [Nat.sub_self, h5], by rw [Nat.sub_self]; omega,
      fun _ _ h => absurd h (by omega)⟩
  refine WP.seq (WP.mono (wpLoop (Q := fun v => FK p σ S sig pk a (Ix p σ.mem S) v ∧
      RT p σ S sig pk a (Ix p σ.mem S) p.k v.mem) (fun m => decide (m ≠ 1)) (· - 1)
    (groups_step hF hIa hv4 hd4) (nG p) g₁) fun t₂ ⟨hK₂, hR₂⟩ => ?_)
  refine WP.seq (WP.mono (pkFors_ok hF hv1 hd1 hK₂ hR₂) fun t₆ ⟨hK₆, hm₆⟩ => ?_)
  exact WP.mono (restore_ok hK₆) fun t' ⟨habi, hm⟩ =>
    ⟨habi, by rw [hm]; exact hK₆.env, by rw [hm]; exact hK₆.frame, by rw [hm, hm₆]⟩

end

/-! ## Correctness -/

/-- The indices are the specification's. -/
theorem ix_eq (hF : FP p) (m : Mem) (S : Addr) {i : Nat} (hi : i < p.k) :
    Ix p m S i = (base2b (mdAt p m S) p.a p.k).getD i 0 := by
  have hmd : p.mdLen = (p.k * p.a + 7) / 8 := rfl
  have hl : (mdAt p m S).length = (p.k * p.a + 7) / 8 := by rw [mdAt, bytesAt_length, hmd]
  have hb : i * p.a / 8 < p.mdLen := by
    rw [hmd]; have := Nat.mul_le_mul_right p.a (show i + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this
    have := hF.a6; omega
  have gd : ∀ j, j < (mdAt p m S).length → ((mdAt p m S).getD j 0).toNat = (m (at' S (Layout.oDigest + j))).toNat :=
    fun j hj => by
      rw [mdAt, bytesAt_getD _ _ (by rw [mdAt, bytesAt_length] at hj; exact hj), at_add]
  exact (X86_64.Fors.index_eq hl hF.a14 hi (gd _ (by rw [mdAt, bytesAt_length]; exact hb)).symm
    (fun h => (gd _ h).symm) (fun h => (gd _ h).symm) (m _).isLt (m _).isLt).symm

/-- **`forsPk` meets `forsPkContract`**, for any `thash` of four lanes and
any single-lane `thash` meeting `thash4Contract (famOf p) 4 p.n` and
`… 1 p.n` with at most `t4Stack` bytes of stack. -/
theorem forsPk_correct (hz : Sz p) (hA : FA p) {f : Shake.Fns}
    (ht4 : Verified RISCV64.target f.t4 (thash4Contract (famOf p) 4 p.n)) (hd4 : sdepth f.t4 ≤ 608)
    (ht1 : Verified RISCV64.target f.t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth f.t1 ≤ 608) :
    ∀ s, (forsPkContract p).pre s → ∃ t s', Exec isa (Verify.forsPk p f) s t s' ∧ abiPreserved s s' ∧
      (forsPkContract p).post s s' := by
  have hF : FP p := ⟨hz, hA⟩
  intro s ⟨R, ⟨pk, a, hE⟩, hkp⟩
  have c : Ctx p s (s.gpr .a0) (s.gpr .a1) := ⟨rfl, rfl, R, hkp⟩
  obtain ⟨t, s', he, q⟩ := forsPk_wp hF c hE ht4.1 hd4 ht1.1 hd1
  refine ⟨t, s', he, q.abi, fun pk' a' hE' => ?_⟩
  obtain ⟨e₁, e₂⟩ := env_unique hE hE'
  subst e₁ e₂
  refine ⟨q.env, ?_, q.frame⟩
  have ha16 := env_a16 hE
  have hk32 : p.k * 2 ^ p.a ≤ 2 ^ 32 := Nat.le_trans hF.kpow (by decide)
  rw [q.msg, Proof.SlhDsa.forsPkFromSig_eq p ha16 hkp hk32,
    ← hz.fok.tw.T _ _ _ (env_pk hE) (Proof.SlhDsa.adrsOf_length ha16 _ _ _ _)]
  simp only [adrsOf, ufld, List.append_assoc]
  refine congrArg (fun X => (famOf p).th pk (pk ++ (a ++ (toByte 4 4 ++ (toByte (s.gpr .a2).toNat 4 ++
    (toByte 0 4 ++ (toByte 0 4 ++ X)))))) p.n) (Proof.SlhDsa.flatMap_range_congr fun i hi => ?_)
  have hsl := forsSig_le hi (Nat.le_refl p.a)
  have e1 : p.n * (i * (p.a + 1) + 1) = p.n * (i * (p.a + 1)) + p.n := Nat.mul_succ _ _
  simp only [rootZ]
  rw [ix_eq hF _ _ hi, chunk, XmssPk.bytesAt_drop_take _ _ (by rw [e1, Nat.mul_comm p.a p.n]; omega),
    XmssPk.bytesAt_drop_take _ _ (by omega), sigOff, e1]
  simp only [adrsOf, List.append_assoc]

/-- The stack `forsPk` and its calls take: the two `thash`es'. -/
theorem forsPk_sdepth (f : Shake.Fns) : sdepth (Verify.forsPk p f) = max (sdepth f.t4) (sdepth f.t1) := by
  simp [sdepth, Verify.forsPk, Verify.forsGroup, Verify.forsLeaves, Verify.forsUp, Verify.forsUpLane, Fors.pkFors,
    Fors.indices, thashCall, Verify.leafLanes, Verify.leafLane, copyN, copyLoop]

theorem forsPk_sdepth_le {f : Shake.Fns} (hd4 : sdepth f.t4 ≤ 608) (hd1 : sdepth f.t1 ≤ 608) :
    sdepth (Verify.forsPk p f) ≤ 608 := by
  rw [forsPk_sdepth]; exact Nat.max_le.mpr ⟨hd4, hd1⟩

end VG.Proof.SlhDsa.RISCV64.ForsPk
