module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsGroup
public import VerifiedGarbage.Proof.SlhDsa.ForsSpec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `forsPk`: the groups, `T_k` of the roots, and correctness

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsMain.lean`). The groups' loop
(`groups_step`), `pkFors` (`pk_ok`: the fields of `FORS_ROOTS`, `T_k`, the
public key to `oMsg`) and the restores (`forsPk_wp`), and the FORS public key
it computes, `forsPkFromSig` (`forsPk_correct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame readW_frame)

variable {p : Params}

/-! ## The groups -/

/-- The number of groups. -/
abbrev nG (p : Params) : Nat := (p.k + 3) / 4

/-- The groups' loop at measure `m`: the group from `4(G - m)`. -/
def GI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ nG p ∧ GP p σ S sig pk a I (4 * (nG p - m)) u

/-- A pass of the groups' loop. -/
theorem groups_step (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (ht : f.t4 = T.code) (m : Nat) (u : State) (hu : GI p σ S sig pk a I m u) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.forsGroup p f) u fun u' =>
      isa.eval (.nonzero .d .r9) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → FK p σ S sig pk a I u' ∧ RT p σ S sig pk a I p.k u'.mem) ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ GI p σ S sig pk a I (m - 1) u') := by
  obtain ⟨hm1, hmG, hg⟩ := hu
  have hk1 := hF.k1
  refine WP.mono (forsGroup_ok hF c hIa T ht hg) fun u' ⟨hK, h22, h9, hR⟩ => ?_
  have hmG' : m ≤ (p.k + 3) / 4 := hmG
  have hiff : (4 * (nG p - m) + 4 < p.k) ↔ m ≠ 1 := by simp only [nG]; omega
  refine ⟨?_, fun hd => ⟨hK, fun c' hc _ => hR c' hc ?_⟩, fun hd => ?_⟩
  · rw [eval_nonzero_ofNat' _ _ (by split <;> decide) h9]
    refine congrArg some (decide_eq_decide.mpr ?_)
    by_cases h : 4 * (nG p - m) + 4 < p.k
    · simp only [h, ↓reduceIte]; exact ⟨fun _ => hiff.mp h, fun _ => by decide⟩
    · simp only [h, ↓reduceIte]; exact ⟨fun h' => absurd rfl h', fun h' => absurd (hiff.mpr h') h⟩
  · have : m = 1 := by simpa using hd
    subst this; simp only [nG]; omega
  · have : m ≠ 1 := by simpa using hd
    exact ⟨by omega, by omega, by simp only [nG]; omega, hK, by rw [h22]; congr 1; simp only [nG]; omega,
      by simp only [nG]; omega,
      by rw [show 4 * (nG p - (m - 1)) = 4 * (nG p - m) + 4 by simp only [nG]; omega]; exact hR⟩

/-! ## `pkFors` -/

/-- The fields of lane 0 of the lanes `B` for `T_k`: `FORS_ROOTS`, `kp`, 0, 0. -/
theorem pkFields_ok (hn32 : p.n ≤ 32) {S : Addr} {t : State} {is : List Instr} {Q : State → Prop}
    (h19 : t.gpr .r19 = S) (hKP : (t.gpr .r20).toNat < 2 ^ 32) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (K : ∀ t', Keep [.r9] t t' →
      bytesAt t'.mem (at' S (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 4 4 ++ (toByte (t.gpr .r20).toNat 4 ++ (toByte 0 4 ++ toByte 0 4)) →
      Frame [⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩] t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0 ++ is)) t Q := by
  have hB := laneB0_eq
  simp only [Layout.adrsOff, List.append_assoc]
  refine Blocks.setField_ok ⟨by decide, by decide⟩ (by rw [hB]; omega) (by decide)
    (by rw [h19]; exact in_scr hw (by rw [hB]; omega)) fun t₁ f₁ => ?_
  have hb₁ : t₁.gpr .r19 = S := by rw [f₁.gpr .r19 (by decide), h19]
  refine Blocks.setFieldR_ok (r := .r20) ⟨by decide, by decide⟩ (by decide) (by rw [hB]; omega)
    (by rw [f₁.gpr .r20 (by decide)]; exact hKP)
    (by rw [hb₁]; exact in_scr (by rw [f₁.wr]; exact hw) (by rw [hB]; omega)) fun t₂ f₂ => ?_
  have hb₂ : t₂.gpr .r19 = S := by rw [f₂.gpr .r19 (by decide), hb₁]
  refine Blocks.setField_ok ⟨by decide, by decide⟩ (by rw [hB]; omega) (by decide)
    (by rw [hb₂]; exact in_scr (by rw [f₂.wr, f₁.wr]; exact hw) (by rw [hB]; omega)) fun t₃ f₃ => ?_
  have hb₃ : t₃.gpr .r19 = S := by rw [f₃.gpr .r19 (by decide), hb₂]
  refine Blocks.setField_ok ⟨by decide, by decide⟩ (by rw [hB]; omega) (by decide)
    (by rw [hb₃]; exact in_scr (by rw [f₃.wr, f₂.wr, f₁.wr]; exact hw) (by rw [hB]; omega))
    fun t₄ f₄ => ?_
  have e₁ := f₁.frame; have e₂ := f₂.frame; have e₃ := f₃.frame; have e₄ := f₄.frame
  rw [h19] at e₁
  rw [hb₁] at e₂
  rw [hb₂] at e₃
  rw [hb₃] at e₄
  refine K t₄ ((((FieldPost.keep f₁).vcat (FieldPost.keep f₂)).vcat ((FieldPost.keep f₃).vcat
    (FieldPost.keep f₄))).mono (by decide)) ?_ ?_
  · have b₁ := f₁.bytes
    have b₂ := f₂.bytes
    have b₃ := f₃.bytes
    have b₄ := f₄.bytes
    rw [h19] at b₁
    rw [hb₁, f₁.gpr .r20 (by decide)] at b₂
    rw [hb₂] at b₃
    rw [hb₃] at b₄
    exact fld4 (by rw [hB]; omega)
      (by rw [show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega]; exact e₂)
      (by rw [show Layout.laneB 0 + p.n + 16 + 8 = Layout.laneB 0 + p.n + 24 by omega]; exact e₃)
      (by rw [show Layout.laneB 0 + p.n + 16 + 12 = Layout.laneB 0 + p.n + 28 by omega]; exact e₄) b₁
      (by rw [show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega]; exact b₂)
      (by rw [show Layout.laneB 0 + p.n + 16 + 8 = Layout.laneB 0 + p.n + 24 by omega]; exact b₃)
      (by rw [show Layout.laneB 0 + p.n + 16 + 12 = Layout.laneB 0 + p.n + 28 by omega]; exact b₄)
  · have sub : ∀ o, o + 4 ≤ 16 → ∀ r ∈ [(⟨at' S (Layout.laneB 0 + p.n + 16 + o), 4⟩ : Region)],
        ∃ R ∈ [(⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩ : Region)], Region.Sub r R := fun o ho r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩
    rw [show Layout.laneB 0 + p.n + 16 = Layout.laneB 0 + p.n + 16 + 0 from rfl] at e₁
    rw [show Layout.laneB 0 + p.n + 20 = Layout.laneB 0 + p.n + 16 + 4 by omega] at e₂
    rw [show Layout.laneB 0 + p.n + 24 = Layout.laneB 0 + p.n + 16 + 8 by omega] at e₃
    rw [show Layout.laneB 0 + p.n + 28 = Layout.laneB 0 + p.n + 16 + 12 by omega] at e₄
    exact (((e₁.sub (sub 0 (by decide))).trans (e₂.sub (sub 4 (by decide)))).trans
      (e₃.sub (sub 8 (by decide)))).trans (e₄.sub (sub 12 (by decide)))

/-- What `pkFors` changes. -/
abbrev pkW (n : Nat) (S : Addr) (sp : Addr) : List Region :=
  [⟨at' S (Layout.laneB 0 + n + 16), 16⟩] ++ Wots4.t4ch n S Layout.oB Layout.strideB sp ++ [⟨at' S Layout.oMsg, n⟩]

/-- The fields `pkFors` gives lane 0 of the lanes `B`. -/
abbrev pkF (kp : Nat) : List Byte := toByte 4 4 ++ (toByte kp 4 ++ (toByte 0 4 ++ toByte 0 4))

theorem pres_r79 : ∀ r ∈ preserved, r ∉ [Reg.r9] ∧ r ∉ [Reg.r7] := by decide

/-- `pkFors`: `T_k` of the `k` roots in lane 0's message to `oMsg`. -/
theorem pk_ok (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {S : Addr} {t : State}
    {Q : State → Prop} (hk : p.k * p.n + p.n + 32 ≤ Layout.strideB) (hk0 : 0 < p.k)
    (h19 : t.gpr .r19 = S) (hKP : (t.gpr .r20).toNat < 2 ^ 32) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (K : ∀ t', t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      ((famOf p).Tab (bytesAt t.mem (at' S (Layout.laneB 0)) p.n) t.mem S → bytesAt t'.mem (at' S Layout.oMsg) p.n =
        (famOf p).th (bytesAt t.mem (at' S (Layout.laneB 0)) p.n)
          (bytesAt t.mem (at' S (Layout.laneB 0)) (p.n + 16) ++ pkF (t.gpr .r20).toNat ++
          bytesAt t.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n)) p.n) →
      Frame (pkW p.n S t.sp) t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code) t Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hB := laneB0_eq
  have eM : Layout.oMsg = 1984 := rfl
  have eSB : Layout.strideB = 2208 := rfl
  unfold Impl.SlhDsa.PPC64LE.Fors.pkFors
  have hb : WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0)) t
      (fun t₁ => Keep [.r9] t t₁ ∧ bytesAt t₁.mem (at' S (Layout.laneB 0 + p.n + 16)) 16 = pkF (t.gpr .r20).toNat ∧
        Frame [⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩] t.mem t₁.mem) := by
    rw [← List.append_nil (_ ++ Impl.SlhDsa.PPC64LE.setField _ _ 0)]
    exact pkFields_ok hn32 h19 hKP hw fun t₁ k₁ b₁ f₁ => WP.block_nil ⟨k₁, b₁, f₁⟩
  refine WP.seq (WP.mono hb fun t₁ ⟨k₁, b₁, f₁⟩ => ?_)
  have h19₁ : t₁.gpr .r19 = S := by rw [k₁.vg .r19, h19]
  refine WP.seq (tcall_ok hz T name (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n)
    (Or.inr ⟨rfl, rfl⟩) (by omega) (by rw [Nat.add_mod, Nat.add_mod p.n, hn8, Nat.mul_mod, hn8]; simp)
    (by rw [eSB] at hk ⊢; omega) hz.fok.lenK h19₁ (by rw [k₁.wr]; exact hw) hfit (by rw [k₁.sp]; exact hsp)
    (by rw [k₁.sp]; exact hstk) fun t₇ hc => ?_)
  have h19₇ : t₇.gpr .r19 = S := by rw [hc.cs _ (by decide), h19₁]
  have hw₇ : (⟨S, 65536⟩ : Region) ∈ t₇.wr := by rw [hc.wr, k₁.wr]; exact hw
  rw [← List.append_nil (Impl.SlhDsa.PPC64LE.copyWords _ _ _ _ _)]
  refine copyW (t := .r19) (sr := .r19) (d₂ := Layout.oMsg) (d₁ := Layout.laneB 0 + p.n + 32) (w := p.n / 8)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by rw [hB]; omega) (by rw [eM])
    (by rw [h19₇]; exact in_scr' hw₇ (by rw [hB]; omega)) (by rw [h19₇]; exact in_scr hw₇ (by rw [eM]; omega))
    (by rw [h19₇]; exact disj_scr S (by rw [hB, eM]; omega) (by rw [eM]; omega) (by rw [hB]; omega))
    (by rw [hB]; omega) (by rw [eM]; omega)
    fun t₈ k₈ f₈ c₈ => WP.block_nil ?_
  rw [h19₇, show 8 * (p.n / 8) = p.n by omega] at f₈ c₈
  have hlane : bytesAt t₁.mem (at' S (Layout.laneB 0)) (p.n + 32 + p.k * p.n) =
      bytesAt t.mem (at' S (Layout.laneB 0)) (p.n + 16) ++ pkF (t.gpr .r20).toNat ++
        bytesAt t.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n) := by
    rw [show p.n + 32 + p.k * p.n = p.n + 16 + (16 + p.k * p.n) by omega,
      bytesAt_cat t₁.mem S (Layout.laneB 0) (p.n + 16) (16 + p.k * p.n),
      bytesAt_cat t₁.mem S (Layout.laneB 0 + (p.n + 16)) 16 (p.k * p.n),
      show Layout.laneB 0 + (p.n + 16) = Layout.laneB 0 + p.n + 16 by omega, b₁,
      show Layout.laneB 0 + p.n + 16 + 16 = Layout.laneB 0 + p.n + 32 by omega, List.append_assoc]
    have hk1 : ∀ {o l : Nat}, o + l ≤ Layout.laneB 0 + p.n + 16 ∨ Layout.laneB 0 + p.n + 32 ≤ o → o + l ≤ 65536 →
        bytesAt t₁.mem (at' S o) l = bytesAt t.mem (at' S o) l := fun h₁ h₂ =>
      bytesAt_frame f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S h₁ h₂ (by rw [hB]; omega)) (by omega)
    rw [hk1 (by omega) (by rw [hB]; omega), hk1 (by omega) (by rw [eSB] at hk; rw [hB]; omega)]
    simp only [pkF, List.append_assoc]
  have hkey : bytesAt t₁.mem (at' S (Layout.laneB 0)) p.n = bytesAt t.mem (at' S (Layout.laneB 0)) p.n :=
    bytesAt_frame f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S (.inl (by rw [hB]; omega)) (by rw [hB]; omega)
        (by rw [hB]; omega)) (by omega)
  refine K t₈ (by rw [k₈.rd, hc.rd, k₁.rd]) (by rw [k₈.wr, hc.wr, k₁.wr]) (by rw [k₈.sp, hc.sp, k₁.sp])
    (fun r hr => by rw [k₈.gpr r (pres_r79 r hr).2, hc.cs r hr, k₁.gpr r (pres_r79 r hr).1]) (fun htab => ?_) ?_
  · have ht₁ : (famOf p).Tab (bytesAt t₁.mem (at' S Layout.oB) p.n) t₁.mem S := by
      refine TreeBase.tabKey_frame htab f₁ (fun r hr => ?_) (by omega)
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨disj_scr S (by rw [hB]; simp only [tabOff, tabLen]; omega) (by simp only [tabOff, tabLen]; omega)
          (by rw [hB]; omega),
        disj_scr S (by rw [hB]; simp only [Layout.oB]; omega) (by simp only [Layout.oB]; omega)
          (by rw [hB]; omega)⟩
    rw [c₈, show Layout.laneB 0 + p.n + 32 = Layout.oB + 0 * Layout.strideB + p.n + 32 by rfl, hc.out ht₁ 0 (by decide),
      Nat.zero_mul, Nat.add_zero, show Layout.oB = Layout.laneB 0 from rfl, hkey, hlane]
  · have hcf := hc.frame
    rw [k₁.sp] at hcf
    refine ((f₁.mono fun r hr => ?_).trans (hcf.mono fun r hr => ?_)).trans (f₈.mono fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr; simp [pkW]
    · simp only [pkW, List.mem_append]; exact .inl (.inr hr)
    · simp only [List.mem_singleton] at hr; subst hr; simp [pkW]

/-! ## The restores -/

/-- The roots, `n` bytes each. -/
theorem bytesAt_flat (m : Mem) (S : Addr) (b n : Nat) :
    ∀ L, bytesAt m (at' S b) (L * n) = (List.range L).flatMap fun i => bytesAt m (at' S (b + i * n)) n
  | 0 => by simp [bytesAt]
  | L + 1 => by
    rw [Nat.add_mul, Nat.one_mul, bytesAt_cat, bytesAt_flat m S b n L, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

/-- What `forsPk` leaves. -/
structure FPost (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (s : State) : Prop where
  abi : abiPreserved σ s
  env : Env p s.mem S pk a
  frame : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem s.mem
  msg : bytesAt s.mem (at' S Layout.oMsg) p.n = (famOf p).th pk (pk ++ a ++ pkF (σ.gpr .r5).toNat ++
    (List.range p.k).flatMap fun i => rootZ p σ.mem sig pk a (σ.gpr .r5).toNat I i p.a) p.n

theorem pkW_changes (hF : FP p) (S sp : Addr) :
    ∀ r ∈ pkW p.n S sp, ∃ R ∈ changes p S ++ [below sp t4Stack], Region.Sub r R := by
  have hn := hF.n32
  intro r hr
  simp only [pkW, Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | ⟨j, hj, rfl⟩ | rfl | rfl) | rfl
  · refine ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, List.mem_append_left _ ?_,
      Region.sub_prefix (by simp only [Layout.strideB]; omega)⟩
    simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
    exact .inl (.inr ⟨0, by decide, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  · refine ⟨⟨at' S (Layout.laneB j + p.n + 16), Layout.strideB - p.n - 16⟩, List.mem_append_left _ ?_, ?_⟩
    · simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
      exact .inl (.inr ⟨j, hj, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    · simp only [Layout.laneB, Layout.oB, Layout.strideB]
      exact Offset.sub S (by omega) (by omega)
  · exact ⟨_, List.mem_append_left _ (by simp [changes]), fun _ h => h⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩
  · exact ⟨⟨at' S Layout.oMsg, 64⟩, List.mem_append_left _ (by simp [changes]), Region.sub_prefix (by omega)⟩

theorem pkW_disj (hF : FP p) (S : Addr) {sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {o l : Nat}
    (h₀ : workUsed ≤ o) (h₁ : o + l ≤ 3216) (h₂ : o + l ≤ 1984 ∨ 2048 ≤ o) :
    ∀ r ∈ pkW p.n S sp, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hF.n32
  intro r hr
  simp only [pkW, Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | ⟨j, hj, rfl⟩ | rfl | rfl) | rfl
  · rw [laneB0_eq]; exact disj_scr S (by omega) (by omega) (by omega)
  · simp only [Layout.oB, Layout.strideB]; exact disj_scr S (by omega) (by omega) (by omega)
  · have := disj_scr (o := o) (l := l) (o' := 0) (l' := workUsed) S (by omega) (by omega) (by simp only [workUsed]; omega)
    simpa using this
  · exact (hstk.sub_right (TreeBase.sub_scr S (by omega))).symm
  · rw [oMsg_eq]; exact disj_scr S (by omega) (by omega) (by omega)

theorem pkW_lanes (hF : FP p) (S : Addr) {sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {k : Nat}
    (hk : k < 4) : ∀ r ∈ pkW p.n S sp, Region.Disjoint ⟨at' S (Layout.laneA k), p.n + 16⟩ r ∧
      Region.Disjoint ⟨at' S (Layout.laneB k), p.n + 16⟩ r := by
  have hn := hF.n32
  intro r hr
  simp only [pkW, Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  simp only [Layout.laneB, Layout.oB, Layout.strideB, laneA_eq]
  rcases hr with (rfl | ⟨j, hj, rfl⟩ | rfl | rfl) | rfl
  · rw [laneB0_eq]
    exact ⟨disj_scr S (by omega) (by omega) (by omega), disj_scr S (by omega) (by omega) (by omega)⟩
  · simp only [Layout.oB, Layout.strideB]
    exact ⟨disj_scr S (by omega) (by omega) (by omega), disj_scr S (by omega) (by omega) (by omega)⟩
  · refine ⟨?_, ?_⟩
    · have := disj_scr (o := 3216 + 128 * k) (l := p.n + 16) (o' := 0) (l' := workUsed) S
        (by simp only [workUsed]; omega) (by omega) (by simp only [workUsed]; omega)
      simpa using this
    · have := disj_scr (o := 3728 + 2208 * k) (l := p.n + 16) (o' := 0) (l' := workUsed) S
        (by simp only [workUsed]; omega) (by omega) (by simp only [workUsed]; omega)
      simpa using this
  · exact ⟨(hstk.sub_right (TreeBase.sub_scr S (by omega))).symm, (hstk.sub_right (TreeBase.sub_scr S (by omega))).symm⟩
  · rw [oMsg_eq]
    exact ⟨disj_scr S (by omega) (by omega) (by omega), disj_scr S (by omega) (by omega) (by omega)⟩

theorem fsaved_nodup : fsaved.Nodup := by decide

theorem pres_split : ∀ r ∈ preserved, r ∈ fsaved ∨ (r ∈ fKR ∧ r ∉ Reg.r0 :: fsaved) := by decide

theorem forsPk_wp (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    (hE : Env p σ.mem S pk a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) σ (FPost p σ S sig pk a (Ix p σ.mem S)) := by
  have hn32 := hF.n32
  have hkn := hF.kn
  have hIa : ∀ i < p.k, Ix p σ.mem S i < 2 ^ p.a := fun i _ => ix_lt _ _ _
  unfold Impl.SlhDsa.PPC64LE.Verify.forsPk
  refine WP.seq (WP.mono (entry_ok hF c hE) fun t₁ ⟨hK₁, h22⟩ => ?_)
  have g₁ : GI p σ S sig pk a (Ix p σ.mem S) (nG p) t₁ :=
    ⟨by simp only [nG]; have := hF.k1; omega, Nat.le_refl _, hK₁, by rw [Nat.sub_self, h22],
      by rw [Nat.sub_self]; exact hF.k1, fun _ _ h => absurd h (by omega)⟩
  refine WP.seq (WP.mono (TreeBase.wpLoop (Q := fun v => FK p σ S sig pk a (Ix p σ.mem S) v ∧
      RT p σ S sig pk a (Ix p σ.mem S) p.k v.mem) (fun m => decide (m ≠ 1)) (· - 1)
    (groups_step hF c hIa T ht) (nG p) g₁) fun t₂ ⟨hK₂, hR₂⟩ => ?_)
  refine WP.seq ?_
  rw [ht]
  have hkB : p.k * p.n + p.n + 32 ≤ Layout.strideB := by simp only [Layout.strideB]; omega
  refine pk_ok hF.sz T f.t4name hkB hF.k1 hK₂.r19
    (by rw [hK₂.r20]; exact c.kp) (by rw [hK₂.wr]; exact c.scr) c.fit hK₂.spLe hK₂.stkS fun t₃ r₃ w₃ sp₃ cs₃ m₃ f₃ => ?_
  have hsv₃ := saved_frame hK₂.saved f₃ (pkW_disj hF S hK₂.stkS (by simp only [workUsed]; omega)
      (by omega) (by omega))
  have hb₃ : t₃.gpr .r19 = S := by rw [cs₃ _ (by decide), hK₂.r19]
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ t₃.wr := by rw [w₃, hK₂.wr]; exact c.scr
  rw [show Impl.SlhDsa.PPC64LE.restoreRegs 2 Impl.SlhDsa.PPC64LE.Verify.fsaved =
    Impl.SlhDsa.PPC64LE.restoreRegsAt 1280 fsaved from rfl, ← List.append_nil (Impl.SlhDsa.PPC64LE.restoreRegsAt _ _)]
  refine restoreRegsAt_ok fsaved_nodup ⟨by decide, by decide⟩ (by rw [hb₃]; exact in_scr' hw₃ (by decide))
    fun s' o' l' v' => WP.block_nil ?_
  rw [hb₃] at l' v'
  have hF₃ : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem t₃.mem :=
    hK₂.frame.trans (by rw [← hK₂.sp]; exact f₃.sub (pkW_changes hF S _))
  have hE₃ : Env p t₃.mem S pk a := env_keep hK₂.env f₃ (fun k hk => pkW_lanes hF S hK₂.stkS hk)
    (pkW_disj hF S hK₂.stkS (o := tabOff) (l := tabLen) (by simp only [workUsed, tabOff]; omega)
      (by simp only [tabOff, tabLen]; omega) (.inr (by simp only [tabOff]; omega))) hn32
  refine ⟨⟨fun r hr => ?_, by rw [o'.sp, sp₃, hK₂.sp], ?_⟩, by rw [o'.mem]; exact hE₃, by rw [o'.mem]; exact hF₃, ?_⟩
  · rcases pres_split r hr with hr' | ⟨hk, hn⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'
      rw [v' i hi, hsv₃ i (by have : i < 9 := hi; omega), svF, ite_eq_left (show i < 9 from hi), fsaved_get i hi]
    · rw [o'.gpr r hn, cs₃ r hr, hK₂.kr r hk]
  · rw [l']
    have := hsv₃ 9 (by decide)
    rw [svF, ite_eq_right (by decide)] at this
    exact this
  · rw [o'.mem, m₃ (hK₂.env.tabAt (o := Layout.oB) (.inr rfl)), hK₂.r20, show Layout.laneB 0 + p.n + 32 = Layout.laneB 0 + p.n + 32 + 0 from rfl,
      bytesAt_flat, show p.n + 16 = p.n + 16 from rfl, bytesAt_cat, hK₂.env.seedB 0 (by decide),
      hK₂.env.adrsB 0 (by decide)]
    refine congrArg ((famOf p).th pk · p.n) ?_
    simp only [List.append_assoc]
    refine congrArg (fun X => pk ++ (a ++ (pkF (σ.gpr .r5).toNat ++ X))) ?_
    exact flatMap_range_congr fun i hi => by rw [Nat.add_zero]; exact hR₂ i hi hi

/-! ## Correctness -/

theorem drop_take_bytes (m : Mem) (b : Addr) {L x y : Nat} (h : x + y ≤ L) :
    ((bytesAt m b L).drop x).take y = bytesAt m (b + BitVec.ofNat 64 x) y := by
  have hl : (((bytesAt m b L).drop x).take y).length = y := by
    simp only [List.length_take, List.length_drop, bytesAt, List.length_map, List.length_range]; omega
  apply List.ext_getElem (by rw [hl]; simp [bytesAt])
  intro i h₁ h₂
  have hi : i < y := by rw [hl] at h₁; exact h₁
  simp only [List.getElem_take, List.getElem_drop, bytesAt, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The indices are the specification's. -/
theorem ix_eq (hF : FP p) (m : Mem) (S : Addr) {i : Nat} (hi : i < p.k) :
    Ix p m S i = (base2b (mdAt p m S) p.a p.k).getD i 0 := by
  have hl : (mdAt p m S).length = (p.k * p.a + 7) / 8 := by rw [mdAt, TreeBase.bytesAt_length, hF.md]
  have hb : i * p.a / 8 < p.mdLen := by
    rw [hF.md]; have := Nat.mul_le_mul_right p.a (show i + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this
    have := hF.a1; omega
  have gd : ∀ j, j < (mdAt p m S).length → ((mdAt p m S).getD j 0).toNat = (m (at' S (Layout.oDigest + j))).toNat :=
    fun j hj => by
      rw [mdAt, TreeBase.getD_bytesAt _ _ (by rw [mdAt, TreeBase.bytesAt_length] at hj; exact hj), TreeBase.at_add]
  refine (X86_64.Fors.index_eq hl hF.a hi (gd _ (by rw [mdAt, TreeBase.bytesAt_length]; exact hb)).symm
    (fun h => (gd _ h).symm) (fun h => (gd _ h).symm) (m _).isLt (m _).isLt).symm

theorem forsPk_correct (hz : Sz p) (hp : X86_64.ForsCT.P6 p) (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code) :
    ∀ s, (forsPkContract p).pre s → ∃ t s', Exec isa (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) s t s' ∧
      abiPreserved s s' ∧ (forsPkContract p).post s s' := by
  have hF := fp_of hz hp
  intro s ⟨R, ⟨pk, a, hE⟩, hkp⟩
  have c : Ctx p s (s.gpr .r3) (s.gpr .r4) := ⟨rfl, rfl, R, hkp⟩
  obtain ⟨t, s', he, q⟩ := forsPk_wp hF c hE T ht
  refine ⟨t, s', he, q.abi, fun pk' a' hE' => ?_⟩
  obtain ⟨e₁, e₂⟩ := TreeBase.env_unique hE hE'
  subst e₁ e₂
  refine ⟨q.env, ?_, q.frame⟩
  have hk32 : p.k * 2 ^ p.a ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.mul_le_mul hF.k hF.pa) (by decide)
  rw [q.msg, forsPkFromSig_eq p (TreeBase.env_a16 hE) hkp hk32,
    ← hz.fok.tw.T _ _ _ hE.pk_len (VG.Proof.SlhDsa.adrsOf_length (TreeBase.env_a16 hE) _ _ _ _)]
  simp only [adrsOf, pkF, List.append_assoc]
  refine congrArg (fun X => (famOf p).th pk (pk ++ (a ++ (toByte 4 4 ++ (toByte (s.gpr .r5).toNat 4 ++
    (toByte 0 4 ++ (toByte 0 4 ++ X)))))) p.n) (flatMap_range_congr fun i hi => ?_)
  have hsl := forsSig_le hi (Nat.le_refl p.a)
  have hfl : p.forsSigLen = p.k * (p.a + 1) * p.n := by rw [forsSigLen_eq, Nat.mul_comm, Nat.mul_assoc]
  simp only [rootZ]
  have e1 : p.n * (i * (p.a + 1) + 1) = p.n * (i * (p.a + 1)) + p.n := Nat.mul_succ _ _
  rw [ix_eq hF _ _ hi, chunk, drop_take_bytes _ _ (by rw [e1, Nat.mul_comm p.a p.n]; omega),
    drop_take_bytes _ _ (by omega), sigOff, e1]
  simp only [adrsOf, List.append_assoc]

end VG.Proof.SlhDsa.PPC64LE.ForsPk
