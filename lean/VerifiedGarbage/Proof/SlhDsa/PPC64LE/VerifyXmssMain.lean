module

-- separate module: the whole function's correctness, which the constant-time proof does not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssPk
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssPerm
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsMain
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `xmssPk`

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssMain.lean`). The whole
function from `xmssPkContract`'s precondition: the prologue and the digits
(`entry_ok`), the table of the chains in the order of their digits
(`permTable_ok`), the chains (`chains_ok`), the WOTS⁺ public key (`wotsPk_ok`),
the path (`path_ok`), and the root to `oMsg` (`xmssPk_wp`), which is
`xmssPkFromSig` (`xmssPkFromSig_eq`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa (adrsOf)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame regions_scr)
open VG.Proof.SlhDsa.PPC64LE.ForsPk (wo_li wo_mov copyW drop_take_bytes)

variable {p : Params}

theorem take_bytes (m : Mem) (b : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m b L).take k = bytesAt m b k := by
  have := drop_take_bytes m b (L := L) (x := 0) (y := k) (by omega)
  rwa [List.drop_zero, BitVec.add_zero] at this

/-- The WOTS⁺ public key the code computes is the specification's. -/
theorem node0_eq (hz : Sz p) {σ : State} {sig : Addr} {pk a M : List Byte} (ha : a.length = 16)
    (hpk : pk.length = p.n) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) :
    (famOf p).th pk (pk ++ adrsOf a 1 (σ.gpr .r4).toNat 0 0 ++
        (List.range p.len).flatMap (chainEnd p σ sig pk a (wotsDigits p M))) p.n =
      wotsPkFromSig p ((bytesAt σ.mem sig p.xmssSigLen).take (p.len * p.n)) M pk
        (adrsOf a 0 (σ.gpr .r4).toNat 0 0) := by
  have hsl : p.len * p.n ≤ p.xmssSigLen := by rw [xmssSigLen_eq']; omega
  rw [wotsPkFromSig_eq p ha hidx, take_bytes _ _ hsl]
  rw [← hz.fok.tw.T _ _ _ hpk (VG.Proof.SlhDsa.adrsOf_length ha _ _ _ _)]
  refine congrArg (fun x => (famOf p).th pk (pk ++ adrsOf a 1 (σ.gpr .r4).toNat 0 0 ++ x) p.n) ?_
  refine flatMap_range_congr fun c hc => ?_
  have hw : p.w - 1 = 15 := by simp only [Params.w, hz.lgw]
  have hcn : p.n * c + p.n ≤ p.len * p.n := by
    rw [Nat.mul_comm p.n c, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  simp only [chainEnd, Xc, chunk, hw]
  rw [drop_take_bytes _ _ hcn, Nat.mul_comm p.n c]

theorem xpres_split : ∀ r ∈ preserved, r ∈ xsaved ∨ (r ∈ xKR ∧ r ∉ Reg.r0 :: xsaved) := by decide

theorem xsaved_nodup : xsaved.Nodup := by decide

/-- `xmssPk`, from its precondition: its postcondition and the calling convention. -/
theorem xmssPk_wp (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code)
    (ht1 : f.t1 = T.t1)
    (hh1 : 1 ≤ p.hp) (hh : p.hp ≤ 9) {s : State} (hpre : (xmssPkContract p).pre s) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) s fun s' =>
      abiPreserved s s' ∧ (xmssPkContract p).post s s' := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eA : Layout.laneA 0 = 3216 := rfl
  have eM : Layout.oMsg = 1984 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  obtain ⟨hR, ⟨pk, a, hE⟩, hidx, h6⟩ := hpre
  generalize hS : s.gpr .r3 = S at hR hE
  have hidx32 : (s.gpr .r4).toNat < 2 ^ 32 :=
    Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) (by omega))
  have ha := TreeBase.env_a16 hE
  have hwS := regions_scr hR
  obtain ⟨M, eM'⟩ : ∃ M, bytesAt s.mem (at' S Layout.oMsg) p.n = M := ⟨_, rfl⟩
  have hD : ∀ i < p.len, (wotsDigits p M).getD i 0 < 16 := fun i _ => by
    have := wotsDigits_getD_lt (p := p) M i
    simp only [Params.w, hz.lgw] at this; exact this
  unfold Impl.SlhDsa.PPC64LE.Verify.xmssPk
  simp only [Impl.SlhDsa.PPC64LE.Shake.layout, Layout.msgOff]
  refine WP.seq (WP.mono (entry_ok hz hS hR hE) fun u ⟨hu, h22⟩ => ?_)
  rw [eM'] at hu
  refine WP.seq (permTable_ok hz hR hu h22 hD fun u' hu' h22' => ?_)
  refine WP.seq (WP.mono (chains_ok hz T ht hR hidx32 ha hD hu' h22') fun u₁ ⟨X₁, hE₁⟩ => ?_)
  refine WP.seq (WP.mono (wotsPk_ok hz T ht1 hR hidx32 X₁ hE₁) fun u₂ ⟨X₂, hW⟩ => ?_)
  refine WP.seq (wo_li (by decide) fun u₃ o₃ e₃ => wo_mov (by decide) fun u₄ o₄ e₄ => WP.block_nil ?_)
  have O4 : Only [.r25, .r26] u₂ u₄ := (o₃.vcat o₄).mono (by decide)
  have P₀ : PI p s S (s.gpr .r5) pk a (wotsDigits p M) ((famOf p).th pk (pk ++ adrsOf a 1 (s.gpr .r4).toNat 0 0 ++
      (List.range p.len).flatMap (chainEnd p s (s.gpr .r5) pk a (wotsDigits p M))) p.n) 0 u₄ :=
    ⟨XK.regs hz X₂ (by decide) O4.keep O4.mem, by rw [o₄.vg .r25, e₃],
      by rw [e₄, o₃.vg .r20, X₂.r20, Nat.pow_zero, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      by rw [O4.mem, hW, path]⟩
  refine WP.seq (WP.mono (path_ok hz T ht1 hR hidx32 hh1 hh h6 P₀) fun w hw => ?_)
  have hw' : (⟨S, 65536⟩ : Region) ∈ w.wr := by rw [hw.xk.wr]; exact hwS
  refine copyW (t := .r19) (sr := .r19) (d₂ := Layout.oMsg) (d₁ := Layout.laneA 0 + (p.n + 32)) (w := p.n / 8)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by rw [eA]; omega) (by decide)
    (by rw [hw.xk.r19, h8n]; exact in_scr' hw' (by rw [eA]; omega))
    (by rw [hw.xk.r19, h8n]; exact in_scr hw' (by rw [eM]; omega))
    (by rw [hw.xk.r19, h8n]; exact Offset.disjoint S (by rw [eA, eM]; omega) (by rw [eM]; omega) (by rw [eA]; omega))
    (by rw [eA]; omega) (by rw [eM]; omega) fun w₁ k₁ f₁ c₁ => ?_
  rw [hw.xk.r19, h8n] at f₁ c₁
  have X₅ : XK p s S (s.gpr .r5) pk a (wotsDigits p M) w₁ := XK.step hz hw.xk (by decide) k₁ f₁ (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, _, rfl, .inr (.inl ⟨Nat.le_refl _, by omega⟩)⟩)
  have hb₅ : w₁.gpr .r19 = S := X₅.r19
  have hw₅ : (⟨S, 65536⟩ : Region) ∈ w₁.wr := by rw [X₅.wr, ← hw.xk.wr]; exact hw'
  rw [show Impl.SlhDsa.PPC64LE.restoreRegs 1 Impl.SlhDsa.PPC64LE.Verify.xsaved =
    Impl.SlhDsa.PPC64LE.restoreRegsAt 1152 xsaved from rfl, ← List.append_nil (Impl.SlhDsa.PPC64LE.restoreRegsAt _ _)]
  refine restoreRegsAt_ok xsaved_nodup ⟨by decide, by decide⟩ (by rw [hb₅]; exact in_scr' hw₅ (by decide))
    fun t' o' l' v' => WP.block_nil ?_
  rw [hb₅] at l' v'
  refine ⟨⟨fun r hr => ?_, by rw [o'.sp, X₅.sp], ?_⟩, fun pk' a' hE' => ?_⟩
  · rcases xpres_split r hr with hr' | ⟨hk, hn⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'
      rw [v' i hi, X₅.saved i (by have : i < 9 := hi; omega), svX, ite_eq_left (show i < 9 from hi), xsaved_get i hi]
    · rw [o'.gpr r hn, X₅.kept r hk]
  · rw [l']
    have := X₅.saved 9 (by decide)
    rw [svX, ite_eq_right (by decide)] at this
    exact this
  simp only [hS] at hE' ⊢
  obtain ⟨rfl, rfl⟩ := TreeBase.env_unique hE hE'
  refine ⟨by rw [o'.mem]; exact X₅.env, ?_, by rw [o'.mem]; exact X₅.frame⟩
  rw [o'.mem, c₁, show Layout.laneA 0 + (p.n + 32) = Layout.laneA 0 + p.n + 32 by omega, hw.node, eM',
    xmssPkFromSig_eq p ha hidx32, node0_eq hz ha (TreeBase.env_pk hE) hidx32]

end VG.Proof.SlhDsa.PPC64LE.XmssPk
