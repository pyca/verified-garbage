module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2Pro
public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGen
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase

/-!
# SLH-DSA (SHA2) on x86-64: key generation, correctness

`Sha2.keyGen` from `kgK`'s precondition (`keyGen_wp`): its prologue
(`KeyGenSha2.front_ok`, `mid_ok`), the call of the compression function
that leaves the hash value after `PK.seed`'s block in `work`
(`midCall_ok`), the lanes' addresses and `xmssTree`'s arguments, which make
`KeyGen.KPro` hold (`tree_ok`), and from there SHAKE's proof
(`KeyGen.kg_after`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.KeyGenSha2

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout savedRegs copyWords)
open VG.Impl.SlhDsa.X86_64.Shake (oKgSave treeLanes)
open VG.Impl.SlhDsa.X86_64.Sha2 (oMid oBlk oCScr midPrep kgPro kgTree)
open VG.Proof.Sha3.X86_64 (Upd wp_mov wp_addi wp_mov32i ea_at)
open VG.Proof.SlhDsa.X86_64.Levels (in_scr disj_scr)
open VG.Proof.SlhDsa.X86_64.KeyGen (KPro KG kgK lanesR lane)
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk)

/-- `kgTree` with its call in place. -/
theorem treeFlat_ok {p : Params} (hf2 : p.family = .sha2) (hn : p.n = 16) (hd : p.d - 1 < 2 ^ 31) {σ : State}
    {S X : Addr} (hwσ : (⟨S, 2 ^ 16⟩ : Region) ∈ σ.wr) {u : State} (hk : KMid p σ S X u)
    (hmid : MidTable (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n) u.mem S) :
    WP isa (.block (kgTree p).straight) u (KPro p σ S X) := by
  have hw : (⟨S, 2 ^ 16⟩ : Region) ∈ u.wr := by rw [hk.wr]; exact hwσ
  have eA : Layout.oA = 3296 := rfl
  have eT : Layout.oSigTmp = 31648 := rfl
  have eK : Layout.oKeys = 3168 := rfl
  have e2 : oKgSave = 34080 := rfl
  simp only [kgTree, Impl.SlhDsa.X86_64.Shake.treeCall, Code.straight, List.cons_append, List.nil_append]
  refine wp_mov32i fun t₈ u₈ => wp_mov32i fun t₉ u₉ => ?_
  have hb₉ : t₉.gpr .rbx = S := by rw [u₉.other _ (by decide), u₈.other _ (by decide), hk.bx]
  have hw₉ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₉.wr := by rw [u₉.wr, u₈.wr]; exact hw
  have h10 : (t₉.gpr .r10).toNat = p.d - 1 := by
    rw [u₉.other _ (by decide), u₈.gpr]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h9 : t₉.gpr .r9 = 0 := by rw [u₉.gpr]; rfl
  have hm₉ : t₉.mem = u.mem := by rw [u₉.mem, u₈.mem]
  refine WP.block_append (KeyGen.tree_ok (by omega) (by omega) hb₉ hw₉ h10 h9 fun t₁₀ v hgv hv hm₁₀ hr₁₀ hw₁₀ => ?_)
  obtain ⟨g₁₀, rd₁₀, w₁₀, ad₁₀, sd₁₀, f₁₀⟩ := hv
  have hbv : v.gpr .rbx = S := by rw [hgv _ (by decide) (by decide), hb₉]
  refine wp_mov fun v₁ e₁ => wp_mov32i fun v₂ e₂ => wp_mov fun v₃ e₃ => wp_addi fun v₄ e₄ => WP.block_nil ?_
  have hmv : v₄.mem = v.mem := by rw [e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have gv : ∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → v₄.gpr g = v.gpr g := fun g h₁ h₂ h₃ => by
    rw [e₄.other _ h₃, e₃.other _ h₃, e₂.other _ h₂, e₁.other _ h₁]
  have gu : ∀ g, g ≠ .rax → g ≠ .r11 → g ≠ .r10 → g ≠ .r9 → v.gpr g = u.gpr g := fun g a b c d => by
    rw [hgv _ a b, u₉.other _ d, u₈.other _ c]
  have hfr : Frame [lanesR S] u.mem v.mem := by rw [← hm₉, ← hm₁₀]; exact f₁₀
  have hkd : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → (o + l ≤ Layout.oA ∨ 12640 ≤ o) →
      ∀ r ∈ [lanesR S], Region.Disjoint ⟨at' S o, l⟩ r := fun {o l} h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S (by omega) h₁ (by omega)
  refine ⟨by rw [gv _ (by decide) (by decide) (by decide), hbv], by
      rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), e₁.gpr, hbv], by
      rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr]; rfl, ?_,
    by rw [gv _ (by decide) (by decide) (by decide), gu _ (by decide) (by decide) (by decide) (by decide), hk.r12],
    by rw [gv _ (by decide) (by decide) (by decide), gu _ (by decide) (by decide) (by decide) (by decide), hk.r13],
    by rw [gv _ (by decide) (by decide) (by decide), gu _ (by decide) (by decide) (by decide) (by decide), hk.sp],
    fun r hr => by
      rcases hr with rfl | rfl | rfl <;>
      (rw [gv _ (by decide) (by decide) (by decide), gu _ (by decide) (by decide) (by decide) (by decide)];
       exact hk.keep _ (by simp)),
    by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd, rd₁₀, hr₁₀, u₉.rd, u₈.rd, hk.rd],
    by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr, w₁₀, hw₁₀, u₉.wr, u₈.wr, hk.wr], fun i hi => ?_, fun c hc => ?_, ?_, ?_⟩
  · rw [e₄.gpr, e₃.gpr, e₂.other _ (by decide), e₁.other _ (by decide), hbv, Levels.sx_ofNat (by omega)]
  · rw [hmv, Thash4Avx.readW_frame hfr (hkd (by omega) (.inr (by omega)))]; exact hk.saved i hi
  · rw [hmv, bytesAt_frame hfr (hkd (by omega) (.inl (by rw [hn]; omega))) (by omega)]; exact hk.keys c hc
  · refine ⟨?_, fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_⟩
    · rw [famOf_sha2 hf2, hmv]
      exact sha2Fam.tab_frame hmid hfr fun q h₁ h₂ r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (by omega) (by omega) (by omega)
    · show bytesAt v₄.mem (at' S (lane k 0)) p.n = _
      rw [hmv, sd₁₀ k hk' 0 (by decide), hm₁₀, hm₉]; exact hk.seeds k hk' 0 (by decide)
    · show bytesAt v₄.mem (at' S (lane k 1)) p.n = _
      rw [hmv, sd₁₀ k hk' 1 (by decide), hm₁₀, hm₉]; exact hk.seeds k hk' 1 (by decide)
    · rw [hmv]; exact ad₁₀ k hk' 0 (by decide) (by omega)
    · rw [hmv]; exact ad₁₀ k hk' 1 (by decide) (by omega)
  · rw [hmv]
    exact hk.frame.trans (hfr.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Levels.sub_scr S (by omega)⟩)

/-- `kgTree`: the lanes' addresses and `xmssTree`'s arguments, after which
`KeyGen.KPro` holds. -/
theorem tree_ok {p : Params} (hf2 : p.family = .sha2) (hn : p.n = 16) (hd : p.d - 1 < 2 ^ 31) {σ : State}
    {S X : Addr} (hwσ : (⟨S, 2 ^ 16⟩ : Region) ∈ σ.wr) (hc : Clear (hole (σ.gpr .rsp)) σ) {u : State} (hk : KMid p σ S X u)
    (hmid : MidTable (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n) u.mem S) :
    WP isa (kgTree p) u (KPro p σ S X) := by
  refine WP.mono (WP.of_straight rfl (Setup.kgTree_inl p) (s := u) ?_ (treeFlat_ok hf2 hn hd hwσ hk hmid))
    fun _ ⟨_, hv, u', e, _, h⟩ => ?_
  · rw [hk.sp]; intro r hr; rw [hk.rd, hk.wr] at hr; exact hc r hr
  · rw [e, hk.sp]; exact h.patch (by omega) (hc _ (List.mem_append_right _ hwσ)).symm hv u'

theorem kgPro_nm (p : Params) : (kgPro p).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp [Code.allInstrs_eq, instrs, kgPro, Impl.SlhDsa.X86_64.Shake.seedCall, Impl.SlhDsa.X86_64.Sha2.midCall, midPrep, Impl.SlhDsa.X86_64.Shake.kgSave,
    Impl.SlhDsa.X86_64.Shake.seedLanes, copyWords, List.all_flatMap, List.all_map, loadsMxcsr]

theorem kgTree_nm (p : Params) : (kgTree p).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp [Code.allInstrs_eq, instrs, kgTree, Impl.SlhDsa.X86_64.Shake.treeCall, Impl.SlhDsa.X86_64.Shake.treeLanes, Impl.SlhDsa.X86_64.setField,
    Impl.SlhDsa.X86_64.setFieldR, List.all_flatMap, loadsMxcsr]

/-- `KMid` through the call of the compression function. -/
theorem KMid.of_call {p : Params} (hn : p.n = 16) {so : Nat} (hso : so ≤ 560) {σ : State} {S X : Addr} {u u' : State}
    (hk : KMid p σ S X u) (hr : u'.rd = u.rd) (hw : u'.wr = u.wr) (hcs : ∀ r ∈ calleeSaved, u'.gpr r = u.gpr r)
    (hf : Frame [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩, below (u.gpr .rsp) 8] u.mem u'.mem)
    (dS : (below (σ.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩) : KMid p σ S X u' := by
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have eK : Layout.oKeys = 3168 := rfl
  have e2 : oKgSave = 34080 := rfl
  have eA : Layout.oA = 3296 := rfl
  have hd : ∀ {a l : Nat}, (a + l ≤ 1600 ∨ (1632 ≤ a ∧ a + l ≤ 30624) ∨ 31184 ≤ a) → a + l ≤ 2 ^ 16 →
      ∀ r ∈ [(⟨at' S oMid, 32⟩ : Region), ⟨at' S oCScr, so⟩, below (u.gpr .rsp) 8],
        Region.Disjoint ⟨at' S a, l⟩ r := fun {a l} h h' r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Offset.disjoint S (by omega) (by omega) (by omega)
    · exact Offset.disjoint S (by omega) (by omega) (by omega)
    · rw [hk.sp]; exact (dS.sub_right (Levels.sub_scr S h')).symm
  refine ⟨by rw [hcs _ (by decide), hk.bx], by rw [hcs _ (by decide), hk.r12], by rw [hcs _ (by decide), hk.r13],
    by rw [hcs _ (by decide), hk.sp],
    fun r h => by rcases h with rfl | rfl | rfl <;> (rw [hcs _ (by decide)]; exact hk.keep _ (by simp)),
    by rw [hr, hk.rd], by rw [hw, hk.wr], fun i hi => ?_, fun c hc => ?_, fun k hk' b hb => ?_, ?_⟩
  · rw [Thash4Avx.readW_frame hf (hd (by omega) (by omega))]; exact hk.saved i hi
  · rw [bytesAt_frame hf (hd (by rw [hn]; omega) (by rw [hn]; omega)) (by omega)]; exact hk.keys c hc
  · have := KeyGen.lane_lt (k := k) (b := b) hk'
    rw [bytesAt_frame hf (hd (by rw [hn]; omega) (by rw [hn]; omega)) (by omega)]; exact hk.seeds k hk' b hb
  · rw [hk.sp] at hf
    exact hk.frame.trans (hf.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., Levels.sub_scr S (by omega)⟩
      · exact ⟨_, List.mem_cons_self .., Levels.sub_scr S (by omega)⟩
      · exact ⟨_, by simp, fun _ h => h⟩)

/-- After the prologue: the keys and seeds, and the arguments of the compression function. -/
abbrev ProPost (p : Params) (σ : State) (S X : Addr) (u : State) : Prop :=
  KMid p σ S X u ∧ u.gpr .rdi = at' S oMid ∧ u.gpr .rsi = at' S oBlk ∧ u.gpr .rdx = 1 ∧ u.gpr .rcx = at' S oCScr ∧
    Thash4Sha2.Cont u.mem (at' S oMid) h0Byte 32 ∧
    Thash4Sha2.Cont u.mem (at' S oBlk) (blkByte (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n)) 64

/-- The prologue, from `kgK`'s precondition. -/
theorem pro1_ok {p : Params} (hn : p.n = 16) (hz : Wots4.Sz p) {stack : Nat} (h8 : 8 ≤ stack) (h63 : stack < 2 ^ 63) {σ : State} (hK : KG p stack σ)
    {S X : Addr} (hS : σ.gpr .rcx = S) (hX : σ.gpr .rdi = X) :
    WP isa (kgPro p) σ (ProPost p σ S X) := by
  have hw : (⟨S, 2 ^ 16⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp [scratchLen]
  have hr : (⟨X, 3 * p.n⟩ : Region) ∈ σ.rd := by rw [hK.rd, hX]; simp
  have hdis : Region.Disjoint ⟨X, 3 * p.n⟩ ⟨S, 2 ^ 16⟩ := by rw [← hX, ← hS]; exact hK.d_seed_scr
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have hc := hK.clear h8 h63
  have dS8 : (below (σ.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩ := (hc _ (List.mem_append_right _ hw)).symm
  refine WP.mono (WP.of_straight (Q := ProPost p σ S X) rfl (Setup.kgPro_inl p) hc ?_) fun _ ⟨_, hv, u, e, _, a, b, c, d, f, g, h⟩ =>
    e ▸ ⟨a.patch (by omega) dS8 hv u, b, c, d, f, cont_patch dS8 (by omega) g hv u, cont_patch dS8 (by omega) h hv u⟩
  simp only [kgPro, Impl.SlhDsa.X86_64.Shake.seedCall, Impl.SlhDsa.X86_64.Sha2.midCall, Code.straight]
  rw [← List.append_assoc]
  exact WP.block_append (WP.mono (front_ok hz.n32 hz.n8 hS hX hw hr (by rw [← hX]; exact hK.f_seed) hdis)
    fun t ht => WP.mono (mid_ok hn hw ht.1) fun _ hu => ⟨hu.1, hu.2.2⟩)

/-- `Sha2.keyGen` from `kgK`'s precondition: its postcondition and the calling convention. -/
theorem keyGen_wp {p : Params} (hf2 : p.family = .sha2) (hn : p.n = 16) (hz : Wots4.Sz p) (hh : XmssTree.Hps p.hp)
    (hd : p.d - 1 < 2 ^ 31) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.X86_64.Sha2.Fns} (ht : f.t4 = T.code) (W : Wots4.WotsFn p T f.wots)
    {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
    (hcm : f.cCode.allInstrs (fun i => !loadsMxcsr i) = true) {stack : Nat}
    (hst : T.stack + 32 ≤ stack) (hs63 : stack < 2 ^ 63) {σ : State} (hK : KG p stack σ) :
    WP isa (Impl.SlhDsa.X86_64.Sha2.keyGen p f) σ fun s' => abiPreserved σ s' ∧ (kgK p stack).post σ s' := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .rcx = S := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, σ.gpr .rdi = X := ⟨_, rfl⟩
  have hw : (⟨S, 2 ^ 16⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp [scratchLen]
  have hr : (⟨X, 3 * p.n⟩ : Region) ∈ σ.rd := by rw [hK.rd, hX]; simp
  have hdis : Region.Disjoint ⟨X, 3 * p.n⟩ ⟨S, 2 ^ 16⟩ := by rw [← hX, ← hS]; exact hK.d_seed_scr
  have dS : (below (σ.gpr .rsp) stack).Disjoint ⟨S, 2 ^ 16⟩ := by rw [← hS]; exact hK.stk_scr
  have dS8 : (below (σ.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩ := dS.sub_left (below_sub (by omega) (by omega))
  have hpkl : (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n).length = 16 := by simp [bytesAt, hn]
  have h1 := pro1_ok hn hz (by omega) hs63 hK hS hX
  unfold Impl.SlhDsa.X86_64.Sha2.keyGen
  refine WP.seq (WP.mono_mx (kgPro_nm p) h1 fun u ⟨hk, hdi, hsi, hdx, hcx, c0, cb⟩ hmu => ?_)
  refine WP.seq (WP.mono_mx (c := .call f.cName f.cCode) hcm (midCall_ok hso hc (by rw [hk.wr]; exact hw) (by rw [hk.sp]; exact dS8)
    hdi hsi hdx hcx hpkl c0 cb fun u' r' w' cs' f' mt' => (⟨r', w', cs', f', mt'⟩ :
      u'.rd = u.rd ∧ u'.wr = u.wr ∧ (∀ r ∈ calleeSaved, u'.gpr r = u.gpr r) ∧
        Frame [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩, below (u.gpr .rsp) 8] u.mem u'.mem ∧
        MidTable (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n) u'.mem S))
    fun u' ⟨r', w', cs', f', mt'⟩ hmu' => ?_)
  have hk' := KMid.of_call hn hso hk r' w' cs' f' dS8
  refine WP.seq (WP.mono_mx (kgTree_nm p) (tree_ok hf2 hn hd hw (hK.clear (by omega) hs63) hk' mt') fun u'' hpro hmu'' => ?_)
  exact KeyGen.kg_after hz hh T ht W hst hs63 hK hS hX hpro (by rw [hmu'', hmu', hmu])

end VG.Proof.SlhDsa.X86_64.KeyGenSha2
