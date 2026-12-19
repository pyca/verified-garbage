module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopIdx
public import VerifiedGarbage.Proof.SlhDsa.Internal
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopIdx
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: the calls of forsPk and xmssPk and the layers' loop, whose blocks' taint checks the kernel evaluates for each parameter set; apart so that editing the top level does not re-check them

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `verify`: FORS and the hypertree

From the digest (`TC`): the indices and every lane's address for layer 0
(`d1_piece`), the call of `forsPk` (`fors_piece`), the layers, each a call of
`xmssPk` and the next indices (`layer_piece`, `loop_piece`), and the
comparison of the last root with `PK.root` (`cmp_piece`). The values are
the specification's, as `VerifyTopSpec.lean` writes the hypertree
(`htFold`), from the inputs of the entry state (`node0`, `htAt`, `vOk`); two
runs with the same public data compute the same ones (`VPub.vals`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyTop

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 frameR)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86.XmssT (eLA eLB eVar)
open VG.Proof.SlhDsa.X86_64.VerifyTop (htFold htStep htFold_succ)

/-! ## The values -/

section
variable (p : Params) (s₀ : State)

def sigFors : List Byte := ((sigB s₀).drop p.n).take p.forsSigLen
def sigHt : List Byte := (sigB s₀).drop (p.n + p.forsSigLen)
def mdOf : List Byte := (splitDigest p (digOf p s₀)).1
/-- FORS's public key. -/
def node0 : List Byte :=
  forsPkFromSig p (sigFors p s₀) (mdOf p s₀) (seedB p s₀) (forsAdrs (layerTree 0 (tOf p s₀)) (lOf p s₀))
/-- The root, tree address and leaf index after `j` layers. -/
def htAt (j : Nat) : List Byte × Nat × Nat :=
  htFold p (node0 p s₀) (sigHt p s₀) (seedB p s₀) (tOf p s₀) (lOf p s₀) j
/-- Whether the signature is valid, as the code computes it. -/
def vOk : Bool := (htAt p s₀ p.d).1 == rootB p s₀

end

/-- Two runs with the same public data compute the same values. -/
theorem VPub.vals {p : Params} {s₀ s₀' : State} (h₀ : BPre p s₀) (h₀' : BPre p s₀') (hq : VPub p s₀ s₀') :
    digOf p s₀ = digOf p s₀' ∧ seedB p s₀ = seedB p s₀' ∧ rootB p s₀ = rootB p s₀' ∧ sigB s₀ = sigB s₀' := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hq.inputs
  have es : seedB p s₀ = seedB p s₀' := by rw [← chunk0, ← chunk0, e₁]
  have er : rootB p s₀ = rootB p s₀' := by rw [← chunk1, ← chunk1, e₁]
  have hn := h₀.1.ps.sigLe
  have rb : ∀ {t : State}, BPre p t → rB p t = (sigB t).take p.n := fun {t} h => by
    rw [rB, sigB, bytesAt_take' _ _ (by rw [h.2.2]; exact h.1.ps.sigLe)]
  refine ⟨?_, es, er, e₄⟩
  simp only [digOf, rb h₀, rb h₀', e₄, es, er, e₂, e₃, hdrB, hq.args 4 (by decide)]

theorem VPub.tlEq {p : Params} {s₀ s₀' : State} (h₀ : BPre p s₀) (h₀' : BPre p s₀') (hq : VPub p s₀ s₀') :
    tOf p s₀ = tOf p s₀' ∧ lOf p s₀ = lOf p s₀' := by
  unfold tOf lOf; rw [(hq.vals h₀ h₀').1]; exact ⟨rfl, rfl⟩

theorem VPub.htEq {p : Params} {s₀ s₀' : State} (h₀ : BPre p s₀) (h₀' : BPre p s₀') (hq : VPub p s₀ s₀') (j : Nat) :
    htAt p s₀ j = htAt p s₀' j := by
  obtain ⟨e₁, e₂, -, e₄⟩ := hq.vals h₀ h₀'
  simp only [htAt, node0, sigFors, sigHt, mdOf, tOf, lOf, e₁, e₂, e₄]

theorem VPub.vOkEq {p : Params} {s₀ s₀' : State} (h₀ : BPre p s₀) (h₀' : BPre p s₀') (hq : VPub p s₀ s₀') :
    vOk p s₀ = vOk p s₀' := by
  simp only [vOk, hq.htEq h₀ h₀', (hq.vals h₀ h₀').2.2.1]

/-! ## The calls of `forsPk` and `xmssPk` -/

section Call
variable {p : Params} {s₀ : State}

theorem disj0 (r : Region) (a : Addr) : r.Disjoint ⟨a, 0⟩ := fun _ _ h => by
  simp only [Region.Contains] at h; omega
theorem disj0' (r : Region) (a : Addr) : Region.Disjoint ⟨a, 0⟩ r := fun _ h => by
  simp only [Region.Contains] at h; omega

theorem subT {a b c : Region} (h₁ : Region.Sub a b) (h₂ : Region.Sub b c) : Region.Sub a c :=
  fun x h => h₂ x (h₁ x h)

theorem one {P : Region → Prop} {x : Region} (h : P x) : ∀ r ∈ [x], P r := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr; exact h

/-- The `L` bytes of the signature at `off`. -/
abbrev sigP (s₀ : State) (off : Nat) : Addr := at' ((arg s₀ 5).setWidth 64) off

/-- What a call reads: its two arguments, and `L` bytes of the signature at `off`. -/
abbrev rdC (s₀ : State) (off L : Nat) : List Region :=
  [⟨(E1 s₀ - BitVec.ofNat 32 8).setWidth 64, 8⟩, ⟨sigP s₀ off, L⟩]
/-- What it may write: `scratch`. -/
abbrev wrC (s₀ : State) : List Region := [⟨SA s₀, scratchLen⟩, ⟨SA s₀, 0⟩]

theorem eSR (s₀ : State) : (⟨SA s₀, scratchLen⟩ : Region) = scR s₀ := rfl

/-- The callee's entry state, from the caller's. -/
structure CF (s₀ s c : State) : Prop where
  ebx : c.gpr .ebx = arg s₀ 7
  esp : c.gpr .esp = E1 s₀ - BitVec.ofNat 32 12
  a0 : arg c 0 = s.gpr .eax
  a1 : arg c 1 = s.gpr .ecx
  aa : argAddr c 0 = (E1 s₀ - BitVec.ofNat 32 8).setWidth 64
  mem : Frame [below (E1 s₀) 12] s.mem c.mem

theorem cf_of (he : Ent p s₀) {s : State} (hk : KC p s₀ s) (R W : List Region) :
    CF s₀ s ((pushed [.ecx, .eax] s).callEntry.withRegions R W) := by
  have hfit : 4 * [Reg.ecx, .eax].length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hk.ctx.espNat he]; have := he.sp; have := vstk_ge p; simp only [List.length_cons, List.length_nil]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [State.withRegions_gpr, callEntry_gpr' _ _ (by decide), hk.bx]
  · rw [State.withRegions_gpr, callEntry_esp', hk.ctx.sp]; rfl
  · rw [arg_withRegions, callEntry_arg hfit (by decide) (i := 0) (by decide)]; rfl
  · rw [arg_withRegions, callEntry_arg hfit (by decide) (i := 1) (by decide)]; rfl
  · rw [argAddr_withRegions, callEntry_argAddr0, hk.ctx.sp]; rfl
  · have := callEntry_frame hfit (by decide : Reg.esp ∉ [Reg.ecx, .eax])
    rw [hk.ctx.sp] at this
    exact this

theorem bsubE (he : Ent p s₀) {a n : Nat} (ha : a + 16 ≤ vstk p) (hn : n ≤ a) :
    Region.Sub ⟨(E1 s₀ - BitVec.ofNat 32 a).setWidth 64, n⟩ (cStk p s₀) :=
  XmssT.bsub (b := vstk p - 16) (by omega) (by rw [E1_nat he]; have := he.sp; have := vstk_ge p; omega) (by omega)

theorem e76 (p : Params) (s₀ : State) :
    E1 s₀ - BitVec.ofNat 32 12 - BitVec.ofNat 32 (vstk p - 28) = E1 s₀ - BitVec.ofNat 32 (vstk p - 16) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat, show 12 + (vstk p - 28) = vstk p - 16 by have := vstk_ge p; omega]

theorem stkC (he : Ent p s₀) : Region.Sub (below (E1 s₀ - BitVec.ofNat 32 12) (vstk p - 28)) (cStk p s₀) := by
  show Region.Sub ⟨(E1 s₀ - BitVec.ofNat 32 12 - BitVec.ofNat 32 (vstk p - 28)).setWidth 64, vstk p - 28⟩ _
  have := vstk_ge p
  rw [e76]; exact bsubE he (by omega) (by omega)

theorem sigSub (he : BPre p s₀) {off L : Nat} (hoff : off + L ≤ p.sigLen) :
    Region.Sub ⟨sigP s₀ off, L⟩ (sigRg s₀) :=
  Offset.sub_base _ (by rw [he.2.2]; exact hoff)

/-- The signature's part, as the callee's first argument. -/
theorem a0_eq (he : BPre p s₀) {off : Nat} (hoff : off < p.sigLen) :
    (arg s₀ 5 + BitVec.ofNat 32 off).setWidth 64 = sigP s₀ off :=
  Proof.MlKem.X86.ea_off (by have := he.1.pre.nSig; rw [he.2.2] at this; omega)

theorem cregions (he : BPre p s₀) {s c : State} (cf : CF s₀ s c) {stk : Nat} (hstk : stk + 28 ≤ vstk p) {off L : Nat}
    (hL : 0 < L) (hoff : off + L ≤ p.sigLen) (heax : s.gpr .eax = arg s₀ 5 + BitVec.ofNat 32 off)
    (hrd : c.rd = rdC s₀ off L) (hwr : c.wr = wrC s₀) :
    Regions 2 stk c [⟨(arg c 0).setWidth 64, L⟩] ⟨scrA c, 0⟩ := by
  have hE := he.1
  have hsp := hE.sp
  have e1 := E1_nat hE (s₀ := s₀)
  have eS : scrA c = SA s₀ := by show (c.gpr .ebx).setWidth 64 = _; rw [cf.ebx]
  have eO : (arg c 0).setWidth 64 = sigP s₀ off := by rw [cf.a0, heax]; exact a0_eq he (by omega)
  have eA : argsR c 2 = ⟨(E1 s₀ - BitVec.ofNat 32 8).setWidth 64, 8⟩ := by
    show (⟨argAddr c 0, 4 * 2⟩ : Region) = _; rw [cf.aa]
  have eR : retR c = ⟨(E1 s₀ - BitVec.ofNat 32 12).setWidth 64, 4⟩ := by
    show (⟨(c.gpr .esp).setWidth 64, 4⟩ : Region) = _; rw [cf.esp]
  have eSR' : scrR c = scR s₀ := by show (⟨scrA c, scratchLen⟩ : Region) = _; rw [eS]; rfl
  have eK : below (c.gpr .esp) stk = below (E1 s₀ - BitVec.ofNat 32 12) stk := by rw [cf.esp]
  have e12 : (E1 s₀ - BitVec.ofNat 32 12).toNat = (E1 s₀).toNat - 12 := sub_toNat (by omega)
  have h92 := vstk_ge p
  have sB : Region.Sub (below (E1 s₀ - BitVec.ofNat 32 12) stk) (below (E1 s₀ - BitVec.ofNat 32 12) (vstk p - 28)) :=
    below_sub (by omega) (by rw [e12, e1]; omega)
  have sA := bsubE hE (s₀ := s₀) (a := 8) (n := 8) (by omega) (by omega)
  have sR := bsubE hE (s₀ := s₀) (a := 12) (n := 4) (by omega) (by omega)
  have sK := subT sB (stkC hE (s₀ := s₀))
  have dS := cStk_scr hE (s₀ := s₀)
  have sg := sigSub he hoff
  have dSig : ∀ {q : Region}, Region.Sub q (cStk p s₀) → q.Disjoint ⟨sigP s₀ off, L⟩ := fun hq =>
    (hE.stkD hE.pre.kSig (subT hq hE.cStkSub)).sub_right sg
  have hfit : (sigP s₀ off).toNat + L ≤ 2 ^ 32 := by
    have hs := hE.pre.nSig; rw [he.2.2] at hs
    have h5 := (arg s₀ 5).isLt
    have : (sigP s₀ off).toNat = (arg s₀ 5).toNat + off := by
      show ((arg s₀ 5).setWidth 64 + BitVec.ofNat 64 off).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := (arg s₀ 5).toNat) (by omega), Nat.mod_eq_of_lt (a := off) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, disj0' _ _, ?_, ?_, ?_, disj0 _ _, ?_, disj0 _ _, ?_, ?_, disj0 _ _, ?_, ?_⟩
  · rw [hrd, eA, eO]
  · rw [hwr]; show wrC s₀ = [(⟨scrA c, scratchLen⟩ : Region), ⟨scrA c, 0⟩]; rw [eS]
  · rw [cf.esp, e12, e1]; omega
  · rw [cf.esp, e12]; have := (E1 s₀).isLt; omega
  · rw [cf.ebx]; exact hE.fit
  · show (scrA c).toNat + 0 ≤ 2 ^ 32
    rw [eS, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (arg s₀ 7).isLt; omega)]
    have := (arg s₀ 7).isLt; omega
  · rw [eO]; exact one hfit
  · rw [eO, eSR']; exact one (hE.pre.sigScr.sub_left sg)
  · rw [eA, eSR']; exact dS.sub_left sA
  · rw [eR, eSR']; exact dS.sub_left sR
  · rw [eR, eO]; exact one (dSig sR)
  · rw [eK, eSR']; exact dS.sub_left sK
  · rw [eK, eO]; exact one (dSig sK)
  · rw [eK, eA]
    refine Region.Disjoint.sub_left ?_ sB
    show Region.Disjoint ⟨(E1 s₀ - BitVec.ofNat 32 12 - BitVec.ofNat 32 (vstk p - 28)).setWidth 64, vstk p - 28⟩ _
    rw [e76]; exact XmssT.bdisj (by omega) (by omega) (.inl (by omega)) (by omega) (by omega)

theorem ccov (he : BPre p s₀) {s : State} (hk : KC p s₀ s) {off L : Nat} (hoff : off + L ≤ p.sigLen) :
    Covers (rdC s₀ off L ++ wrC s₀) (s.rd ++ below (s.gpr .esp) (4 * [Reg.ecx, .eax].length) :: s.wr) ∧
      Covers (wrC s₀) (below (s.gpr .esp) (4 * [Reg.ecx, .eax].length) :: s.wr) := by
  have hw := hk.ctx.scrW he.1
  have hsg : sigRg s₀ ∈ s.rd := by rw [hk.ctx.rd, he.1.pre.rd]; simp
  have hW : ∀ r ∈ wrC s₀, ∃ r' ∈ below (s.gpr .esp) (4 * [Reg.ecx, .eax].length) :: s.wr,
      ∃ o, r.base = r'.base + BitVec.ofNat 64 o ∧ o + r.len ≤ r'.len := by
    intro r hr
    simp only [wrC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ hw, 0, by simp, by simp [scratchLen]⟩
    · exact ⟨_, List.mem_cons_of_mem _ hw, 0, by simp, by simp⟩
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub hW⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [rdC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨below (s.gpr .esp) (4 * [Reg.ecx, .eax].length), List.mem_append_right _ (List.mem_cons_self ..), 0,
        ?_, by simp⟩
      rw [hk.ctx.sp]; simp; rfl
    · exact ⟨_, List.mem_append_left _ hsg, off, rfl, by show off + L ≤ (arg s₀ 6).toNat; rw [he.2.2]; exact hoff⟩
  · obtain ⟨r', hr', x⟩ := hW r hr
    exact ⟨r', List.mem_append_right _ hr', x⟩

theorem lowSub (s₀ : State) : Region.Sub ⟨SA s₀, Layout.oSigTmp⟩ (scR s₀) := Region.sub_prefix (by decide)

/-- The call's push keeps `scratch`. -/
theorem c_keep (he : Ent p s₀) {s c : State} (cf : CF s₀ s c) {o l : Nat} (h : o + l ≤ 65536) :
    bytesAt c.mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l :=
  Proof.MlKem.bytesAt_frame cf.mem (one (((cStk_scr he).sub_left (b40 he (by omega))).sub_right
    (scr_part _ h)).symm) (by omega)

theorem c_scrA {s c : State} (cf : CF s₀ s c) : scrA c = SA s₀ := by
  show (c.gpr .ebx).setWidth 64 = _; rw [cf.ebx]

/-- `Env` for the callee, from `KC` and the lanes' addresses. -/
theorem c_env (he : Ent p s₀) {s c : State} (hk : KC p s₀ s) (cf : CF s₀ s c) {A : List Byte}
    (hA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 = A)
    (hB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 = A) :
    Env p c.mem (scrA c) (seedB p s₀) A := by
  have hn := he.ps.n32
  rw [c_scrA cf]
  refine ⟨(famOf p).tab_frame hk.tab cf.mem fun q h₁ h₂ r hr => ?_, fun k hk' => ?_, fun k hk' => ?_,
    fun k hk' => ?_, fun k hk' => ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact (((cStk_scr he).sub_left (b40 he (by omega))).sub_right (scr_part _ (by omega))).symm
  · rw [c_keep he cf (by rw [eLA]; omega), hk.lA k hk']
  · rw [c_keep he cf (by rw [eLB]; omega), hk.lB k hk']
  · rw [c_keep he cf (by rw [eLA]; omega), hA k hk']
  · rw [c_keep he cf (by rw [eLB]; omega), hB k hk']

/-- After a call: `KC`, the protected bytes kept, and `scratch` as the callee left it. -/
theorem c_after (he : Ent p s₀) {s c s₂ s' : State} (hk : KC p s₀ s) (cf : CF s₀ s c) {stk : Nat} (hstk : stk + 28 ≤ vstk p)
    (e₁ : s'.rd = s.rd) (e₂ : s'.wr = s.wr) (e₃ : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (hF : Frame (changes p (SA s₀) ++ [below (c.gpr .esp) stk]) c.mem s₂.mem)
    (F2 : Frame [below (s.gpr .esp) (4 * [Reg.ecx, .eax].length)] s₂.mem s'.mem) :
    KC p s₀ s' ∧
      (∀ {o l : Nat}, Prot p.n o l → bytesAt s'.mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l) ∧
      (∀ {o l : Nat}, o + l ≤ 65536 → bytesAt s'.mem (at' (SA s₀) o) l = bytesAt s₂.mem (at' (SA s₀) o) l) ∧
      (∀ {o : Nat}, Prot p.n o 4 → s'.mem.readW (at' (SA s₀) o) 32 = s.mem.readW (at' (SA s₀) o) 32) := by
  have hn := he.ps.n32
  rw [cf.esp] at hF
  rw [hk.ctx.sp] at F2
  have b8 : Region.Sub (below (E1 s₀) (4 * [Reg.ecx, .eax].length)) (cStk p s₀) := b40 he (by decide)
  have e12 : (E1 s₀ - BitVec.ofNat 32 12).toNat = (E1 s₀).toNat - 12 :=
    sub_toNat (by rw [E1_nat he]; have := he.sp; have := vstk_ge p; omega)
  have e1 := E1_nat he (s₀ := s₀)
  have hsp := he.sp
  have hf : Frame ([below (E1 s₀) 12] ++ (changes p (SA s₀) ++ [below (E1 s₀ - BitVec.ofNat 32 12) stk]) ++
      [below (E1 s₀) (4 * [Reg.ecx, .eax].length)]) s.mem s'.mem :=
    ((cf.mem.mono fun r hr => List.mem_append_left _ (List.mem_append_left _ hr)).trans
      (hF.mono fun r hr => List.mem_append_left _ (List.mem_append_right _ hr))).trans
      (F2.mono fun r hr => List.mem_append_right _ hr)
  have cls : ∀ r ∈ [below (E1 s₀) 12] ++ (changes p (SA s₀) ++ [below (E1 s₀ - BitVec.ofNat 32 12) stk]) ++
      [below (E1 s₀) (4 * [Reg.ecx, .eax].length)], r ∈ changes p (SA s₀) ∨ Region.Sub r (cStk p s₀) := by
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (rfl | h | rfl) | rfl
    · exact .inr (b40 he (by omega))
    · exact .inl h
    · exact .inr (subT (below_sub (by omega) (by rw [e12]; omega)) (stkC he))
    · exact .inr b8
  have eT' : Layout.oSigTmp = 32160 := rfl
  have dP : ∀ {o l : Nat}, Prot p.n o l → ∀ r ∈ [below (E1 s₀) 12] ++ (changes p (SA s₀) ++
      [below (E1 s₀ - BitVec.ofNat 32 12) stk]) ++ [below (E1 s₀) (4 * [Reg.ecx, .eax].length)],
      Region.Disjoint ⟨at' (SA s₀) o, l⟩ r := fun {o l} h r hr => by
    have hl := h.le hn
    rcases cls r hr with h' | h'
    · exact changes_apart hn _ h r h'
    · exact (((cStk_scr he).sub_left h').sub_right (scr_part _ (by omega))).symm
  refine ⟨hk.step hn (e₃ .ebx (by decide)) (e₃ .esp (by decide)) e₁ e₂ hf (fun r hr => ?_) fun r hr o l h => ?_,
    fun {o l} h => Proof.MlKem.bytesAt_frame hf (dP h) (by have := h.le hn; omega), fun {o l} h => ?_,
    fun {o} h => readW_frame hf (dP h)⟩
  · rcases cls r hr with h | h
    · exact ⟨scR s₀, by simp [W], subT (XmssT.changes_low hn _ r h) (lowSub s₀)⟩
    · exact ⟨cStk p s₀, by simp [W], h⟩
  · rcases cls r hr with h' | h'
    · exact changes_apart hn _ h.prot r h'
    · exact kp_stk he h h'
  · exact Proof.MlKem.bytesAt_frame F2 (one (((cStk_scr he).sub_left b8).sub_right (scr_part _ h)).symm)
      (by omega)

/-- The signature's bytes the callee reads. -/
theorem c_sig (he : BPre p s₀) {s c : State} (hk : KC p s₀ s) (cf : CF s₀ s c) {off L : Nat} (hL : 0 < L)
    (hoff : off + L ≤ p.sigLen) (heax : s.gpr .eax = arg s₀ 5 + BitVec.ofNat 32 off) :
    bytesAt c.mem ((arg c 0).setWidth 64) L = ((sigB s₀).drop off).take L := by
  have hE := he.1
  have sg := sigSub he hoff
  have hs := hE.pre.nSig; rw [he.2.2] at hs
  rw [cf.a0, heax, a0_eq he (by omega),
    Proof.MlKem.bytesAt_frame cf.mem (one ((hE.stkD hE.pre.kSig (subT (b40 hE (by omega)) hE.cStkSub)).sub_right
      sg).symm) (by omega),
    hk.ctx.bytes hE (hE.pre.sigScr.sub_left sg).symm (hE.pre.kSig.sub_right sg) (by omega), sigB,
    bytesAt_drop_take _ _ (by rw [he.2.2]; exact hoff)]

end Call

/-! ## The indices, and layer 0's addresses -/

section D1
variable {p : Params} {s₀ : State}

theorem tOf_lt (hP : PSV p) (s₀ : State) : tOf p s₀ < 2 ^ 63 := by
  have hI := hP.ip
  unfold tOf splitDigest
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hI.tb63)

theorem lOf_lt (hP : PSV p) (s₀ : State) : lOf p s₀ < 2 ^ p.hp := by
  have hI := hP.ip
  unfold lOf splitDigest
  rw [← hI.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem ofNat_toNat32 {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem a16_eq {t : Nat} (ht : t < 2 ^ 64) (j : Nat) : a16 j (t / 2 ^ 32) (t % 2 ^ 32) = layerTree j t := by
  rw [layerTree, toByte12 ht]; simp only [List.append_assoc]

/-- A lane's address is apart from everything else the body keeps. -/
theorem adrs_apart {n : Nat} (hn : n ≤ 32) (S : Addr) {o l : Nat}
    (h : o + l ≤ 3296 ∨ (12640 ≤ o ∧ o + l ≤ 65536) ∨ (∃ k < 4, o = Layout.laneA k ∧ l ≤ n) ∨
      (∃ k < 4, o = Layout.laneB k ∧ l ≤ n)) :
    ∀ r ∈ adrsR n S 4, Region.Disjoint ⟨at' S o, l⟩ r := by
  intro r hr
  obtain ⟨k, hk, rfl | rfl⟩ := adrsR_mem hr
  · rcases h with h | h | ⟨k', hk', rfl, hl⟩ | ⟨k', hk', rfl, hl⟩
    · rw [eLA]; exact Offset.disjoint S (by omega) (by omega) (by omega)
    · rw [eLA]; exact Offset.disjoint S (by omega) (by omega) (by omega)
    · rw [eLA, eLA]; exact Offset.disjoint S (by omega) (by omega) (by omega)
    · rw [eLA, eLB]; exact Offset.disjoint S (by omega) (by omega) (by omega)
  · rcases h with h | h | ⟨k', hk', rfl, hl⟩ | ⟨k', hk', rfl, hl⟩
    · rw [eLB]; exact Offset.disjoint S (by omega) (by omega) (by omega)
    · rw [eLB]; exact Offset.disjoint S (by omega) (by omega) (by omega)
    · rw [eLB, eLA]; exact Offset.disjoint S (by omega) (by omega) (by omega)
    · rw [eLB, eLB]; exact Offset.disjoint S (by omega) (by omega) (by omega)

/-- Setting the lanes' addresses keeps `KC`. -/
theorem kc_adrs (he : Ent p s₀) {s s' : State} (hk : KC p s₀ s) (hc : Ctx p s₀ s') (hb : s'.gpr .ebx = s.gpr .ebx)
    (hf : Frame (adrsR p.n (SA s₀) 4) s.mem s'.mem) : KC p s₀ s' := by
  have hn := he.ps.n32
  have keep : ∀ {o l : Nat}, (o + l ≤ 3296 ∨ (12640 ≤ o ∧ o + l ≤ 65536) ∨ (∃ k < 4, o = Layout.laneA k ∧ l ≤ p.n) ∨
      (∃ k < 4, o = Layout.laneB k ∧ l ≤ p.n)) → o + l ≤ 65536 →
      bytesAt s'.mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l := fun h hl =>
    Proof.MlKem.bytesAt_frame hf (adrs_apart hn _ h) (by omega)
  have eS : Layout.oPkSeed = 3232 := rfl
  have eR : Layout.oPkRoot = 3264 := rfl
  have eH : Impl.SlhDsa.X86.Shake.oHdr = 2808 := rfl
  refine ⟨hc, by rw [hb, hk.bx], ?_, ?_, fun k hk' => ?_, fun k hk' => ?_, ?_,
    (famOf p).tab_frame hk.tab hf fun q h₁ h₂ r hr => adrs_apart hn _ (.inl (by omega)) r hr⟩
  · rw [keep (o := Layout.oPkSeed) (l := p.n) (.inl (by omega)) (by omega)]; exact hk.seed
  · rw [keep (o := Layout.oPkRoot) (l := p.n) (.inl (by omega)) (by omega)]; exact hk.root
  · rw [keep (o := Layout.laneA k) (l := p.n) (.inr (.inr (.inl ⟨k, hk', rfl, Nat.le_refl _⟩))) (by rw [eLA]; omega)]; exact hk.lA k hk'
  · rw [keep (o := Layout.laneB k) (l := p.n) (.inr (.inr (.inr ⟨k, hk', rfl, Nat.le_refl _⟩))) (by rw [eLB]; omega)]; exact hk.lB k hk'
  · rw [keep (o := Impl.SlhDsa.X86.Shake.oHdr) (l := 2) (.inl (by omega)) (by omega)]; exact hk.hdr

/-- The lanes' addresses, from the variables. -/
theorem lanes_of {s s' : State} {j T : Nat} (hT : T < 2 ^ 64)
    (v0 : s.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 (T % 2 ^ 32))
    (v1 : s.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 (T / 2 ^ 32)) (h : TLPost p s₀ s j 4 s') :
    (∀ k < 4, bytesAt s'.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 = layerTree j T) ∧
      ∀ k < 4, bytesAt s'.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 = layerTree j T := by
  have e : a16 j (s.mem.readW (vA s₀ 1) 32).toNat (s.mem.readW (vA s₀ 0) 32).toNat = layerTree j T := by
    rw [v0, v1, ofNat_toNat32 (by omega), ofNat_toNat32 (by omega)]; exact a16_eq hT j
  exact ⟨fun k hk => (h.lA k hk).trans e, fun k hk => (h.lB k hk).trans e⟩

/-- The variables, through the lanes' addresses. -/
theorem var_adrs {n : Nat} (hn : n ≤ 32) {m m' : Mem} (hf : Frame (adrsR n (SA s₀) 4) m m') {i : Nat} (hi : i < 3) :
    m'.readW (vA s₀ i) 32 = m.readW (vA s₀ i) 32 :=
  readW_frame hf (adrs_apart hn _ (.inl (by rw [eVar]; omega)))

/-- From the digest: the indices, layer 0's addresses, `forsPk`'s arguments. -/
structure F0 (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  dig : bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = digOf p s₀
  v0 : s.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 (tOf p s₀ % 2 ^ 32)
  v1 : s.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 (tOf p s₀ / 2 ^ 32)
  v2 : s.mem.readW (vA s₀ 2) 32 = BitVec.ofNat 32 (lOf p s₀)
  lA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 = layerTree 0 (tOf p s₀)
  lB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 = layerTree 0 (tOf p s₀)
  eax : s.gpr .eax = arg s₀ 5 + BitVec.ofNat 32 p.n
  ecx : s.gpr .ecx = BitVec.ofNat 32 (lOf p s₀)

abbrev d1I (p : Params) : List Instr :=
  Impl.SlhDsa.X86.Shake.parseIdx p ++ ([.mov .esi (.imm 0)] ++
    (Impl.SlhDsa.X86.Shake.treeLanes p .esi ++ [.mov .eax (.mem Impl.SlhDsa.X86.Verify.vSig),
      .alu .add .eax (.imm (BitVec.ofNat 32 p.n)), .mov .ecx (.mem (Impl.SlhDsa.X86.Shake.var 2))]))

theorem d1_wp (he : Ent p s₀) {s : State} (hk : KC p s₀ s)
    (hd : bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = digOf p s₀) :
    WP isa (.block (d1I p)) s (F0 p s₀) := by
  have hn := he.ps.n32
  have hI := he.ps.ip
  have eD : Layout.oDigest = 30304 := rfl
  have hT := tOf_lt he.ps s₀
  have hm64 : Layout.oDigest + p.m ≤ 65536 := by have := he.ps.m64; omega
  refine parse_wp he he.ps hk hd fun t₁ k₁ _ f₁ v0 v1 v2 => ?_
  refine wp_movi fun t₂ u₂ => ?_
  have k₂ := k₁.regs (u₂.other _ (by decide)) (u₂.other _ (by decide)) u₂.rd u₂.wr u₂.mem
  show WP isa (.block (Impl.SlhDsa.X86.Shake.treeLanes p .esi ++ _)) t₂ _
  rw [treeLanes_eq]
  refine WP.block_append (WP.mono (tlanes_wp he (r := .esi) (by decide) 4 (Nat.le_refl _) k₂.ctx k₂.bx)
    fun t₃ h₃ => ?_)
  have ej : (t₂.gpr .esi).toNat = 0 := by rw [u₂.gpr]; rfl
  rw [ej] at h₃
  have k₃ : KC p s₀ t₃ := kc_adrs he k₂ h₃.ctx (h₃.gpr _ (by decide)) h₃.frame
  have w : ∀ {i : Nat}, i < 3 → t₃.mem.readW (vA s₀ i) 32 = t₁.mem.readW (vA s₀ i) 32 := fun hi => by
    rw [var_adrs hn h₃.frame hi, u₂.mem]
  have v0' : t₂.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 (tOf p s₀ % 2 ^ 32) := by rw [u₂.mem]; exact v0
  have v1' : t₂.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 (tOf p s₀ / 2 ^ 32) := by rw [u₂.mem]; exact v1
  obtain ⟨lA, lB⟩ := lanes_of (by omega) v0' v1' h₃
  refine wp_ldarg he k₃.ctx (i := 5) (by decide) fun t₄ u₄ => ?_
  refine wp_addi fun t₅ u₅ => ?_
  have ea : addr (arg s₀ 7) (Layout.oVar 3 2) = vA s₀ 2 := addr_scr he (by rw [eVar]; omega)
  refine wp_ldm (B := arg s₀ 7) (by rw [u₅.other _ (by decide), u₄.other _ (by decide), k₃.bx])
    (by rw [u₅.rd, u₅.wr, u₄.rd, u₄.wr, ea, vA_eq]; exact in_scr' he k₃.ctx (by omega)) fun t₆ u₆ => ?_
  have hm : t₆.mem = t₃.mem := by rw [u₆.mem, u₅.mem, u₄.mem]
  refine WP.block_nil ⟨k₃.regs (by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide)])
    (by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide)])
    (by rw [u₆.rd, u₅.rd, u₄.rd]) (by rw [u₆.wr, u₅.wr, u₄.wr]) hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm, Proof.MlKem.bytesAt_frame h₃.frame (adrs_apart hn _ (.inr (.inl ⟨by omega, hm64⟩))) (by omega), u₂.mem,
      Proof.MlKem.bytesAt_frame f₁ (one (Offset.disjoint _ (by omega) (by omega) (by omega))) (by omega)]
    exact hd
  · rw [hm, w (by decide)]; exact v0
  · rw [hm, w (by decide)]; exact v1
  · rw [hm, w (by decide)]; exact v2
  · intro k hk'; rw [hm]; exact lA k hk'
  · intro k hk'; rw [hm]; exact lB k hk'
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr]
  · rw [u₆.gpr, u₅.mem, u₄.mem, ea, w (by decide)]; exact v2

theorem d1_taint {p : Params} (hP : PSV p) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (d1I p)) (.block [] 1024)).isSome = true := by
  rcases hP with (rfl | rfl | rfl) | rfl <;> taint_decide

/-- `esp` and `ebx` of two runs' bodies. -/
theorem kc_regs {s₀' s s' : State} (hq : VPub p s₀ s₀') (hk : KC p s₀ s) (hk' : KC p s₀' s') :
    ∀ r ∈ [Reg.esp, .ebx], s.gpr r = s'.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hk.ctx.sp, hk'.ctx.sp, hq.esp]
  · rw [hk.bx, hk'.bx, hq.args 7 (by decide)]

theorem d1_piece (hP : PSV p) :
    Piece (BPre p) (VPub p) (fun s₀ s => KC p s₀ s ∧ bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = digOf p s₀)
      (F0 p) (.block (d1I p)) :=
  pieceSse [.esp, .ebx] (fun _ _ h₀ h => d1_wp h₀.1 h.1 h.2)
    (fun _ _ _ _ _ _ hq h h' => kc_regs hq h.1 h'.1) (d1_taint hP)

end D1

/-! ## The call of `forsPk` -/

/-- What the calls need of a parameter set. -/
structure SP (p : Params) : Prop where
  f0 : 0 < p.forsSigLen
  x0 : 0 < p.xmssSigLen
  len : p.n + p.forsSigLen + p.d * p.xmssSigLen = p.sigLen
  md : p.mdLen + 2 ≤ p.m
  hp9 : p.hp ≤ 9
  d1 : 1 ≤ p.d
  d22 : p.d ≤ 22

theorem PSV.sp {p : Params} (hP : PSV p) : SP p := by
  rcases hP with (rfl | rfl | rfl) | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

section Fors
variable {p : Params}

theorem lOf_lt32 (hP : PSV p) (s₀ : State) : lOf p s₀ < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (lOf_lt hP s₀) (Nat.pow_le_pow_right (by decide) (by have := hP.sp.hp9; omega))

theorem md_eq (hP : PSV p) {m : Mem} {s₀ : State}
    (hd : bytesAt m (at' (SA s₀) Layout.oDigest) p.m = digOf p s₀) :
    bytesAt m (at' (SA s₀) Layout.oDigest) p.mdLen = mdOf p s₀ := by
  rw [← bytesAt_take' m _ (L := p.m) (by have := hP.sp.md; omega), hd]; rfl

theorem pv {n i : Nat} (hi : i < 3) : Prot n (Layout.oVar 3 i) 4 :=
  .inr (.inl ⟨by rw [eVar]; omega, by rw [eVar]; omega⟩)

/-- After `forsPk`: its public key at `oMsg`. -/
structure F1 (p : Params) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  v0 : s.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 (tOf p s₀ % 2 ^ 32)
  v1 : s.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 (tOf p s₀ / 2 ^ 32)
  v2 : s.mem.readW (vA s₀ 2) 32 = BitVec.ofNat 32 (lOf p s₀)
  msg : bytesAt s.mem (at' (SA s₀) Layout.oMsg) p.n = node0 p s₀

theorem fors_piece (hP : PSV p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    {stk : Nat} (hstk : stk + 28 ≤ vstk p) (hv : Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk p f) (forsPkContract p stk))
    (hsp : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hsu : stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) ≤ stk) :
    Piece (BPre p) (VPub p) (F0 p) (F1 p)
      (Impl.MlKem.X86.callWith [.ecx, .eax] g.forsPkName (Impl.SlhDsa.X86.Verify.forsPk p f)) := by
  have hS := hP.sp
  have hoff : p.n + p.forsSigLen ≤ p.sigLen := by have := hS.len; omega
  have hmd : p.mdLen + 2 ≤ p.m := hS.md
  have hm64 := hP.m64
  have eD : Layout.oDigest = 30304 := rfl
  refine Piece.callWith hv.1 hv.2.1 hsp (by decide) (by decide) (fun s₀ => rdC s₀ p.n p.forsSigLen) wrC
    (fun s₀ s h₀ h => ?_) (fun s₀ s h₀ h => ⟨?_, (ccov h₀ h.kc hoff).1, (ccov h₀ h.kc hoff).2⟩)
    (fun s₀ s₀' s s' h₀ h₀' hq h h' => ?_) (fun s₀ s s' h₀ h e₁ e₂ e₃ _ hs₂ => ?_)
  · rw [h.kc.ctx.espNat h₀.1]; have := h₀.1.sp; have := vstk_ge p; simp only [List.length_cons, List.length_nil]; omega
  · have cf := cf_of h₀.1 h.kc (rdC s₀ p.n p.forsSigLen) (wrC s₀)
    exact ⟨cregions h₀ cf hstk hS.f0 hoff h.eax rfl rfl, seedB p s₀, layerTree 0 (tOf p s₀), c_env h₀.1 h.kc cf h.lA h.lB⟩
  · have cf := cf_of h₀.1 h.kc (rdC s₀ p.n p.forsSigLen) (wrC s₀)
    have cf' := cf_of h₀'.1 h'.kc (rdC s₀ p.n p.forsSigLen) (wrC s₀)
    have e5 := hq.args 5 (by decide)
    have e7 := hq.args 7 (by decide)
    obtain ⟨ed, -, -, es⟩ := hq.vals h₀ h₀'
    refine ⟨by simp only [rdC, sigP, E1, hq.esp, e5], by simp only [wrC, SA, e7],
      by rw [h.kc.ctx.sp, h'.kc.ctx.sp, hq.esp], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cf.ebx, cf'.ebx, e7]
    · rw [cf.esp, cf'.esp]; simp only [E1, hq.esp]
    · rw [cf.a0, cf'.a0, h.eax, h'.eax, e5]
    · rw [cf.a1, cf'.a1, h.ecx, h'.ecx, (hq.tlEq h₀ h₀').2]
    · rw [c_sig h₀ h.kc cf hS.f0 hoff h.eax, c_sig h₀' h'.kc cf' hS.f0 hoff h'.eax, es]
    · rw [c_scrA cf, c_scrA cf', c_keep h₀.1 cf (by omega), c_keep h₀'.1 cf' (by omega),
        ← bytesAt_take' _ _ (L := p.m) hmd, h.dig, ← bytesAt_take' _ _ (L := p.m) hmd, h'.dig, ed]
  · obtain ⟨s₂, F2, hpost⟩ := hs₂
    have cf := cf_of h₀.1 h.kc (rdC s₀ p.n p.forsSigLen) (wrC s₀)
    obtain ⟨-, hmsg, hF⟩ := hpost (seedB p s₀) (layerTree 0 (tOf p s₀)) (c_env h₀.1 h.kc cf h.lA h.lB)
    rw [c_scrA cf] at hF hmsg
    obtain ⟨k', -, keep2, keepW⟩ := c_after h₀.1 h.kc cf hstk e₁ e₂ e₃ hF F2
    refine ⟨k', by rw [keepW (pv (by decide))]; exact h.v0, by rw [keepW (pv (by decide))]; exact h.v1,
      by rw [keepW (pv (by decide))]; exact h.v2, ?_⟩
    have eM : Layout.oMsg = 30496 := rfl
    rw [keep2 (by have := h₀.1.ps.n32; omega), hmsg, c_sig h₀ h.kc cf hS.f0 hoff h.eax, mdAt,
      c_keep h₀.1 cf (by omega), md_eq hP h.dig, cf.a1, h.ecx, ofNat_toNat32 (lOf_lt32 hP s₀)]
    rfl

end Fors

/-! ## The layers -/

section Layers
variable {p : Params}

/-- Before layer `j`: its tree and leaf in the variables, its message at
`oMsg`, `j` in `esi`, its signature in `edi`. -/
structure LI (p : Params) (j : Nat) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  v0 : s.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 ((htAt p s₀ j).2.1 % 2 ^ 32)
  v1 : s.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 ((htAt p s₀ j).2.1 / 2 ^ 32)
  v2 : s.mem.readW (vA s₀ 2) 32 = BitVec.ofNat 32 (htAt p s₀ j).2.2
  tb : (htAt p s₀ j).2.1 < 2 ^ 64
  lb : (htAt p s₀ j).2.2 < 2 ^ p.hp
  msg : bytesAt s.mem (at' (SA s₀) Layout.oMsg) p.n = (htAt p s₀ j).1
  esi : s.gpr .esi = BitVec.ofNat 32 j
  edi : s.gpr .edi = arg s₀ 5 + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)

theorem htAt_succ (p : Params) (s₀ : State) (j : Nat) :
    htAt p s₀ (j + 1) = htStep p (sigHt p s₀) (seedB p s₀) (htAt p s₀ j) j := by
  simp only [htAt, htFold_succ]

theorem chunk_eq (p : Params) (s₀ : State) (j : Nat) :
    chunk (sigHt p s₀) p.xmssSigLen j =
      ((sigB s₀).drop (p.n + p.forsSigLen + j * p.xmssSigLen)).take p.xmssSigLen := by
  rw [chunk, sigHt, List.drop_drop, Nat.mul_comm]

abbrev d3I (p : Params) : List Instr :=
  [.mov .esi (.imm 0), .mov .edi (.mem Impl.SlhDsa.X86.Verify.vSig),
    .alu .add .edi (.imm (BitVec.ofNat 32 (p.n + p.forsSigLen)))]

theorem d3_piece (hP : PSV p) : Piece (BPre p) (VPub p) (F1 p) (LI p 0) (.block (d3I p)) := by
  refine pieceSse [.esp, .ebx] (hc := .block [] 1024) (fun s₀ s h₀ h => ?_)
    (fun _ _ _ _ _ _ hq h h' => kc_regs hq h.kc h'.kc) ?_
  · have he := h₀.1
    have hT := tOf_lt hP s₀
    refine wp_movi fun t₁ u₁ => ?_
    have k₁ := h.kc.regs (u₁.other _ (by decide)) (u₁.other _ (by decide)) u₁.rd u₁.wr u₁.mem
    refine wp_ldarg he k₁.ctx (i := 5) (by decide) fun t₂ u₂ => ?_
    refine wp_addi fun t₃ u₃ => ?_
    have hm : t₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
    refine WP.block_nil ⟨k₁.regs (by rw [u₃.other _ (by decide), u₂.other _ (by decide)])
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide)]) (by rw [u₃.rd, u₂.rd]) (by rw [u₃.wr, u₂.wr])
      (by rw [u₃.mem, u₂.mem, u₁.mem]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm]; exact h.v0
    · rw [hm]; exact h.v1
    · rw [hm]; exact h.v2
    · show tOf p s₀ < 2 ^ 64; omega
    · exact lOf_lt hP s₀
    · rw [hm]; exact h.msg
    · rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl
    · rw [u₃.gpr, u₂.gpr, Nat.zero_mul, Nat.add_zero]
  · rcases hP with (rfl | rfl | rfl) | rfl <;> taint_decide

/-- Layer `j`'s addresses and `xmssPk`'s arguments. -/
structure X0 (p : Params) (j : Nat) (s₀ s : State) : Prop where
  li : LI p j s₀ s
  lA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 = layerTree j (htAt p s₀ j).2.1
  lB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 = layerTree j (htAt p s₀ j).2.1
  eax : s.gpr .eax = arg s₀ 5 + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  ecx : s.gpr .ecx = BitVec.ofNat 32 (htAt p s₀ j).2.2

abbrev l1I (p : Params) : List Instr :=
  Impl.SlhDsa.X86.Shake.treeLanes p .esi ++ [.mov .eax (.reg .edi), .mov .ecx (.mem (Impl.SlhDsa.X86.Shake.var 2))]

theorem l1_piece (hP : PSV p) {j : Nat} (hj : j < p.d) : Piece (BPre p) (VPub p) (LI p j) (X0 p j) (.block (l1I p)) := by
  refine pieceSse [.esp, .ebx] (hc := .block [] 1024) (fun s₀ s h₀ h => ?_)
    (fun _ _ _ _ _ _ hq h h' => kc_regs hq h.kc h'.kc) ?_
  · have he := h₀.1
    have hn := he.ps.n32
    have hd := hP.sp.d22
    have eM : Layout.oMsg = 30496 := rfl
    rw [l1I, treeLanes_eq]
    refine WP.block_append (WP.mono (tlanes_wp he (r := .esi) (by decide) 4 (Nat.le_refl _) h.kc.ctx h.kc.bx)
      fun t₃ h₃ => ?_)
    have ej : (s.gpr .esi).toNat = j := by rw [h.esi]; exact ofNat_toNat32 (by omega)
    rw [ej] at h₃
    have k₃ : KC p s₀ t₃ := kc_adrs he h.kc h₃.ctx (h₃.gpr _ (by decide)) h₃.frame
    obtain ⟨lA, lB⟩ := lanes_of h.tb h.v0 h.v1 h₃
    refine wp_mov fun t₄ u₄ => ?_
    have ea : addr (arg s₀ 7) (Layout.oVar 3 2) = vA s₀ 2 := addr_scr he (by rw [eVar]; omega)
    refine wp_ldm (B := arg s₀ 7) (by rw [u₄.other _ (by decide), k₃.bx])
      (by rw [u₄.rd, u₄.wr, ea, vA_eq]; exact in_scr' he k₃.ctx (by omega)) fun t₅ u₅ => ?_
    have hm : t₅.mem = t₃.mem := by rw [u₅.mem, u₄.mem]
    have g : ∀ r, r ≠ .eax → r ≠ .ecx → t₅.gpr r = s.gpr r := fun r h1 h2 => by
      rw [u₅.other _ h2, u₄.other _ h1, h₃.gpr _ h1]
    refine WP.block_nil ⟨⟨k₃.regs (by rw [g _ (by decide) (by decide), ← h₃.gpr _ (by decide)])
      (by rw [g _ (by decide) (by decide), ← h₃.gpr _ (by decide)]) (by rw [u₅.rd, u₄.rd])
      (by rw [u₅.wr, u₄.wr]) hm, ?_, ?_, ?_, h.tb, h.lb, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hm, var_adrs hn h₃.frame (by decide)]; exact h.v0
    · rw [hm, var_adrs hn h₃.frame (by decide)]; exact h.v1
    · rw [hm, var_adrs hn h₃.frame (by decide)]; exact h.v2
    · rw [hm, Proof.MlKem.bytesAt_frame h₃.frame (adrs_apart hn _ (.inr (.inl ⟨by omega, by omega⟩))) (by omega)]
      exact h.msg
    · rw [g _ (by decide) (by decide)]; exact h.esi
    · rw [g _ (by decide) (by decide)]; exact h.edi
    · intro k hk'; rw [hm]; exact lA k hk'
    · intro k hk'; rw [hm]; exact lB k hk'
    · rw [u₅.other _ (by decide), u₄.gpr, h₃.gpr _ (by decide)]; exact h.edi
    · rw [u₅.gpr, u₄.mem, ea, var_adrs hn h₃.frame (by decide)]; exact h.v2
  · rcases hP with (rfl | rfl | rfl) | rfl <;> taint_decide

/-- After layer `j`'s `xmssPk`: the next message at `oMsg`. -/
structure X1 (p : Params) (j : Nat) (s₀ s : State) : Prop where
  kc : KC p s₀ s
  v0 : s.mem.readW (vA s₀ 0) 32 = BitVec.ofNat 32 ((htAt p s₀ j).2.1 % 2 ^ 32)
  v1 : s.mem.readW (vA s₀ 1) 32 = BitVec.ofNat 32 ((htAt p s₀ j).2.1 / 2 ^ 32)
  tb : (htAt p s₀ j).2.1 < 2 ^ 64
  msg : bytesAt s.mem (at' (SA s₀) Layout.oMsg) p.n = (htAt p s₀ (j + 1)).1
  esi : s.gpr .esi = BitVec.ofNat 32 j
  edi : s.gpr .edi = arg s₀ 5 + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)

theorem lb32 (hP : PSV p) {x : Nat} (h : x < 2 ^ p.hp) : x < 2 ^ 32 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := hP.sp.hp9; omega))

theorem xmss_piece (hP : PSV p) {j : Nat} (hj : j < p.d) {f : Impl.SlhDsa.X86.Shake.Fns}
    {g : Impl.SlhDsa.X86.Verify.VFns}
    {stk : Nat} (hstk : stk + 28 ≤ vstk p) (hv : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p stk))
    (hsp : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) (hsu : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ stk) :
    Piece (BPre p) (VPub p) (X0 p j) (X1 p j)
      (Impl.MlKem.X86.callWith [.ecx, .eax] g.xmssPkName (Impl.SlhDsa.X86.Verify.xmssPk p f)) := by
  have hS := hP.sp
  have hoff : p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
    have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d from hj)
    rw [Nat.succ_mul] at this; have := hS.len; omega
  have eM : Layout.oMsg = 30496 := rfl
  have hn := hP.n32
  refine Piece.callWith hv.1 hv.2.1 hsp (by decide) (by decide)
    (fun s₀ => rdC s₀ (p.n + p.forsSigLen + j * p.xmssSigLen) p.xmssSigLen) wrC
    (fun s₀ s h₀ h => ?_) (fun s₀ s h₀ h => ⟨?_, (ccov h₀ h.li.kc hoff).1, (ccov h₀ h.li.kc hoff).2⟩)
    (fun s₀ s₀' s s' h₀ h₀' hq h h' => ?_) (fun s₀ s s' h₀ h e₁ e₂ e₃ _ hs₂ => ?_)
  · rw [h.li.kc.ctx.espNat h₀.1]; have := h₀.1.sp; have := vstk_ge p; simp only [List.length_cons, List.length_nil]; omega
  · have cf := cf_of h₀.1 h.li.kc (rdC s₀ (p.n + p.forsSigLen + j * p.xmssSigLen) p.xmssSigLen) (wrC s₀)
    refine ⟨cregions h₀ cf hstk hS.x0 hoff h.eax rfl rfl, ⟨seedB p s₀, layerTree j (htAt p s₀ j).2.1,
      c_env h₀.1 h.li.kc cf h.lA h.lB⟩, ?_⟩
    rw [cf.a1, h.ecx, ofNat_toNat32 (lb32 hP h.li.lb)]; exact h.li.lb
  · have cf := cf_of h₀.1 h.li.kc (rdC s₀ (p.n + p.forsSigLen + j * p.xmssSigLen) p.xmssSigLen) (wrC s₀)
    have cf' := cf_of h₀'.1 h'.li.kc (rdC s₀ (p.n + p.forsSigLen + j * p.xmssSigLen) p.xmssSigLen) (wrC s₀)
    have e5 := hq.args 5 (by decide)
    have e7 := hq.args 7 (by decide)
    obtain ⟨-, -, -, es⟩ := hq.vals h₀ h₀'
    have eh := hq.htEq h₀ h₀' j
    refine ⟨by simp only [rdC, sigP, E1, hq.esp, e5], by simp only [wrC, SA, e7],
      by rw [h.li.kc.ctx.sp, h'.li.kc.ctx.sp, hq.esp], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cf.ebx, cf'.ebx, e7]
    · rw [cf.esp, cf'.esp]; simp only [E1, hq.esp]
    · rw [cf.a0, cf'.a0, h.eax, h'.eax, e5]
    · rw [cf.a1, cf'.a1, h.ecx, h'.ecx, eh]
    · rw [c_sig h₀ h.li.kc cf hS.x0 hoff h.eax, c_sig h₀' h'.li.kc cf' hS.x0 hoff h'.eax, es]
    · rw [c_scrA cf, c_scrA cf', c_keep h₀.1 cf (by omega), c_keep h₀'.1 cf' (by omega), h.li.msg, h'.li.msg, eh]
  · obtain ⟨s₂, F2, hpost⟩ := hs₂
    have cf := cf_of h₀.1 h.li.kc (rdC s₀ (p.n + p.forsSigLen + j * p.xmssSigLen) p.xmssSigLen) (wrC s₀)
    obtain ⟨-, hmsg, hF⟩ := hpost (seedB p s₀) (layerTree j (htAt p s₀ j).2.1) (c_env h₀.1 h.li.kc cf h.lA h.lB)
    rw [c_scrA cf] at hF hmsg
    obtain ⟨k', -, keep2, keepW⟩ := c_after h₀.1 h.li.kc cf hstk e₁ e₂ e₃ hF F2
    refine ⟨k', by rw [keepW (pv (by decide))]; exact h.li.v0, by rw [keepW (pv (by decide))]; exact h.li.v1,
      h.li.tb, ?_, by rw [e₃ .esi (by decide)]; exact h.li.esi, by rw [e₃ .edi (by decide)]; exact h.li.edi⟩
    rw [keep2 (by omega), hmsg, c_sig h₀ h.li.kc cf hS.x0 hoff h.eax, c_keep h₀.1 cf (by omega), h.li.msg,
      cf.a1, h.ecx, ofNat_toNat32 (lb32 hP h.li.lb), htAt_succ]
    dsimp only [htStep]
    rw [chunk_eq]

theorem ne_cmp {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 32) :
    (!(BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0)) = decide (a < b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0 := by
      intro e
      rw [BitVec.sub_eq_iff_eq_add] at e
      have := congrArg BitVec.toNat (e.trans (BitVec.zero_add _))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at this
      exact h this
    simpa [show a < b by omega] using hne

abbrev l3I (p : Params) : List Instr :=
  Impl.SlhDsa.X86.Shake.nextIdx p ++ [.alu .add .edi (.imm (BitVec.ofNat 32 p.xmssSigLen)), .alu .add .esi (.imm 1),
    .alu .cmp .esi (.imm (BitVec.ofNat 32 p.d))]

theorem l3_wp (hP : PSV p) {s₀ : State} (he : Ent p s₀) {j : Nat} (hj : j < p.d) {s : State} (h : X1 p j s₀ s) :
    WP isa (.block (l3I p)) s fun t => LI p (j + 1) s₀ t ∧ isa.eval .ne t = some (decide (j + 1 < p.d)) := by
  have hn := hP.n32
  have hd := hP.sp.d22
  have eM : Layout.oMsg = 30496 := rfl
  have eT : (htAt p s₀ (j + 1)).2.1 = (htAt p s₀ j).2.1 >>> p.hp := by rw [htAt_succ]; rfl
  have eL : (htAt p s₀ (j + 1)).2.2 = (htAt p s₀ j).2.1 % 2 ^ p.hp := by rw [htAt_succ]; rfl
  refine next_wp he hP h.kc h.tb h.v0 h.v1 fun t₁ k₁ g₁ f₁ v0 v1 v2 => ?_
  refine wp_addi fun t₂ u₂ => ?_
  refine wp_addi fun t₃ u₃ => ?_
  refine wp_cmpi fun t₄ u₄ _ hz => ?_
  have hm : t₄.mem = t₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
  have esi : t₄.gpr .esi = BitVec.ofNat 32 (j + 1) := by
    rw [u₄.gpr, u₃.gpr, u₂.other _ (by decide), g₁ _ (by decide) (by decide) (by decide), h.esi, BitVec.ofNat_add]
    rfl
  refine WP.block_nil ⟨⟨k₁.regs (by rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide)])
    (by rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide)]) (by rw [u₄.rd, u₃.rd, u₂.rd])
    (by rw [u₄.wr, u₃.wr, u₂.wr]) hm, ?_, ?_, ?_, ?_, ?_, ?_, esi, ?_⟩, ?_⟩
  · rw [hm, v0, eT]
  · rw [hm, v1, eT]
  · rw [hm, v2, eL]
  · rw [eT, Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h.tb
  · rw [eL]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [hm, Proof.MlKem.bytesAt_frame f₁ (one (Offset.disjoint _ (by omega) (by omega) (by omega))) (by omega)]
    exact h.msg
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.gpr, g₁ _ (by decide) (by decide) (by decide), h.edi, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.succ_mul, ← Nat.add_assoc]
  · show t₄.zf.map (!·) = _
    rw [hz, Option.map_some, u₃.gpr, u₂.other _ (by decide), g₁ _ (by decide) (by decide) (by decide), h.esi,
      show BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) by rw [BitVec.ofNat_add]; rfl, ne_cmp hj (by omega)]

theorem l3_piece (hP : PSV p) {j : Nat} (hj : j < p.d) :
    Piece (BPre p) (VPub p) (X1 p j) (fun s₀ s => LI p (j + 1) s₀ s ∧ isa.eval .ne s = some (decide (j + 1 < p.d)))
      (.block (l3I p)) := by
  refine pieceSse [.esp, .ebx] (hc := .block [] 1024) (fun s₀ s h₀ h => l3_wp hP h₀.1 hj h)
    (fun _ _ _ _ _ _ hq h h' => kc_regs hq h.kc h'.kc) ?_
  rcases hP with (rfl | rfl | rfl) | rfl <;> taint_decide

theorem layer_piece (hP : PSV p) {j : Nat} (hj : j < p.d) {f : Impl.SlhDsa.X86.Shake.Fns}
    {g : Impl.SlhDsa.X86.Verify.VFns}
    {stk : Nat} (hstk : stk + 28 ≤ vstk p) (hv : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p stk))
    (hsp : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) (hsu : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ stk) :
    Piece (BPre p) (VPub p) (LI p j) (fun s₀ s => LI p (j + 1) s₀ s ∧ isa.eval .ne s = some (decide (j + 1 < p.d)))
      (Impl.SlhDsa.X86.Verify.layerBody p f g) :=
  Piece.seq (l1_piece hP hj) (Piece.seq (xmss_piece hP hj hstk hv hsp hsu) (l3_piece hP hj))

theorem loop_piece (hP : PSV p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    {stk : Nat} (hstk : stk + 28 ≤ vstk p) (hv : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p stk))
    (hsp : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) (hsu : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ stk) :
    Piece (BPre p) (VPub p) (LI p 0) (LI p p.d) (.loop (Impl.SlhDsa.X86.Verify.layerBody p f g) .ne) :=
  Piece.loop (fun k => LI p k) hP.sp.d1 fun _ hk => layer_piece hP hk hstk hv hsp hsu

/-! ## The comparison -/

theorem beq_dec (a b : List Byte) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem cmp_piece (hP : PSV p) :
    Piece (BPre p) (VPub p) (LI p p.d) (fun s₀ s => KC p s₀ s ∧ s.zf = some (vOk p s₀)) (.block (cmpI p)) := by
  refine pieceSse [.esp, .ebx] (hc := .block [] 1024)
    (fun s₀ s h₀ h => (cmp_wp h₀.1 h.kc).mono fun t ⟨k, _, _, hz⟩ => ⟨k, ?_⟩)
    (fun _ _ _ _ _ _ hq h h' => kc_regs hq h.kc h'.kc) ?_
  · rw [hz, h.msg, h.kc.root, vOk, beq_dec]
  · rcases hP with (rfl | rfl | rfl) | rfl <;> taint_decide

/-- The tail's result. -/
def TP (p : Params) (s₀ s : State) : Prop := KC p s₀ s ∧ s.gpr .eax = if vOk p s₀ then 1 else 0

theorem movr_piece (v : BitVec 32) (b : Bool) (hv : v = if b then 1 else 0)
    (ht : (VG.X86.sseTaint.check (τr []) (.block [.mov .eax (.imm v)]) (.block [] 1024)).isSome = true) :
    Piece (BPre p) (VPub p) (fun s₀ s => (KC p s₀ s ∧ s.zf = some (vOk p s₀)) ∧ vOk p s₀ = b) (TP p)
      (.block [.mov .eax (.imm v)]) := by
  refine pieceSse [] (hc := .block [] 1024) (fun s₀ s _ ⟨⟨k, _⟩, hb⟩ => wp_movi fun t u => WP.block_nil
    ⟨k.regs (u.other _ (by decide)) (u.other _ (by decide)) u.rd u.wr u.mem, by rw [u.gpr, hb, hv]⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr) ht

theorem fin_piece :
    Piece (BPre p) (VPub p) (fun s₀ s => KC p s₀ s ∧ s.zf = some (vOk p s₀)) (TP p)
      (.ite .e (.block [.mov .eax (.imm 1)]) (.block [.mov .eax (.imm 0)])) :=
  Piece.ite (vOk p) (fun _ _ _ h => h.2) (fun _ _ h₀ h₀' hq => hq.vOkEq h₀ h₀')
    (movr_piece 1 true rfl (by taint_decide)) (movr_piece 0 false rfl (by taint_decide))

/-- What follows the digest. -/
theorem tail_piece (hP : PSV p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    {stk : Nat} (hstk : stk + 28 ≤ vstk p)
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk p f) (forsPkContract p stk))
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) ≤ stk)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p stk))
    (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ stk) :
    Piece (BPre p) (VPub p)
      (fun s₀ s => KC p s₀ s ∧ bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = digOf p s₀) (TP p)
      (Impl.SlhDsa.X86.Verify.verifyTail p f g) :=
  Piece.seq (d1_piece hP) (Piece.seq (fors_piece hP hstk hvF hspF hsuF) (Piece.seq (d3_piece hP)
    (Piece.seq (loop_piece hP hstk hvX hspX hsuX) (Piece.seq (cmp_piece hP) fin_piece))))

end Layers

end VG.Proof.SlhDsa.X86.VerifyTop
