module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignIdx
public import VerifiedGarbage.Proof.SlhDsa.X86.SignCall
public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Proof.Framework.X86.CallWith
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.MlKem.X86.Piece
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Inline
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem

-- separate module: the calls' geometry in `scratch` and the signature, built in parallel with the hashes

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the calls of `forsSign` and `xmssTree`

Untrusted: everything here is checked by Lean. In the leaf's body (`Ctx`), a
call with `ecx` and `eax` pushed (`callWith [ecx, eax]`): the callee's entry
state (`cT`), which sees `scratch` and the `l` bytes of the signature at `d`
(`wrT`), and its two arguments (`rdT`); its `Regions` (`cT_regions`); the
parts of `scratch` callees change, by offset (`changesO`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (P0 E0 Piece)

section
variable (s₀ : State)

/-- The callee's readable region (its two arguments) and writable ones
(`scratch`, and the `l` bytes of the signature at `d`). -/
abbrev rdT : List Region := [below (E1 s₀) 8]
abbrev wrT (d l : Nat) : List Region := [⟨SA s₀, scratchLen⟩, ⟨SIGA s₀ + BitVec.ofNat 64 d, l⟩]
/-- The callee's entry state. -/
abbrev cT (d l : Nat) (s : State) : State := (pushed [.ecx, .eax] s).callEntry.withRegions (rdT s₀) (wrT s₀ d l)

end

/-! ## The scratch's regions the callees change, by offset -/

/-- `changes`, by offset and length. -/
def changesO (n : Nat) : List (Nat × Nat) :=
  [(0, 1600), (2368, 32), (Layout.oVars, 384), (Layout.oFrame 4, 256)] ++
  (List.range 4).flatMap (fun k =>
    [(Layout.laneA k + n + 16, Layout.strideA - n - 16), (Layout.laneB k + n + 16, Layout.strideB - n - 16)]) ++
  [(Layout.oDigits, 128), (Layout.oN, 32 * Layout.nodeSlots), (Layout.oRoots, 1024), (Layout.oMsg, 64),
    (Layout.oFidx, 320), (Layout.oKeccak, 512)]

theorem changes_eq (p : Params) (S : Addr) :
    changes p S = (changesO p.n).map fun q => (⟨at' S q.1, q.2⟩ : Region) := by
  simp only [changes, changesO, List.map_append, List.map_cons, List.map_nil, List.map_flatMap]
  rw [show at' S 0 = S from BitVec.add_zero S]

theorem changesO_free {p : Params} (hP : PF p) : ∀ q ∈ changesO p.n, FreeO p.n q.1 q.2 := by
  rcases hP.n with h | h <;> rw [h] <;> decide

/-- No callee changes frame 3's variables (`VARS`). -/
theorem changesO_vars {p : Params} (hP : PF p) : ∀ q ∈ changesO p.n, q.1 + q.2 ≤ 2784 ∨ 2808 ≤ q.1 := by
  rcases hP.n with h | h <;> rw [h] <;> decide

/-- Nor the digest. -/
theorem changesO_dig {p : Params} (hP : PF p) :
    ∀ q ∈ changesO p.n, q.1 + q.2 ≤ Layout.oDigest ∨ Layout.oDigest + 64 ≤ q.1 := by
  rcases hP.n with h | h <;> rw [h] <;> decide

theorem changesO_le {p : Params} (hP : PF p) : ∀ q ∈ changesO p.n, q.1 + q.2 ≤ 65536 := by
  rcases hP.n with h | h <;> rw [h] <;> decide

/-! ## The callee's entry state -/

section
variable {p : Params} {stack : Nat} {s₀ s : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ s) {d l : Nat}
include he hc

theorem cT_fit : 4 * [Reg.ecx, .eax].length + 4 ≤ (s.gpr .esp).toNat := by
  rw [hc.esp]; have := e40 he; simp only [List.length_cons, List.length_nil]; omega_arith

omit he in
theorem cT_esp : (cT s₀ d l s).gpr .esp = E1 s₀ - BitVec.ofNat 32 12 := by
  rw [State.withRegions_gpr, callEntry_esp', hc.esp]; rfl

omit he in
theorem cT_ebx : (cT s₀ d l s).gpr .ebx = arg s₀ 7 := by
  rw [State.withRegions_gpr, callEntry_gpr' _ _ (by decide), hc.ebx]

theorem cT_arg0 : arg (cT s₀ d l s) 0 = s.gpr .eax := by
  rw [arg_withRegions, callEntry_arg (cT_fit he hc) (by decide) (i := 0) (by decide)]; rfl

theorem cT_arg1 : arg (cT s₀ d l s) 1 = s.gpr .ecx := by
  rw [arg_withRegions, callEntry_arg (cT_fit he hc) (by decide) (i := 1) (by decide)]; rfl

theorem cT_mem : Frame [below (E1 s₀) 12] s.mem (cT s₀ d l s).mem := by
  have h := callEntry_frame (cT_fit he hc) (by decide : Reg.esp ∉ [Reg.ecx, .eax])
  rw [hc.esp] at h
  exact h

omit he in
theorem cT_args : argsR (cT s₀ d l s) 2 = below (E1 s₀) 8 := by
  show (⟨argAddr _ 0, 4 * 2⟩ : Region) = _
  rw [argAddr_withRegions, callEntry_argAddr0, hc.esp]; rfl

omit he in
theorem cT_ret : retR (cT s₀ d l s) = ⟨(E1 s₀ - BitVec.ofNat 32 12).setWidth 64, 4⟩ := by
  show (⟨((cT s₀ d l s).gpr .esp).setWidth 64, 4⟩ : Region) = _; rw [cT_esp hc]

omit he in
theorem cT_scrA : scrA (cT s₀ d l s) = SA s₀ := by
  show ((cT s₀ d l s).gpr .ebx).setWidth 64 = _; rw [cT_ebx hc]

end

/-! ## Its regions -/

section
variable {p : Params} {stack : Nat} {s₀ : State} (he : Ent p stack s₀)
include he

theorem sig_toNat {d : Nat} (hd : d ≤ p.sigLen) : (SIGA s₀ + BitVec.ofNat 64 d).toNat = (arg s₀ 6).toNat + d := by
  have := he.nSig
  have h6 := (arg s₀ 6).isLt
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := (arg s₀ 6).toNat) (by omega_arith),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]

theorem sig32 {d : Nat} (hd : d < p.sigLen) :
    (arg s₀ 6 + BitVec.ofNat 32 d).setWidth 64 = SIGA s₀ + BitVec.ofNat 64 d :=
  Proof.MlKem.X86.ea_off (by have := he.nSig; omega_arith)

omit he in
theorem sig_part {d l : Nat} (h : d + l ≤ p.sigLen) : Region.Sub ⟨SIGA s₀ + BitVec.ofNat 64 d, l⟩ (SIG p s₀) :=
  Offset.sub_base _ h

theorem stk12 : Region.Sub (below (E1 s₀) 12) (STK stack s₀) := kb_stk he (by have := he.st; omega_arith)

theorem stkC {stk : Nat} (hst : stk + 28 ≤ stack) :
    Region.Sub (below (E1 s₀ - BitVec.ofNat 32 12) stk) (STK stack s₀) :=
  below_inner (by omega_arith) (by rw [he.e1]; have := he.sp; omega_arith)

theorem retC : Region.Sub ⟨(E1 s₀ - BitVec.ofNat 32 12).setWidth 64, 4⟩ (STK stack s₀) :=
  Ent.sub_of_contains (below_top (by have := he.st; omega_arith) (by rw [he.e1]; have := he.sp; omega_arith)
    (by decide))

theorem e12 : (E1 s₀ - BitVec.ofNat 32 12).toNat = (E1 s₀).toNat - 12 := sub_toNat (by have := e40 he; omega_arith)

/-- The callee's regions. -/
theorem cT_regions {s : State} (hc : Ctx p stack s₀ s) {d l stk : Nat} (hdl : d + l ≤ p.sigLen)
    (hl : 0 < l) (hst : stk + 28 ≤ stack) (heax : s.gpr .eax = arg s₀ 6 + BitVec.ofNat 32 d) :
    Regions 2 stk (cT s₀ d l s) [] ⟨(arg (cT s₀ d l s) 0).setWidth 64, l⟩ := by
  have eO : (arg (cT s₀ d l s) 0).setWidth 64 = SIGA s₀ + BitVec.ofNat 64 d := by
    rw [cT_arg0 he hc, heax]; exact sig32 he (by omega_arith)
  rw [eO]
  have eS : scrR (cT s₀ d l s) = SC s₀ := by
    show (⟨scrA _, scratchLen⟩ : Region) = _; rw [cT_scrA hc]; rfl
  have hE := he.e1
  have hsp := he.sp
  have hst' := he.st
  have hA := he.spA
  have sO := sig_part (s₀ := s₀) hdl
  have sR := retC he
  have sB := stkC he hst
  have sA : Region.Sub (below (E1 s₀) 8) (STK stack s₀) := kb_stk he (by omega_arith)
  have e12' := e12 he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩
  · rw [cT_args hc]; rfl
  · show [(⟨SA s₀, scratchLen⟩ : Region), _] = [(⟨scrA _, scratchLen⟩ : Region), _]; rw [cT_scrA hc]
  · rw [cT_esp hc, e12']; omega_arith
  · rw [cT_esp hc, e12']; omega_arith
  · rw [cT_ebx hc]; exact he.nScr
  · show (SIGA s₀ + BitVec.ofNat 64 d).toNat + l ≤ 2 ^ 32
    rw [sig_toNat he (by omega_arith)]; have := he.nSig; omega_arith
  · rw [cT_scrA hc]
    exact (he.sig_sc.sub_left sO).sub_right (Region.sub_prefix (by decide))
  · rw [cT_args hc, eS]; exact he.stk_sc.sub_left sA
  · rw [cT_args hc]; exact (he.stk_sig.sub_left sA).sub_right sO
  · rw [cT_ret hc, eS]; exact he.stk_sc.sub_left sR
  · rw [cT_ret hc]; exact (he.stk_sig.sub_left sR).sub_right sO
  · rw [cT_esp hc, eS]; exact he.stk_sc.sub_left sB
  · rw [cT_esp hc]; exact (he.stk_sig.sub_left sB).sub_right sO
  · rw [cT_esp hc, cT_args hc]
    have hb : stk + 12 ≤ (E1 s₀).toNat := by omega_arith
    have := (E1 s₀).isLt
    intro x h₁ h₂
    simp only [Region.Contains] at h₁ h₂
    bv_omega

end


/-! ## After the call -/

/-- What a call may change: its frame and return address, the parts of
`scratch` in `changes`, its output, and its stack. -/
abbrev FLT (p : Params) (s₀ : State) (d l stk : Nat) : List Region :=
  below (E1 s₀) 12 :: (changes p (SA s₀) ++ [⟨SIGA s₀ + BitVec.ofNat 64 d, l⟩, below (E1 s₀ - BitVec.ofNat 32 12) stk])

section
variable {p : Params} {stack : Nat} {s₀ : State} (he : Ent p stack s₀) {d l stk : Nat}
include he

/-- The call's frame, from the caller's state to the state it returns in. -/
theorem cT_frame {s s₂ s' : State} (hc : Ctx p stack s₀ s) (heax : s.gpr .eax = arg s₀ 6 + BitVec.ofNat 32 d)
    (hdl : d < p.sigLen)
    (hF : Frame (changes p (scrA (cT s₀ d l s)) ++ [⟨(arg (cT s₀ d l s) 0).setWidth 64, l⟩,
      below ((cT s₀ d l s).gpr .esp) stk]) (cT s₀ d l s).mem s₂.mem)
    (F2 : Frame [below (s.gpr .esp) (4 * [Reg.ecx, .eax].length)] s₂.mem s'.mem) :
    Frame (FLT p s₀ d l stk) s.mem s'.mem := by
  rw [cT_scrA hc, cT_arg0 he hc, heax, sig32 he hdl, cT_esp hc] at hF
  rw [hc.esp] at F2
  refine ((cT_mem he hc).mono fun r hr => ?_).trans ((hF.mono fun r hr => List.mem_cons_of_mem _ hr).trans
    (F2.sub fun r hr => ?_))
  · simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., below_sub (by decide) (by have := e40 he; omega_arith)⟩

theorem flt_free (hP : PF p) (hdl : d + l ≤ p.sigLen) (hst : stk + 28 ≤ stack) :
    ∀ r ∈ FLT p s₀ d l stk, Free p stack s₀ r := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inl (stk12 he))
  rcases List.mem_append.1 hr with hr | hr
  · rw [changes_eq] at hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact free_off hP.n32 (changesO_free hP q hq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr (.inr (sig_part hdl))
    · exact .inr (.inl (stkC he hst))

/-- A part of `scratch` apart from `changes`. -/
theorem flt_scr (hP : PF p) (hdl : d + l ≤ p.sigLen) (hst : stk + 28 ≤ stack) {o k : Nat}
    (hq : ∀ q ∈ changesO p.n, q.1 + q.2 ≤ o ∨ o + k ≤ q.1) (hk : o + k ≤ scrLen) :
    ∀ r ∈ FLT p s₀ d l stk, Region.Disjoint ⟨at' (SA s₀) o, k⟩ r := by
  have hs : scrLen = 65536 := rfl
  have sub := Ent.scr_sub (s₀ := s₀) hk
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact (he.stk_sc.sub_left (stk12 he)).sub_right sub |>.symm
  rcases List.mem_append.1 hr with hr | hr
  · rw [changes_eq] at hr
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hr
    have := changesO_le hP q hq'
    rcases hq q hq' with h | h
    · exact Offset.disjoint _ (.inr h) (by omega_arith) (by omega_arith)
    · exact Offset.disjoint _ (.inl h) (by omega_arith) (by omega_arith)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ((he.sig_sc.sub_left (sig_part hdl)).sub_right sub).symm
    · exact ((he.stk_sc.sub_left (stkC he hst)).sub_right sub).symm

/-- A part of the signature apart from the call's output. -/
theorem flt_sig (hP : PF p) (hdl : d + l ≤ p.sigLen) (hst : stk + 28 ≤ stack) {e k : Nat} (h : e + k ≤ d ∨ d + l ≤ e)
    (hk : e + k ≤ p.sigLen) : ∀ r ∈ FLT p s₀ d l stk, Region.Disjoint ⟨SIGA s₀ + BitVec.ofNat 64 e, k⟩ r := by
  have sub := sig_part (s₀ := s₀) hk
  have hn := he.nSig
  have h6 := (arg s₀ 6).isLt
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ((he.stk_sig.sub_left (stk12 he)).sub_right sub).symm
  rcases List.mem_append.1 hr with hr | hr
  · rw [changes_eq] at hr
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hr
    have := changesO_le hP q hq'
    exact (he.sig_sc.sub_left sub).sub_right (Ent.scr_sub (by have : scrLen = 65536 := rfl; omega_arith))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)
    · exact ((he.stk_sig.sub_left (stkC he hst)).sub_right sub).symm

end


/-! ## A call, as a piece -/

section
variable {p : Params} {stack : Nat}

theorem sc_wr {s₀ s : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ s) : SC s₀ ∈ s.wr := by
  rw [hc.wr, he.pre.wr]; simp

theorem sig_wr {s₀ s : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ s) : SIG p s₀ ∈ s.wr := by
  rw [hc.wr, he.pre.wr]; simp

/-- A call of `c` with the second argument in `ecx` and the first, the
signature at `d`, in `eax`. -/
theorem tcall_piece {A B : State → State → Prop} {n : String} {c : Prog isa} {k : Contract isa} {d l stk : Nat}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : NoSp c) (hsu : stackUse c ≤ stk) (hst : stk + 28 ≤ stack)
    (hdl : d + l ≤ p.sigLen) (hl : 0 < l)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s ∧ s.gpr .eax = arg s₀ 6 + BitVec.ofNat 32 d)
    (hpre : ∀ s₀ s, Ent p stack s₀ → A s₀ s →
      Regions 2 stk (cT s₀ d l s) [] ⟨(arg (cT s₀ d l s) 0).setWidth 64, l⟩ → k.pre (cT s₀ d l s))
    (hpub : ∀ c c' : State, c.gpr .ebx = c'.gpr .ebx → c.gpr .esp = c'.gpr .esp → arg c 0 = arg c' 0 → k.pub c c')
    (hQ : ∀ s₀ s s', Ent p stack s₀ → A s₀ s → s'.rd = s.rd → s'.wr = s.wr →
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      (∃ s₂ : State, Frame [below (s.gpr .esp) (4 * [Reg.ecx, .eax].length)] s₂.mem s'.mem ∧
        k.post (cT s₀ d l s) s₂) → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (Impl.MlKem.X86.callWith [.ecx, .eax] n c) := by
  refine Piece.callWith hv hct hsp (by decide) (by decide) rdT (fun s₀ => wrT s₀ d l) (fun s₀ s h₀ ha => ?_)
    (fun s₀ s h₀ ha => ⟨?_, ?_, ?_⟩) (fun s₀ s₀' s s' h₀ h₀' hq ha ha' => ?_)
    (fun s₀ s s' h₀ ha e₁ e₂ e₃ _ hs₂ => hQ s₀ s s' h₀ ha e₁ e₂ e₃ hs₂)
  · obtain ⟨hc, -⟩ := hA s₀ s h₀ ha
    rw [hc.esp, h₀.e1]; have := h₀.sp; simp only [List.length_cons, List.length_nil]; omega_arith
  · obtain ⟨hc, he⟩ := hA s₀ s h₀ ha
    exact hpre s₀ s h₀ ha (cT_regions h₀ hc hdl hl hst he)
  · obtain ⟨hc, -⟩ := hA s₀ s h₀ ha
    refine Covers.of_sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), 0, ?_, by simp⟩
      rw [hc.esp]; simp
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (sc_wr h₀ hc)), 0, by simp, by show 0 + scratchLen ≤ scrLen; decide⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (sig_wr h₀ hc)), d, rfl, hdl⟩
  · obtain ⟨hc, -⟩ := hA s₀ s h₀ ha
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (sc_wr h₀ hc), 0, by simp, by show 0 + scratchLen ≤ scrLen; decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ (sig_wr h₀ hc), d, rfl, hdl⟩
  · obtain ⟨hc, x⟩ := hA s₀ s h₀ ha
    obtain ⟨hc', x'⟩ := hA s₀' s' h₀' ha'
    have eE : E1 s₀ = E1 s₀' := by simp only [E1, E0, hq.esp]
    have e6 := hq.args 6 (by decide)
    have e7 := hq.args 7 (by decide)
    refine ⟨by simp only [rdT, eE], by simp only [wrT, SA, SIGA, e6, e7], by rw [hc.esp, hc'.esp, eE], ?_⟩
    refine hpub _ _ ?_ ?_ ?_
    · show (cT s₀ d l s).gpr .ebx = (cT s₀' d l s').gpr .ebx; rw [cT_ebx hc, cT_ebx hc', e7]
    · show (cT s₀ d l s).gpr .esp = (cT s₀' d l s').gpr .esp; rw [cT_esp hc, cT_esp hc', eE]
    · show arg (cT s₀ d l s) 0 = arg (cT s₀' d l s') 0; rw [cT_arg0 h₀ hc, cT_arg0 h₀' hc', x, x', e6]

end

end VG.Proof.SlhDsa.X86.Sign
