module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignCtx
public import VerifiedGarbage.Proof.SlhDsa.X86.SignKeccak
public import VerifiedGarbage.Proof.MlKem.X86.CallRet
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Sha3.X86.Stream.Absorb
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: calls in the body

Untrusted: everything here is checked by Lean. In the leaf's body (`Ctx`):
the moves of a call's arguments, checked by the taint analysis from `esp`
and `ebx` (`setArgs_piece`), and a call with them (`argsRet_piece`,
`argsWith_piece`), constant time when correctness determines its arguments
from public data; the calls of `vg_keccak_absorb` (keeping the position it
returns in `eax`), `vg_keccak_pad` and `vg_keccak_squeeze` on the state at
`oStream` with their working space at `oSigTmp` (`kabs_piece`, `kpad_piece`,
`ksqz_piece`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86
open VG.Spec.SlhDsa (Params)
open VG.Spec.Sha3 (bytesAt stateAt rates absorb pad squeezeFrom Repr)
open VG.Proof.Sha3.X86 (reg32)
open VG.Proof.MlKem.X86 (Piece P0 E0 KBufs Within absorb_stack pad_stack squeeze_stack absorb_nosp pad_nosp
  squeeze_nosp)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (Arg rs6 rs5 setArgs)

/-! ## Where the sponge works -/

section
variable (s₀ : State)

abbrev ST32 : BitVec 32 := arg s₀ 7 + BitVec.ofNat 32 Layout.oStream
abbrev KS32 : BitVec 32 := arg s₀ 7 + BitVec.ofNat 32 Impl.SlhDsa.X86.Shake.oKs
abbrev ST : Addr := at' (SA s₀) Layout.oStream
abbrev KS : Addr := at' (SA s₀) Impl.SlhDsa.X86.Shake.oKs

end

section
variable {p : Params} {stack : Nat} {s₀ : State}

theorem scr_ea (he : Ent p stack s₀) {o : Nat} (ho : o < scrLen) :
    (arg s₀ 7 + BitVec.ofNat 32 o).setWidth 64 = at' (SA s₀) o :=
  Proof.MlKem.X86.ea_off (by have := he.nScr; omega_arith)

theorem scr_toNat (he : Ent p stack s₀) {o : Nat} (ho : o < scrLen) :
    (arg s₀ 7 + BitVec.ofNat 32 o).toNat = (arg s₀ 7).toNat + o := by
  have := he.nScr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_arith),
    Nat.mod_eq_of_lt (by omega_arith)]

theorem regST (he : Ent p stack s₀) : reg32 (ST32 s₀) 200 = ⟨ST s₀, 200⟩ := by
  show (⟨_, 200⟩ : Region) = _; rw [scr_ea he (by decide)]
theorem regKS (he : Ent p stack s₀) : reg32 (KS32 s₀) 640 = ⟨KS s₀, 640⟩ := by
  show (⟨_, 640⟩ : Region) = _; rw [scr_ea he (by decide)]

theorem e40 (he : Ent p stack s₀) : 40 ≤ (E1 s₀).toNat := by
  rw [he.e1]; have := he.sp; have := he.st; omega_arith

/-- The stack a call uses lies in `STK`. -/
theorem kb_stk (he : Ent p stack s₀) {a : Nat} (ha : a + 16 ≤ stack) : Region.Sub (below (E1 s₀) a) (STK stack s₀) :=
  below_sub (by omega_arith) (by rw [he.e1]; have := he.sp; omega_arith)

theorem st_free (hn : p.n ≤ 32) : Free p stack s₀ ⟨ST s₀, 200⟩ := free_off hn (freeO_high hn (by decide) (by decide))
theorem ks_free (hn : p.n ≤ 32) : Free p stack s₀ ⟨KS s₀, 640⟩ := free_off hn (freeO_high hn (by decide) (by decide))
theorem stkb_free (he : Ent p stack s₀) {a : Nat} (ha : a + 16 ≤ stack) : Free p stack s₀ (below (E1 s₀) a) :=
  .inr (.inl (kb_stk he ha))

theorem st_ks : Region.Disjoint ⟨ST s₀, 200⟩ ⟨KS s₀, 640⟩ :=
  Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)

theorem kbufs (he : Ent p stack s₀) : KBufs (E1 s₀) (ST32 s₀) (KS32 s₀) := by
  have := he.nScr
  have : scrLen = 65536 := rfl
  have : Layout.oStream = 30560 := rfl
  have : Impl.SlhDsa.X86.Shake.oKs = 32160 := rfl
  refine ⟨e40 he, by rw [scr_toNat he (by decide)]; omega_arith, by rw [scr_toNat he (by decide)]; omega_arith, ?_,
    ?_, ?_⟩
  · rw [regST he, regKS he]; exact st_ks
  · rw [regST he]; exact (he.stk_sc.sub_left (kb_stk he (by have := he.st; omega_arith))).sub_right
      (Ent.scr_sub (by decide))
  · rw [regKS he]; exact (he.stk_sc.sub_left (kb_stk he (by have := he.st; omega_arith))).sub_right
      (Ent.scr_sub (by decide))

/-- A part of `scratch` within the body's regions. -/
theorem withinScr {t : State} (hc : Ctx p stack s₀ t) (he : Ent p stack s₀) {o l : Nat} (hl : o + l ≤ scrLen) :
    Within ⟨at' (SA s₀) o, l⟩ t.wr :=
  ⟨SC s₀, by rw [hc.wr, he.pre.wr]; simp, o, rfl, hl⟩

theorem withinScr' {t : State} (hc : Ctx p stack s₀ t) (he : Ent p stack s₀) {o l : Nat} (hl : o + l ≤ scrLen) :
    Within ⟨at' (SA s₀) o, l⟩ (t.rd ++ t.wr) := by
  obtain ⟨r, hr, h⟩ := withinScr hc he hl
  exact ⟨r, List.mem_append_right _ hr, h⟩

end

/-! ## Moves and calls, as pieces -/

section
variable {p : Params} {stack : Nat} {A B : State → State → Prop}

/-- The moves of a call's arguments. -/
theorem setArgs_piece (as : List (Reg × Arg)) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs as)) ht).isSome = true)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s) (hok : argsOk as = true) :
    Piece (Ent p stack) (SPub p) A (fun s₀ s₁ => ∃ s, A s₀ s ∧ SetPost as s s₁) (.block (setArgs as)) :=
  pieceSse [.esp, .ebx] (fun s₀ s h₀ ha => by
      have h := hA s₀ s h₀ ha
      exact (setArgs_ok as hok s (h.aOk h₀)).mono fun s₁ h₁ => ⟨s, ha, h₁⟩)
    (fun s₀ s₀' s s' h₀ h₀' hq ha ha' r hr => by
      have h := hA s₀ s h₀ ha
      have h' := hA s₀' s' h₀' ha'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.esp, h'.esp, E1, E1, E0, E0, hq.esp]
      · rw [h.ebx, h'.ebx, hq.args 7 (by decide)]) tt

/-- `ebx` back at `scratch` (`unKs`), after a call that took the sponge's
working space in it: the context holds again, with memory and the other
registers as they were. -/
theorem unKs_piece
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → s.gpr .ebx = KS32 s₀ ∧ Ctx p stack s₀ (s.setReg .ebx (arg s₀ 7)))
    (hQ : ∀ s₀ s s', Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s' → s'.mem = s.mem →
      (∀ r, r ≠ .ebx → s'.gpr r = s.gpr r) → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (.block Impl.SlhDsa.X86.Shake.unKs) :=
  pieceSse [.ebx] (fun s₀ s h₀ ha => by
      obtain ⟨hb, hc⟩ := hA s₀ s h₀ ha
      refine Wp.wp_subi fun s₁ u _ _ => WP.block_nil ?_
      refine hQ s₀ s s₁ h₀ ha (hc.regs (by rw [u.rd]; rfl) (by rw [u.wr]; rfl) (by rw [u.mem]; rfl)
        (by rw [u.other _ (by decide)]; rfl) ?_) u.mem fun r hr => u.other r hr
      rw [u.gpr, hb, KS32, BitVec.add_sub_cancel]; rfl)
    (fun s₀ s₀' s s' h₀ h₀' hq ha ha' r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [(hA s₀ s h₀ ha).1, (hA s₀' s' h₀' ha').1, KS32, KS32, hq.args 7 (by decide)]) (hc := .block [] 1024) rfl

/-- A call of verified code, returning a value in `eax`, with the arguments `as`. -/
theorem argsRet_piece {as : List (Reg × Arg)} {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : NoSp c) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs as)) ht).isSome = true)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s) (hok : argsOk as = true)
    (rd wr : State → List Region)
    (hrw : ∀ s₀ s₀', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → rd s₀ = rd s₀' ∧ wr s₀ = wr s₀')
    (hd : ∀ s₀, Ent p stack s₀ → 4 * rs.length + stackUse c + 4 ≤ (E1 s₀).toNat)
    (hk : ∀ s₀ s s₁, Ent p stack s₀ → A s₀ s → SetPost as s s₁ → CallPre k rs (rd s₀) (wr s₀) s₁)
    (hkp : ∀ s₀ s₀' s s' s₁ s₁', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → A s₀ s → A s₀' s' →
      SetPost as s s₁ → SetPost as s' s₁' →
      k.pub ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀))
        ((pushed rs s₁').callEntry.withRegions (rd s₀) (wr s₀)))
    (hQ : ∀ s₀ s s₁ s', Ent p stack s₀ → A s₀ s → SetPost as s s₁ → s'.rd = s₁.rd → s'.wr = s₁.wr →
      (∀ r ∈ calleeSaved, s'.gpr r = s₁.gpr r) →
      Frame (wr s₀ ++ [below (s₁.gpr .esp) (4 * rs.length + stackUse c + 4)]) s₁.mem s'.mem →
      (∃ s₂ : State, Frame [below (s₁.gpr .esp) (4 * rs.length)] s₂.mem s'.mem ∧ s₂.gpr .eax = s'.gpr .eax ∧
        k.post ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀)) s₂) → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (.seq (.block (setArgs as)) (Impl.MlKem.X86.callRet rs n c)) := by
  refine Piece.seq (setArgs_piece as tt hA hok) (Piece.callRet hv hct hsp hne hrs rd wr ?_ ?_ ?_ ?_)
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    rw [hs.esp hok, (hA s₀ s h₀ ha).esp]
    exact hd s₀ h₀
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    exact hk s₀ s s₁ h₀ ha hs
  · rintro s₀ s₀' s₁ s₁' h₀ h₀' hq ⟨s, ha, hs⟩ ⟨s', ha', hs'⟩
    obtain ⟨e₁, e₂⟩ := hrw s₀ s₀' h₀ h₀' hq
    refine ⟨e₁, e₂, ?_, hkp s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs'⟩
    rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).esp, (hA s₀' s' h₀' ha').esp, E1, E1, E0, E0, hq.esp]
  · rintro s₀ s₁ s' h₀ ⟨s, ha, hs⟩ e₁ e₂ e₃ fr post
    exact hQ s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post

/-- A call of verified code, popping its frame into `eax`, with the arguments `as`. -/
theorem argsWith_piece {as : List (Reg × Arg)} {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : NoSp c) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs as)) ht).isSome = true)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s) (hok : argsOk as = true)
    (rd wr : State → List Region)
    (hrw : ∀ s₀ s₀', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → rd s₀ = rd s₀' ∧ wr s₀ = wr s₀')
    (hd : ∀ s₀, Ent p stack s₀ → 4 * rs.length + stackUse c + 4 ≤ (E1 s₀).toNat)
    (hk : ∀ s₀ s s₁, Ent p stack s₀ → A s₀ s → SetPost as s s₁ → CallPre k rs (rd s₀) (wr s₀) s₁)
    (hkp : ∀ s₀ s₀' s s' s₁ s₁', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → A s₀ s → A s₀' s' →
      SetPost as s s₁ → SetPost as s' s₁' →
      k.pub ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀))
        ((pushed rs s₁').callEntry.withRegions (rd s₀) (wr s₀)))
    (hQ : ∀ s₀ s s₁ s', Ent p stack s₀ → A s₀ s → SetPost as s s₁ → s'.rd = s₁.rd → s'.wr = s₁.wr →
      (∀ r ∈ calleeSaved, s'.gpr r = s₁.gpr r) →
      Frame (wr s₀ ++ [below (s₁.gpr .esp) (4 * rs.length + stackUse c + 4)]) s₁.mem s'.mem →
      (∃ s₂ : State, Frame [below (s₁.gpr .esp) (4 * rs.length)] s₂.mem s'.mem ∧
        k.post ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀)) s₂) → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (.seq (.block (setArgs as)) (Impl.MlKem.X86.callWith rs n c)) := by
  refine Piece.seq (setArgs_piece as tt hA hok) (Piece.callWith hv hct hsp hne hrs rd wr ?_ ?_ ?_ ?_)
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    rw [hs.esp hok, (hA s₀ s h₀ ha).esp]
    exact hd s₀ h₀
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    exact hk s₀ s s₁ h₀ ha hs
  · rintro s₀ s₀' s₁ s₁' h₀ h₀' hq ⟨s, ha, hs⟩ ⟨s', ha', hs'⟩
    obtain ⟨e₁, e₂⟩ := hrw s₀ s₀' h₀ h₀' hq
    refine ⟨e₁, e₂, ?_, hkp s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs'⟩
    rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).esp, (hA s₀' s' h₀' ha').esp, E1, E1, E0, E0, hq.esp]
  · rintro s₀ s₁ s' h₀ ⟨s, ha, hs⟩ e₁ e₂ e₃ fr post
    exact hQ s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post

end

end VG.Proof.SlhDsa.X86.Sign
