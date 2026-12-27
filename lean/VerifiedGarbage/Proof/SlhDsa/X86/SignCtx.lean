module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignBase
public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
public import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.MlKem.Mem

/-!
# SLH-DSA on x86 (32-bit), `sign`: where everything is

Untrusted: everything here is checked by Lean. The facts of the parameter
sets the proofs use (`PF`: SHAKE-128s, -128f, -256s and SHA2-128s); a run
from the entry state `s₀`: `scratch` at `SA s₀`, the stack its calls use
below the leaf's frame (`STK`), the signature (`SIG`), the private key
(`SKb`), and the parts of `scratch` that hold what the prologue stores
(`protO0`: the keys, the two bytes `0 ‖ ctx_len`, and `PK.seed` in every
lane), with the table `thash4` reads (`protO`). `Ctx0` is what holds in the
leaf's body after the prologue: the permissions, `esp`, `ebx`, the
arguments, that memory changed only in `scratch`, `STK` and `SIG`, and what
`protO0` holds; `Ctx` is `Ctx0` with the table of the family's `thash4` for
`PK.seed` (nothing for SHAKE, `Ctx0.ctx`; for SHA2 the hash value after
`PK.seed`'s block, which SHA2's signing computes after the prologue). Writes
to `Free0` regions keep `Ctx0` (`Ctx0.keep`), and to `Free` regions `Ctx`
(`Ctx.keep`). The moves of a call's arguments (`setArgs_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (Arg)
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr Only)

/-! ## The parameter sets -/

/-- What the proofs use of SHAKE-128s, SHAKE-128f, SHAKE-256s and SHA2-128s. -/
structure PF (p : Params) : Prop where
  par : X86_64.VerifyTop.VPar p
  n : p.n = 16 ∨ p.n = 32
  sig : p.sigLen ≤ 29792
  sigN : 2 * p.n ≤ p.sigLen
  hp9 : p.hp ≤ 9
  hp3 : p.hp = 9 ∨ p.hp = 3 ∨ p.hp = 8
  tb : 32 < p.h - p.hp
  ti : p.treeIdxLen ≤ 8
  li : p.leafIdxLen ≤ 4
  mdl : p.mdLen + p.treeIdxLen + p.leafIdxLen ≤ p.m
  m64 : p.m ≤ 64
  sl : p.sigLen = p.n + p.forsSigLen + p.d * p.xmssSigLen
  d22 : 1 ≤ p.d ∧ p.d ≤ 22
  fsl0 : 0 < p.forsSigLen
  xsl0 : 0 < p.xmssSigLen

theorem PF.of {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) : PF p := by
  rcases h with rfl | rfl | rfl
  · refine ⟨X86_64.VerifyTop.S6.par (.inl rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide
  · refine ⟨X86_64.VerifyTop.S6.par (.inr (.inl rfl)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;> decide
  · refine ⟨X86_64.VerifyTop.S6.par (.inr (.inr (.inr (.inr (.inl rfl))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `VPar` of SLH-DSA-SHA2-128s. -/
theorem par_sha2 : X86_64.VerifyTop.VPar sha2_128s :=
  ⟨by decide, .inr rfl, rfl, by unfold X86_64.ForsCT.P6; decide, ⟨by decide, .inr rfl, by decide,
    by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem PF.sha2 : PF sha2_128s := by
  refine ⟨par_sha2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem PF.n32 {p : Params} (h : PF p) : p.n ≤ 32 := by rcases h.n with h | h <;> omega
theorem PF.n4 {p : Params} (h : PF p) : p.n % 4 = 0 := by rcases h.n with h | h <;> omega

/-! ## A run -/

section
variable (p : Params) (stack : Nat) (s₀ : State)

/-- `scratch`, as an address, and its region. -/
abbrev SA : Addr := (arg s₀ 7).setWidth 64
abbrev SC : Region := ⟨SA s₀, scrLen⟩
/-- `esp` in the leaf's body. -/
abbrev E1 : BitVec 32 := E0 s₀ - 16
/-- The stack the calls use, below the leaf's frame. -/
abbrev STK : Region := below (E1 s₀) (stack - 16)
/-- The signature. -/
abbrev SIGA : Addr := (arg s₀ 6).setWidth 64
abbrev SIG : Region := ⟨SIGA s₀, p.sigLen⟩
/-- The private key. -/
abbrev SKb : List Byte := bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.skLen
/-- The two bytes `0 ‖ ctx_len`. -/
abbrev hdrB : List Byte := [0, BitVec.ofNat 8 (arg s₀ 4).toNat]

/-- The parts of `scratch`, by offset and length, that hold what the
prologue stores. -/
def protO0 (n : Nat) : List (Nat × Nat) :=
  [(Layout.oKeys, 128), (Impl.SlhDsa.X86.Shake.oHdr, 2)] ++
    (List.range 4).flatMap fun k => [(Layout.laneA k, n), (Layout.laneB k, n)]

/-- Those and the table `thash4` reads (`work[1600..2368)`). -/
def protO (n : Nat) : List (Nat × Nat) := (1600, 768) :: protO0 n

/-- A part of `scratch` apart from the parts `ps`. -/
def FreeOL (ps : List (Nat × Nat)) (o l : Nat) : Prop := o + l ≤ scrLen ∧ ∀ q ∈ ps, o + l ≤ q.1 ∨ q.1 + q.2 ≤ o

instance (ps : List (Nat × Nat)) (o l : Nat) : Decidable (FreeOL ps o l) := by unfold FreeOL; infer_instance

/-- A part of `scratch` apart from `prot`. -/
abbrev FreeO (n o l : Nat) : Prop := FreeOL (protO n) o l

/-- A region in `scratch` apart from the parts `ps`, in `STK`, or in the
signature. -/
def FreeL (ps : List (Nat × Nat)) (r : Region) : Prop :=
  (Region.Sub r (SC s₀) ∧ ∀ q ∈ ps, r.Disjoint ⟨at' (SA s₀) q.1, q.2⟩) ∨
    Region.Sub r (STK stack s₀) ∨ Region.Sub r (SIG p s₀)

/-- A region `Ctx` does not keep: in `scratch` apart from `prot`, in `STK`,
or in the signature. -/
abbrev Free (r : Region) : Prop := FreeL p stack s₀ (protO p.n) r

/-- A region `Ctx0` does not keep: as `Free`, but the table. -/
abbrev Free0 (r : Region) : Prop := FreeL p stack s₀ (protO0 p.n) r

end

/-- The precondition, with `ctx_len < 256`. -/
structure Ent (p : Params) (stack : Nat) (s₀ : State) : Prop where
  pre : SPre p stack s₀
  ctx : (arg s₀ 4).toNat < 256
  st : 64 ≤ stack
  st' : stack ≤ 2 ^ 16

/-- In the leaf's body, after the prologue. -/
structure Ctx0 (p : Params) (stack : Nat) (s₀ t : State) : Prop where
  rd : t.rd = s₀.rd
  wr : t.wr = frameR s₀ :: s₀.wr
  esp : t.gpr .esp = E1 s₀
  ebx : t.gpr .ebx = arg s₀ 7
  args : ∀ i < 8, t.mem.readW (argAddr s₀ i) 32 = arg s₀ i
  fr : Frame [SC s₀, STK stack s₀, SIG p s₀] (P0 s₀).mem t.mem
  keys : ∀ c < 4, bytesAt t.mem (at' (SA s₀) (Layout.oKeys + 32 * c)) p.n = chunk (SKb p s₀) p.n c
  seedA : ∀ k < 4, bytesAt t.mem (at' (SA s₀) (Layout.laneA k)) p.n = chunk (SKb p s₀) p.n 2
  seedB : ∀ k < 4, bytesAt t.mem (at' (SA s₀) (Layout.laneB k)) p.n = chunk (SKb p s₀) p.n 2
  hdr : bytesAt t.mem (at' (SA s₀) Impl.SlhDsa.X86.Shake.oHdr) 2 = hdrB s₀

/-- With the table `thash4` reads for `PK.seed` (for SHA2, the hash value
after its block; for SHAKE, nothing). -/
structure Ctx (p : Params) (stack : Nat) (s₀ t : State) : Prop extends Ctx0 p stack s₀ t where
  tab : (famOf p).Tab (chunk (SKb p s₀) p.n 2) t.mem (SA s₀)

/-- `Ctx0` is `Ctx` for SHAKE. -/
theorem Ctx0.ctx {p : Params} {stack : Nat} {s₀ t : State} (hf : p.family = .shake) (h : Ctx0 p stack s₀ t) :
    Ctx p stack s₀ t :=
  ⟨h, by rw [famOf_shake hf]; trivial⟩

/-! ## The regions -/

namespace Ent

variable {p : Params} {stack : Nat} {s₀ : State} (h : Ent p stack s₀)
include h

theorem sp : stack ≤ (E0 s₀).toNat := h.pre.sp
theorem spA : (E0 s₀).toNat + 36 ≤ 2 ^ 32 := by have := h.pre.spA; omega_arith
theorem nScr : (arg s₀ 7).toNat + scrLen ≤ 2 ^ 32 := h.pre.nScr
theorem nSig : (arg s₀ 6).toNat + p.sigLen ≤ 2 ^ 32 := h.pre.nSig

theorem e1 : (E1 s₀).toNat = (E0 s₀).toNat - 16 := by
  have := h.sp; have := h.st
  exact sub_toNat (by omega_arith)

/-- `STK` lies in the stack the contract gives. -/
theorem stk_sub : Region.Sub (STK stack s₀) (sStk s₀ stack) := by
  have := h.sp; have := h.st
  show Region.Sub (below (E0 s₀ - 16) (stack - 16)) _
  rw [show sStk s₀ stack = below (s₀.gpr .esp) stack by simp only [sStk, below]; rw [Taint.sub_setWidth h.sp]]
  exact below_inner (by omega_arith) (by omega_arith)

/-- The leaf's frame lies in the stack the contract gives. -/
theorem frame_sub : Region.Sub (frameR s₀) (sStk s₀ stack) := by
  have := h.sp; have := h.st
  rw [show sStk s₀ stack = below (s₀.gpr .esp) stack by simp only [sStk, below]; rw [Taint.sub_setWidth h.sp]]
  exact below_sub (by omega_arith) h.sp

theorem stk_sc : (STK stack s₀).Disjoint (SC s₀) := h.pre.kScr.sub_left h.stk_sub
theorem stk_sig : (STK stack s₀).Disjoint (SIG p s₀) := h.pre.kSig.sub_left h.stk_sub
theorem stk_args : (STK stack s₀).Disjoint (sArgs s₀ 32) := h.pre.kArgs.sub_left h.stk_sub
theorem sig_sc : (SIG p s₀).Disjoint (SC s₀) := h.pre.sigScr
theorem sc_args : (SC s₀).Disjoint (sArgs s₀ 32) := h.pre.scrArgs
theorem sig_args : (SIG p s₀).Disjoint (sArgs s₀ 32) := h.pre.sigArgs

omit h in
/-- A part of `scratch`, by offset. -/
theorem scr_sub {o l : Nat} (hl : o + l ≤ scrLen) : Region.Sub ⟨at' (SA s₀) o, l⟩ (SC s₀) :=
  Offset.sub_base _ hl

/-- Argument `i` lies in the arguments. -/
theorem arg_in {i : Nat} (hi : i < 8) : (sArgs s₀ 32).Contains (argAddr s₀ i) 4 := by
  have := h.pre.spA
  show Region.Contains ⟨(s₀.gpr .esp + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64, 32⟩
    ((s₀.gpr .esp + BitVec.ofNat 32 (4 + 4 * i)).setWidth 64) 4
  rw [Proof.MlKem.X86.ea_off (x := s₀.gpr .esp) (d := 4 + 4 * 0) (by omega_arith),
    Proof.MlKem.X86.ea_off (x := s₀.gpr .esp) (d := 4 + 4 * i) (by omega_using [hi, this])]
  exact Offset.contains _ (by omega_using []) (by omega_using [hi]) (by omega_using [this])

omit h in
theorem sub_of_contains {R : Region} {a : Addr} {n : Nat} (hc : R.Contains a n) : Region.Sub ⟨a, n⟩ R :=
  fun x hx => hc.byte (by simp only [Region.Contains] at hx; omega_arith)

/-- A free region is apart from the arguments. -/
theorem free_args {ps : List (Nat × Nat)} {r : Region} (hr : FreeL p stack s₀ ps r) : r.Disjoint (sArgs s₀ 32) := by
  rcases hr with ⟨hs, -⟩ | hs | hs
  · exact h.sc_args.symm.sub_right hs |>.symm
  · exact (h.stk_args.symm.sub_right hs).symm
  · exact (h.sig_args.symm.sub_right hs).symm

/-- A free region is apart from the parts `ps` holds. -/
theorem free_prot {ps : List (Nat × Nat)} {r : Region} (hr : FreeL p stack s₀ ps r) {o l : Nat} (hq : (o, l) ∈ ps)
    (hl : o + l ≤ scrLen) {d k : Nat} (hd : o ≤ d) (hk : d + k ≤ o + l) :
    r.Disjoint ⟨at' (SA s₀) d, k⟩ := by
  have hsub : Region.Sub ⟨at' (SA s₀) d, k⟩ ⟨at' (SA s₀) o, l⟩ := Offset.sub _ hd hk
  rcases hr with ⟨-, hp⟩ | hs | hs
  · exact (hp _ hq).sub_right hsub
  · exact (h.stk_sc.sub_left hs).sub_right (fun x hx => Ent.scr_sub (s₀ := s₀) hl x (hsub x hx))
  · exact (h.sig_sc.sub_left hs).sub_right (fun x hx => Ent.scr_sub (s₀ := s₀) hl x (hsub x hx))

end Ent

/-! ## `Ctx` -/

theorem protO0_mem_keys (n : Nat) : (Layout.oKeys, 128) ∈ protO0 n := by simp [protO0]
theorem protO0_mem_hdr (n : Nat) : (Impl.SlhDsa.X86.Shake.oHdr, 2) ∈ protO0 n := by simp [protO0]
theorem protO0_mem_A (n : Nat) {k : Nat} (hk : k < 4) : (Layout.laneA k, n) ∈ protO0 n := by
  simp only [protO0, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
  exact .inr ⟨k, hk, .inl rfl⟩
theorem protO0_mem_B (n : Nat) {k : Nat} (hk : k < 4) : (Layout.laneB k, n) ∈ protO0 n := by
  simp only [protO0, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
  exact .inr ⟨k, hk, .inr (.inl rfl)⟩
theorem protO_mem_tab (n : Nat) : ((1600 : Nat), (768 : Nat)) ∈ protO n := List.mem_cons_self ..

theorem Ctx.laneA_le {k : Nat} (hk : k < 4) {n : Nat} (hn : n ≤ 32) : Layout.laneA k + n ≤ scrLen := by
  simp only [Layout.laneA, Layout.oA, Layout.strideA, scrLen, scratchWords]; omega_arith
theorem Ctx.laneB_le {k : Nat} (hk : k < 4) {n : Nat} (hn : n ≤ 32) : Layout.laneB k + n ≤ scrLen := by
  simp only [Layout.laneB, Layout.oB, Layout.strideB, scrLen, scratchWords]; omega_arith

/-- `Free` regions are `Free0`. -/
theorem free0_of {p : Params} {stack : Nat} {s₀ : State} {r : Region} (h : Free p stack s₀ r) :
    Free0 p stack s₀ r := by
  rcases h with ⟨hs, hp⟩ | hs | hs
  · exact .inl ⟨hs, fun q hq => hp q (List.mem_cons_of_mem _ hq)⟩
  · exact .inr (.inl hs)
  · exact .inr (.inr hs)

namespace Ctx0

variable {p : Params} {stack : Nat} {s₀ t t' : State}

/-- Code that writes only registers but `esp` and `ebx`. -/
theorem regs (hc : Ctx0 p stack s₀ t) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hm : t'.mem = t.mem)
    (hsp : t'.gpr .esp = t.gpr .esp) (hbx : t'.gpr .ebx = t.gpr .ebx) : Ctx0 p stack s₀ t' :=
  ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.esp, hbx.trans hc.ebx, fun i hi => by rw [hm]; exact hc.args i hi,
    by rw [hm]; exact hc.fr, fun c hc' => by rw [hm]; exact hc.keys c hc', fun k hk => by rw [hm]; exact hc.seedA k hk,
    fun k hk => by rw [hm]; exact hc.seedB k hk, by rw [hm]; exact hc.hdr⟩

/-- Code that writes memory only in `Free0` regions. -/
theorem keep (hc : Ctx0 p stack s₀ t) (he : Ent p stack s₀) (hn : p.n ≤ 32) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.gpr .esp = t.gpr .esp) (hbx : t'.gpr .ebx = t.gpr .ebx) {rs : List Region}
    (hf : Frame rs t.mem t'.mem) (hrs : ∀ r ∈ rs, Free0 p stack s₀ r) : Ctx0 p stack s₀ t' := by
  have kb : ∀ {o l d k : Nat}, (o, l) ∈ protO0 p.n → o + l ≤ scrLen → o ≤ d → d + k ≤ o + l →
      bytesAt t'.mem (at' (SA s₀) d) k = bytesAt t.mem (at' (SA s₀) d) k := fun hq hl hd hk =>
    bytesAt_frame hf (fun r hr => (he.free_prot (hrs r hr) hq hl hd hk).symm)
      (by have : scrLen = 65536 := rfl; omega_arith)
  refine ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.esp, hbx.trans hc.ebx, fun i hi => ?_,
    hc.fr.trans (hf.sub fun r hr => ?_), fun c hc' => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [readW_frame hf fun r hr => ((he.free_args (hrs r hr)).sub_right (Ent.sub_of_contains (he.arg_in hi))).symm]
    exact hc.args i hi
  · rcases hrs r hr with ⟨hs, -⟩ | hs | hs
    · exact ⟨_, List.mem_cons_self .., hs⟩
    · exact ⟨_, by simp, hs⟩
    · exact ⟨_, by simp, hs⟩
  · rw [kb (protO0_mem_keys p.n) (by decide) (by omega_arith) (by omega_arith)]; exact hc.keys c hc'
  · rw [kb (protO0_mem_A p.n hk) (Ctx.laneA_le hk hn) (Nat.le_refl _) (Nat.le_refl _)]; exact hc.seedA k hk
  · rw [kb (protO0_mem_B p.n hk) (Ctx.laneB_le hk hn) (Nat.le_refl _) (Nat.le_refl _)]; exact hc.seedB k hk
  · rw [kb (protO0_mem_hdr p.n) (by decide) (Nat.le_refl _) (Nat.le_refl _)]; exact hc.hdr

end Ctx0

namespace Ctx

variable {p : Params} {stack : Nat} {s₀ t t' : State}

/-- Code that writes only registers but `esp` and `ebx`. -/
theorem regs (hc : Ctx p stack s₀ t) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hm : t'.mem = t.mem)
    (hsp : t'.gpr .esp = t.gpr .esp) (hbx : t'.gpr .ebx = t.gpr .ebx) : Ctx p stack s₀ t' :=
  ⟨hc.toCtx0.regs hrd hwr hm hsp hbx, by rw [hm]; exact hc.tab⟩

/-- Code that writes memory only in free regions. -/
theorem keep (hc : Ctx p stack s₀ t) (he : Ent p stack s₀) (hn : p.n ≤ 32) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.gpr .esp = t.gpr .esp) (hbx : t'.gpr .ebx = t.gpr .ebx) {rs : List Region}
    (hf : Frame rs t.mem t'.mem) (hrs : ∀ r ∈ rs, Free p stack s₀ r) : Ctx p stack s₀ t' :=
  ⟨hc.toCtx0.keep he hn hrd hwr hsp hbx hf fun r hr => free0_of (hrs r hr),
    (famOf p).tab_frame hc.tab hf fun q h₁ h₂ r hr =>
      (he.free_prot (hrs r hr) (protO_mem_tab p.n) (by decide) (d := q) (k := 1) h₁ (by omega_arith)).symm⟩

end Ctx

theorem protO0_le {n : Nat} (hn : n ≤ 32) : ∀ q ∈ protO0 n, q.1 + q.2 ≤ 65536 := by
  intro q hq
  simp only [protO0, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hq
  rcases hq with (rfl | rfl) | ⟨k, hk, rfl | rfl⟩ <;>
    simp only [Layout.oKeys, Impl.SlhDsa.X86.Shake.oHdr, Layout.oVar, Layout.oFrame, Layout.oVars,
      Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB] <;> omega_arith

theorem protO_le {n : Nat} (hn : n ≤ 32) : ∀ q ∈ protO n, q.1 + q.2 ≤ 65536 := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · decide
  · exact protO0_le hn q hq

/-- A part of `scratch` apart from the parts `ps`, by offset. -/
theorem free_offL {p : Params} {stack : Nat} {s₀ : State} {ps : List (Nat × Nat)}
    (hps : ∀ q ∈ ps, q.1 + q.2 ≤ 65536) {o l : Nat} (h : FreeOL ps o l) :
    FreeL p stack s₀ ps ⟨at' (SA s₀) o, l⟩ :=
  .inl ⟨Offset.sub_base _ h.1, fun q hq => Offset.disjoint _ (h.2 q hq)
    (by have := h.1; have : scrLen = 65536 := rfl; omega_arith) (by have := hps q hq; omega_arith)⟩

/-- A part of `scratch` apart from `prot`, by offset. -/
theorem free_off {p : Params} {stack : Nat} {s₀ : State} (hn : p.n ≤ 32) {o l : Nat} (h : FreeO p.n o l) :
    Free p stack s₀ ⟨at' (SA s₀) o, l⟩ :=
  free_offL (protO_le hn) h

/-- A part of `scratch` apart from `prot` but the table, by offset. -/
theorem free_off0 {p : Params} {stack : Nat} {s₀ : State} (hn : p.n ≤ 32) {o l : Nat} (h : FreeOL (protO0 p.n) o l) :
    Free0 p stack s₀ ⟨at' (SA s₀) o, l⟩ :=
  free_offL (protO0_le hn) h

theorem freeO_high {n o l : Nat} (hn : n ≤ 32) (ho : Layout.oN ≤ o) (hl : o + l ≤ 65536) : FreeO n o l := by
  refine ⟨hl, fun q hq => .inr ?_⟩
  have := protO_le hn q hq
  have : Layout.oN = 12640 := rfl
  rcases List.mem_cons.mp hq with rfl | hq
  · show 1600 + 768 ≤ o; omega_arith
  simp only [protO0, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hq
  rcases hq with (rfl | rfl) | ⟨k, hk, rfl | rfl⟩ <;>
    simp only [Layout.oKeys, Impl.SlhDsa.X86.Shake.oHdr, Layout.oVar, Layout.oFrame, Layout.oVars,
      Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB, Layout.oN] at ho ⊢ <;>
    omega_arith

theorem freeO_low {n o l : Nat} (hl : 2368 ≤ o ∧ o + l ≤ Impl.SlhDsa.X86.Shake.oHdr) : FreeO n o l := by
  have hH : Impl.SlhDsa.X86.Shake.oHdr = 2808 := rfl
  refine ⟨by show o + l ≤ 65536; omega_arith, fun q hq => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact .inr (show 1600 + 768 ≤ o by omega_arith)
  refine .inl ?_
  simp only [protO0, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hq
  rcases hq with (rfl | rfl) | ⟨k, hk, rfl | rfl⟩ <;>
    simp only [Layout.oKeys, Impl.SlhDsa.X86.Shake.oHdr, Layout.oVar, Layout.oFrame, Layout.oVars,
      Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB] at hl hH ⊢ <;>
    omega_arith

theorem at_add (S : Addr) (a b : Nat) : at' S (a + b) = at' S a + BitVec.ofNat 64 b := by
  simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The lanes, from `oA` to `oN`. -/
abbrev LANES (s₀ : State) : Region := ⟨at' (SA s₀) Layout.oA, Layout.oN - Layout.oA⟩

/-! ## The arguments of the leaf -/

/-- Argument `i`, as an instruction in the body addresses it. -/
theorem argAt_eq (s₀ : State) (i : Nat) : addr (E1 s₀) (20 + 4 * i) = argAddr s₀ i := by
  show addr (E0 s₀ - 16) _ = _
  rw [← P0_esp]; exact Proof.MlKem.X86.P0_argAddr s₀ i

/-- The arguments are readable in the body. -/
theorem Ctx0.argIn {p : Params} {stack : Nat} {s₀ t : State} (hc : Ctx0 p stack s₀ t) (he : Ent p stack s₀)
    {i : Nat} (hi : i < 8) : InRegions (t.rd ++ t.wr) (addr (t.gpr .esp) (20 + 4 * i)) 4 := by
  rw [hc.esp, argAt_eq, hc.rd, hc.wr]
  refine ⟨sArgs s₀ 32, List.mem_append_right _ (List.mem_cons_of_mem _ ?_), he.arg_in hi⟩
  rw [he.pre.wr]; simp

/-- Argument `i`, read in the body. -/
theorem Ctx0.argV {p : Params} {stack : Nat} {s₀ t : State} (hc : Ctx0 p stack s₀ t) {i : Nat} (hi : i < 8) :
    t.mem.readW (addr (t.gpr .esp) (20 + 4 * i)) 32 = arg s₀ i := by
  rw [hc.esp, argAt_eq]; exact hc.args i hi

/-! ## The moves of a call's arguments -/

/-- The value of an argument in the state `s`. -/
def argVal (s : State) : Arg → BitVec 32
  | .mem m => s.mem.readW (addr (s.gpr m.base) m.disp) 32
  | .scr o => s.gpr .ebx + BitVec.ofNat 32 o
  | .imm v => BitVec.ofNat 32 v
  | .ret => s.gpr .eax

/-- An argument of the function, or none from memory. -/
def argOk : Arg → Bool
  | .mem m => m.base == .esp && decide (m.disp ∈ (List.range 8).map (20 + 4 * ·))
  | _ => true

def isRet : Arg → Bool
  | .ret => true
  | _ => false

/-- The arguments of the function are readable. -/
abbrev AOk (s : State) : Prop := ∀ i < 8, InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) (20 + 4 * i)) 4

theorem only_upd {s s' : State} {d : Reg} {v : BitVec 32} (u : Upd s s' d v) : Only [d] s s' :=
  ⟨fun r hr => u.other r (by simpa using hr), u.mem, u.rd, u.wr⟩

theorem Arg.set_ok (d : Reg) (a : Arg) (ha : argOk a = true) (s : State) (hx : AOk s) :
    WP isa (.block (a.set d)) s fun s1 => s1.gpr d = argVal s a ∧ Only [d] s s1 := by
  cases a with
  | mem m =>
    obtain ⟨b, o⟩ := m
    simp only [argOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_map, List.mem_range] at ha
    obtain ⟨rfl, i, hi, rfl⟩ := ha
    exact wp_ldm (b := .esp) rfl (hx i hi) fun s1 u => WP.block_nil ⟨u.gpr, only_upd u⟩
  | scr o =>
    simp only [Impl.SlhDsa.X86.Shake.Arg.set]
    split
    · rename_i hb
      subst hb
      exact wp_addi fun s1 u1 => WP.block_nil ⟨by rw [u1.gpr]; rfl, only_upd u1⟩
    · refine wp_mov fun s1 u1 => wp_addi fun s2 u2 => WP.block_nil ⟨?_, ?_⟩
      · rw [u2.gpr, u1.gpr]; rfl
      · exact ((only_upd u1).trans (only_upd u2)).mono fun r hr => by simpa using hr
  | imm v => exact wp_movi fun s1 u => WP.block_nil ⟨u.gpr, only_upd u⟩
  | ret => exact wp_mov fun s1 u => WP.block_nil ⟨u.gpr, only_upd u⟩

/-- Distinct registers but `esp`, and `ebx` only last (its argument is then
read from `ebx` before it is written), each argument fit, and `eax` read
only before it is written. -/
def argsOk : List (Reg × Arg) → Bool
  | [] => true
  | (d, a) :: as => argOk a && d != .esp && (d != .ebx || as.isEmpty) &&
      as.all (fun da => da.1 != d && (d != .eax || !isRet da.2)) && argsOk as

/-- No argument goes in `ebx`. -/
def argsNoB (as : List (Reg × Arg)) : Bool := as.all (·.1 != .ebx)

theorem argVal_only {d : Reg} (hd : d ≠ .esp) (hb : d ≠ .ebx) {s s1 : State} (o : Only [d] s s1) (a : Arg)
    (ha : argOk a = true) (hr : d ≠ .eax ∨ isRet a = false) : argVal s1 a = argVal s a := by
  have hsp : s1.gpr .esp = s.gpr .esp := o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hd h.symm)
  have hbx : s1.gpr .ebx = s.gpr .ebx := o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hb h.symm)
  cases a with
  | ret =>
    simp only [isRet, Bool.true_eq_false, or_false] at hr
    exact o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hr h.symm)
  | mem m =>
    obtain ⟨b, o'⟩ := m
    simp only [argOk, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨rfl, -⟩ := ha
    simp only [argVal, hsp, o.mem]
  | _ => simp only [argVal, hbx]

theorem AOk.only {d : Reg} (hd : d ≠ .esp) {s s1 : State} (o : Only [d] s s1) (h : AOk s) : AOk s1 := by
  intro i hi
  rw [o.rd, o.wr, o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hd h.symm)]
  exact h i hi

/-- The moves of the arguments `as`. -/
theorem setArgs_ok : ∀ (as : List (Reg × Arg)), argsOk as = true → ∀ s : State, AOk s →
    WP isa (.block (Impl.SlhDsa.X86.Shake.setArgs as)) s fun s1 =>
      (∀ da ∈ as, s1.gpr da.1 = argVal s da.2) ∧ Only (as.map (·.1)) s s1
  | [], _, s, _ => WP.block_nil ⟨fun _ h => by simp at h, Only.refl _ _⟩
  | (d, a) :: as, h, s, hx => by
    simp only [argsOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨ha, hd⟩, hb⟩, hall⟩, hrest⟩ := h
    have hb' : as ≠ [] → d ≠ .ebx := fun hn e => by
      rcases hb with hb | hb
      · exact hb e
      · exact hn (List.isEmpty_iff.mp hb)
    simp only [Impl.SlhDsa.X86.Shake.setArgs, List.flatMap_cons]
    rw [WP.block_append_iff]
    refine WP.mono (Arg.set_ok d a ha s hx) fun s1 ⟨h1, o1⟩ => ?_
    refine WP.mono (setArgs_ok as hrest s1 (hx.only hd o1)) fun s2 ⟨h2, o2⟩ => ⟨fun da hda => ?_, ?_⟩
    · rcases List.mem_cons.mp hda with rfl | hda
      · rw [o2.gpr _ (fun hm => by
          obtain ⟨x, hx', hx''⟩ := List.mem_map.mp hm
          exact (hall x hx').1 hx''), h1]
      · have hok : argsOk as = true := hrest
        have hda' : argOk da.2 = true := argsOk_arg hok da hda
        rw [h2 da hda, argVal_only hd (hb' (List.ne_nil_of_mem hda)) o1 da.2 hda'
          ((hall da hda).2.elim .inl fun h' => .inr h')]
    · exact (o1.trans o2).mono (by simp)
where
  argsOk_arg : ∀ {as : List (Reg × Arg)}, argsOk as = true → ∀ da ∈ as, argOk da.2 = true
    | [], _, _, h => by simp at h
    | (d, a) :: as, h, da, hda => by
      simp only [argsOk, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hda with rfl | hda
      · exact h.1.1.1.1
      · exact argsOk_arg h.2 da hda

theorem argsOk_regs : ∀ {as : List (Reg × Arg)}, argsOk as = true → ∀ r ∈ as.map (·.1), r ≠ .esp
  | [], _, _, h => by simp at h
  | (d, a) :: as, h, r, hr => by
    simp only [argsOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [List.map_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact h.1.1.1.2
    · exact argsOk_regs h.2 r hr

/-- The moves of the arguments `as` from `s` to `s₁`. -/
def SetPost (as : List (Reg × Arg)) (s s₁ : State) : Prop :=
  (∀ da ∈ as, s₁.gpr da.1 = argVal s da.2) ∧ Only (as.map (·.1)) s s₁

theorem SetPost.esp {as : List (Reg × Arg)} (ho : argsOk as = true) {s s₁ : State} (h : SetPost as s s₁) :
    s₁.gpr .esp = s.gpr .esp :=
  h.2.gpr _ fun hm => (argsOk_regs ho _ hm) rfl

theorem SetPost.ebx {as : List (Reg × Arg)} (hb : argsNoB as = true) {s s₁ : State} (h : SetPost as s s₁) :
    s₁.gpr .ebx = s.gpr .ebx :=
  h.2.gpr _ fun hm => by
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    have := List.all_eq_true.mp hb x hx
    simp [e] at this

theorem SetPost.ctx {p : Params} {stack : Nat} {s₀ : State} {as : List (Reg × Arg)} (ho : argsOk as = true)
    (hb : argsNoB as = true) {s s₁ : State} (hs : SetPost as s s₁) (hc : Ctx p stack s₀ s) : Ctx p stack s₀ s₁ :=
  hc.regs hs.2.rd hs.2.wr hs.2.mem (hs.esp ho) (hs.ebx hb)

/-- `Ctx.keep` for states whose `ebx` is set to the same value. -/
theorem Ctx.keepB {p : Params} {stack : Nat} {s₀ t t' : State} {v : BitVec 32}
    (hc : Ctx p stack s₀ (t.setReg .ebx v)) (he : Ent p stack s₀) (hn : p.n ≤ 32) (hrd : t'.rd = t.rd)
    (hwr : t'.wr = t.wr) (hsp : t'.gpr .esp = t.gpr .esp) {rs : List Region} (hf : Frame rs t.mem t'.mem)
    (hrs : ∀ r ∈ rs, Free p stack s₀ r) : Ctx p stack s₀ (t'.setReg .ebx v) :=
  hc.keep he hn hrd hwr (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide), hsp])
    (by rw [RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_self]) hf hrs

/-- After moves whose last puts `ebx + o` in `ebx`: the context, for the
state with `ebx` back at `scratch`. -/
theorem SetPost.ctxB {p : Params} {stack : Nat} {s₀ : State} {as : List (Reg × Arg)} (ho : argsOk as = true)
    {s s₁ : State} (hs : SetPost as s s₁) (hc : Ctx p stack s₀ s) :
    Ctx p stack s₀ (s₁.setReg .ebx (s.gpr .ebx)) :=
  hc.regs (by rw [RegUpd.rd_setReg, hs.2.rd]) (by rw [RegUpd.wr_setReg, hs.2.wr])
    (by rw [RegUpd.mem_setReg, hs.2.mem]) (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), hs.esp ho])
    (RegUpd.gpr_setReg_self _ _ _)

theorem Ctx0.aOk {p : Params} {stack : Nat} {s₀ t : State} (hc : Ctx0 p stack s₀ t) (he : Ent p stack s₀) : AOk t :=
  fun _ hi => hc.argIn he hi

end VG.Proof.SlhDsa.X86.Sign
