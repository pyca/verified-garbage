module

public import VerifiedGarbage.Proof.AesCcm.X86.Run
public import VerifiedGarbage.Proof.CmacAes.Stream.X86.Call
public import VerifiedGarbage.Spec.Ccm
meta import VerifiedGarbage.Proof.AesCcm.X86.Run
meta import VerifiedGarbage.Proof.CmacAes.Stream.X86.Call
meta import VerifiedGarbage.Spec.Ccm
import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd

/-!
# AES-CCM on x86: the functions called

Untrusted: everything here is checked by Lean. The calls of
`vg_cmac_aes_update` are those of streaming AES-CMAC
(`Proof.CmacAes.Stream.X86.upd_call`, with the working space in `esi`), and those of `vg_aes_ctr32_to` those of
AES-GCM (`Proof.AesGcm.X86.ctr_call`, whose frame and call depend only on
the implementation of `vg_aes_ctr32_to`), with `esi` moved to the working space
around them (`updCall_ok`, `ctrCall_ok`). Their arguments are built from the
environment: the key schedule, a block of `W` as the state or the counter
block, the data or blocks of `W` as the data (`Src`), and the working space
at `W + 384`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesCcm.X86

open VG VG.X86 VG.X86.RegUpd VG.Impl.AesCcm.X86
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt blocksAt ctr32 aesWith)
open VG.Proof.Aes.X86 (Ctr32Impl)
open VG.Impl.AesGcm.X86 (imm)
open VG.Proof.AesGcm.X86 (w64 toNat_ofNat32 toNat_add32 w64_add covers_left covers_cons covers_nil CtrCall CtrPost
  GcmImpl GhashImpl gpr_setMem)
open VG.Proof.CmacAes.Stream.X86 (UArgsW UPost)
open VG.Proof.AesGcm.X86 (CT)

theorem below_sub60 {SP : BitVec 32} {k : Nat} (hk : k ≤ 60) (hs : 60 ≤ SP.toNat) :
    Region.Sub (below SP k) (below SP 60) :=
  VG.X86.below_sub hk hs

/-! ## Data for a call -/

/-- `k` bytes at `Q`, which the code may read, apart from the parts of `W`
from `384` on and the stack below `SP`. -/
structure Src (W SP : BitVec 32) (s : State) (Q : BitVec 32) (k : Nat) : Prop where
  rd : Covers [⟨w64 Q, k⟩] (s.rd ++ s.wr)
  wrap : Q.toNat + k ≤ 2 ^ 32
  qs : (⟨w64 Q, k⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 384, 2176⟩
  stk : (below SP 60).Disjoint ⟨w64 Q, k⟩

/-- Bytes of `W` below 384 as data. -/
theorem srcW {K W SP : BitVec 32} {s : State} (L : Lay K W SP) (P : Perm K W s) {t k : Nat} (hk : t + k ≤ 384) :
    Src W SP s (W + BitVec.ofNat 32 t) k where
  rd := by rw [L.aW (o := t) (by omega_arith)]; exact covers_left (P.wC (by omega_arith))
  wrap := by rw [L.nW (by omega_arith)]; have := L.fw; omega_arith
  qs := by rw [L.aW (o := t) (by omega_arith)]; exact Lay.w_w (.inl (by omega_arith)) (by omega_arith) (by decide)
  stk := by rw [L.aW (o := t) (by omega_arith)]; exact L.stk_w' (by omega_arith)

/-- A buffer as data. -/
theorem srcBuf {W SP : BitVec 32} {s : State} {Q : BitVec 32} {k : Nat} (h : Buf W SP s Q k) : Src W SP s Q k :=
  ⟨h.rd, h.wrap, h.w.sub_right (Lay.wSub (by decide)), h.stk⟩

/-! ## `vg_cmac_aes_update` -/

/-- `W + d`, as the 64-bit address it is. -/
theorem wAddr {K W SP : BitVec 32} (L : Lay K W SP) {d : Nat} (hd : d < 2560) :
    (W + BitVec.ofNat 32 d).setWidth 64 = w64 W + BitVec.ofNat 64 d := L.aW hd

/-- The arguments of `vg_cmac_aes_update`, once `esi` holds its working space
`W + 384`: the key schedule, the state at `W + y`, and `n` blocks at `Q`. -/
theorem uargs {K W SP : BitVec 32} {s : State} (L : Lay K W SP) (hsp : s.gpr .esp = SP) (P : Perm K W s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : y + 16 ≤ 384) {Q : BitVec 32} {n : Nat}
    (hq : Src W SP s Q (16 * n)) (hqy : (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (hn : 16 * n < 2 ^ 32) (eax : s.gpr .eax = K) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = Q) (edi : s.gpr .edi = BitVec.ofNat 32 n)
    (esi : s.gpr .esi = W + BitVec.ofNat 32 384) :
    UArgsW .esi s K (W + BitVec.ofNat 32 y) Q (W + BitVec.ofNat 32 384) R n where
  eax := eax
  ecx := ecx
  edx := edx
  ebx := ebx
  cnt := edi
  scr := esi
  rounds := hR
  esp := by rw [hsp]; exact L.sp
  hn := hn
  wc := by rw [wAddr L (by omega_arith)]; simpa using L.k_w' (a := 0) (n := 240) (d := y) (k := 16) (by decide) (by omega_arith)
  ws := by rw [wAddr L (by omega_arith)]; simpa using L.k_w' (a := 0) (n := 240) (d := 384) (k := 2176) (by decide) (by decide)
  dc := by rw [wAddr L (by omega_arith)]; exact hqy
  ds := by rw [wAddr L (by omega_arith)]; exact hq.qs
  cs := by rw [wAddr L (by omega_arith), wAddr L (by omega_arith)]; exact Lay.w_w (.inl (by omega_arith)) (by omega_arith) (by decide)
  bW := by rw [hsp]; exact L.stk_k
  bD := by rw [hsp]; exact hq.stk
  bC := by rw [hsp, wAddr L (by omega_arith)]; exact L.stk_w' (by omega_arith)
  bS := by rw [hsp, wAddr L (by omega_arith)]; exact L.stk_w' (by decide)
  fW := by have := L.fk; omega_arith
  fC := by rw [L.nW (by omega_arith)]; have := L.fw; omega_arith
  fD := hq.wrap
  fS := by rw [L.nW (by omega_arith)]; have := L.fw; omega_arith
  reads := covers_cons P.k (covers_cons hq.rd covers_nil)
  writes := by
    rw [wAddr L (by omega_arith), wAddr L (by omega_arith)]
    exact covers_cons (P.wC (by omega_arith)) (covers_cons (P.wC (by decide)) covers_nil)

/-- The state after `esi := W + 384`, as `vg_cmac_aes_update` takes it
(`uargs`). -/
theorem uargs_add {K W SP : BitVec 32} {s s' : State} (L : Lay K W SP) (E : Env K W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : y + 16 ≤ 384) {Q : BitVec 32} {n : Nat}
    (hq : Src W SP s Q (16 * n)) (hqy : (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (hn : 16 * n < 2 ^ 32) (eax : s.gpr .eax = K) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = Q) (edi : s.gpr .edi = BitVec.ofNat 32 n)
    (run : runBlock isa [.alu .add .esi (imm scrO)] s = some s') :
    UArgsW .esi s' K (W + BitVec.ofNat 32 y) Q (W + BitVec.ofNat 32 384) R n ∧ s'.gpr .esp = SP ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have e := run
  simp (disch := first | decide | omega_arith) only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    imm, scrO, Option.bind_some, Option.some.injEq] at e
  subst e
  have e384 : s.gpr .esi + BitVec.ofNat 32 384 = W + BitVec.ofNat 32 384 := by rw [E.esi]
  have hsp : _ := (by cregs [E.esp] : (s.setReg .esi (s.gpr .esi + BitVec.ofNat 32 384)).gpr .esp = SP)
  refine ⟨uargs L ?_ (E.perm.of_eq ?_ ?_) hR hy ⟨?_, hq.wrap, hq.qs, hq.stk⟩ hqy hn ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (cregs [E.esp, eax, ecx, edx, ebx, edi, e384]; done)
    | (cmems []; done)
    | (cmems []; exact hq.rd)
    | (cregs [E.esp]; done)

/-- A call of `vg_cmac_aes_update`, with its arguments (`uargs`): `esi`
moved to the working space around it. -/
theorem updCall_ok (v : Ctr32Impl) {K W SP : BitVec 32} {s : State} (L : Lay K W SP) (E : Env K W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {y : Nat} (hy : y + 16 ≤ 384) {Q : BitVec 32} {n : Nat}
    (hq : Src W SP s Q (16 * n)) (hqy : (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩)
    (hn : 16 * n < 2 ^ 32) (eax : s.gpr .eax = K) (ecx : s.gpr .ecx = BitVec.ofNat 32 R)
    (edx : s.gpr .edx = W + BitVec.ofNat 32 y) (ebx : s.gpr .ebx = Q) (edi : s.gpr .edi = BitVec.ofNat 32 n) :
    WP isa (updCall v.callee v.suffix) s fun s' => Env K W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      Frame [⟨w64 W + BitVec.ofNat 64 y, 16⟩, ⟨w64 W + BitVec.ofNat 64 384, 2176⟩, below SP 60] s.mem s'.mem ∧
      bytesAt s'.mem (w64 W + BitVec.ofNat 64 y) 16 =
        Spec.Cmac.chain (Spec.Ccm.ctxCiph s.mem (w64 K) R) (bytesAt s.mem (w64 W + BitVec.ofNat 64 y) 16)
          (Spec.Cmac.blocksAt s.mem (w64 Q) 16 n) := by
  obtain ⟨s₁, run₁⟩ : ∃ s₁, runBlock isa [.alu .add .esi (imm scrO)] s = some s₁ := ⟨_, by crun []⟩
  obtain ⟨U, sp₁, m₁, rd₁, wr₁⟩ := uargs_add L E hR hy hq hqy hn eax ecx edx ebx edi run₁
  have si₁ : s₁.gpr .esi = W + BitVec.ofNat 32 384 := U.scr
  have g₁ : ∀ r, r ≠ .esi → s₁.gpr r = s.gpr r := fun r hr => by
    have e := run₁
    simp (disch := first | decide | omega_arith) only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
      imm, scrO, Option.bind_some, Option.some.injEq] at e
    subst e
    cregs [gpr_setReg_of_ne _ _ (Ne.symm hr)]
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.seq (WP.mono (Proof.CmacAes.Stream.X86.upd_call v U) fun s₂ h => ?_)
  have hbp₂ : s₂.gpr .esi = W + BitVec.ofNat 32 384 := by rw [h.saved _ (by decide), si₁]
  have hsp₂ : s₂.gpr .esp = SP := by rw [h.saved _ (by decide), sp₁]
  refine WP.of_runBlock ⟨_, by crun [hbp₂], ?_⟩
  refine ⟨⟨by cregs [hbp₂]; exact BitVec.add_sub_cancel _ _, by cregs [hsp₂],
    E.perm.of_eq (by cmems [h.rd, rd₁]) (by cmems [h.wr, wr₁])⟩, by cmems [h.rd, rd₁], by cmems [h.wr, wr₁], ?_, ?_, ?_⟩
  · intro r hr
    by_cases hs : r = .esi
    · subst hs; cregs [hbp₂, E.esi]; exact BitVec.add_sub_cancel _ _
    · have hr' : r ≠ .esi := hs
      cregs [gpr_setReg_of_ne _ _ (Ne.symm hr')]
      rw [h.saved _ hr, g₁ _ hr']
  · have f := h.frame
    rw [wAddr L (by omega_arith), wAddr L (by omega_arith), sp₁, m₁] at f
    cmems []
    exact f
  · have o := h.out
    rw [wAddr L (by omega_arith), m₁] at o
    cmems []
    exact o

/-! ## `vg_aes_ctr32_to`, in place -/

/-- The frame and call of `vg_aes_ctr32_to` in place: AES-GCM's, beside any
`vg_ghash`. -/
theorem ctrFrame_ok (v : Ctr32Impl) {s : State} {K C D S : BitVec 32} {R n : Nat} {w : Reg}
    (h : CtrCall 2048 s K C D S R n w) (hw : w ≠ .esp := by decide) :
    WP isa (.frame (.push [.ebx, w, .edi, .ebx, .edx, .ecx, .eax]) (.call v.callee.name v.callee.code)
      (.pop .eax 7)) s
      (CtrPost 2048 s K C D S R n) :=
  Proof.AesGcm.X86.ctrOnly_call2048 v h hw

/-- A call of `vg_aes_ctr32_to` on `n` blocks at `Q`, from the counter block at
`W + c`, with its working space at `W + 384`. -/
theorem ctrCall_ok (v : Ctr32Impl) {K W SP : BitVec 32} {s : State} (L : Lay K W SP) (E : Env K W SP s) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {c : Nat} (hc : c + 16 ≤ 384) {Q : BitVec 32} {n : Nat}
    (hq : Src W SP s Q (16 * n)) (hqc : (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 c, 16⟩)
    (hqk : (⟨w64 K, 240⟩ : Region).Disjoint ⟨w64 Q, 16 * n⟩) (hqw : Covers [⟨w64 Q, 16 * n⟩] s.wr)
    (eax : s.gpr .eax = K) (ecx : s.gpr .ecx = BitVec.ofNat 32 R) (edx : s.gpr .edx = W + BitVec.ofNat 32 c)
    (ebx : s.gpr .ebx = Q) (edi : s.gpr .edi = BitVec.ofNat 32 n) :
    WP isa (ctrCall v.callee) s fun s' => Env K W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r ∈ [Reg.ebx, .edi], s'.gpr r = s.gpr r) ∧
      Frame [⟨w64 W + BitVec.ofNat 64 c, 16⟩, ⟨w64 Q, 16 * n⟩, ⟨w64 W + BitVec.ofNat 64 384, 2048⟩, below SP 60]
        s.mem s'.mem ∧
      blocksAt s'.mem (w64 Q) n = ctr32 (aesWith R (bytesAt s.mem (w64 K) (16 * (R + 1))))
        (blockAt s.mem (w64 W + BitVec.ofNat 64 c)) (blocksAt s.mem (w64 Q) n) ∧
      blockAt s'.mem (w64 W + BitVec.ofNat 64 c) =
        Nat.repeat Spec.Gcm.inc32 n (blockAt s.mem (w64 W + BitVec.ofNat 64 c)) := by
  have hsp := L.sp
  have b32 : Region.Sub (below SP 32) (below SP 60) := below_sub60 (by decide) hsp
  -- `esi := W + 384`.
  refine WP.seq (WP.of_runBlock ⟨_, by crun [], ?_⟩)
  -- The call.
  refine WP.seq (WP.mono (ctrFrame_ok v (K := K) (C := W + BitVec.ofNat 32 c) (D := Q)
    (S := W + BitVec.ofNat 32 384) (R := R) (n := n) ?_) fun s₂ P => ?_)
  · have e384 : s.gpr .esi + BitVec.ofNat 32 384 = W + BitVec.ofNat 32 384 := by rw [E.esi]
    refine ⟨by cregs [eax], by cregs [ecx], by cregs [edx], by cregs [ebx], by cregs [edi], by cregs [e384], hR,
      by cregs [E.esp]; omega_arith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [L.aW (o := c) (by omega_arith)]; simpa using L.k_w' (a := 0) (n := 240) (d := c) (k := 16) (by decide) (by omega_arith)
    · exact hqk
    · rw [L.aW (o := 384) (by omega_arith)]
      simpa using L.k_w' (a := 0) (n := 240) (d := 384) (k := 2048) (by decide) (by decide)
    · rw [L.aW (o := c) (by omega_arith)]; exact hqc.symm
    · rw [L.aW (o := c) (by omega_arith), L.aW (o := 384) (by omega_arith)]; exact Lay.w_w (.inl (by omega_arith)) (by omega_arith) (by decide)
    · rw [L.aW (o := 384) (by omega_arith)]; exact hq.qs.sub_right (Region.sub_prefix (by decide))
    · cregs [E.esp]; exact L.stk_k.sub_left b32
    · cregs [E.esp]; rw [L.aW (o := c) (by omega_arith)]; exact (L.stk_w' (by omega_arith)).sub_left b32
    · cregs [E.esp]; exact hq.stk.sub_left b32
    · cregs [E.esp]; rw [L.aW (o := 384) (by omega_arith)]; exact (L.stk_w' (by decide)).sub_left b32
    · have := L.fk; omega_arith
    · rw [L.nW (by omega_arith)]; have := L.fw; omega_arith
    · exact hq.wrap
    · rw [L.nW (by omega_arith)]; have := L.fw; omega_arith
    · cmems []; exact covers_cons E.perm.k covers_nil
    · cmems []; rw [L.aW (o := c) (by omega_arith), L.aW (o := 384) (by omega_arith)]
      exact covers_cons (E.perm.wC (by omega_arith)) (covers_cons hqw (covers_cons (E.perm.wC (by decide)) covers_nil))
  -- `esi := W`.
  have hbp₂ : s₂.gpr .esi = W + BitVec.ofNat 32 384 := by
    rw [P.saved _ (by decide)]; cregs [E.esi]
  have hsp₂ : s₂.gpr .esp = SP := by rw [P.saved _ (by decide)]; cregs [E.esp]
  refine WP.of_runBlock ⟨_, by crun [hbp₂], ?_⟩
  refine ⟨⟨by cregs [hbp₂]; exact BitVec.add_sub_cancel _ _, by cregs [hsp₂],
    E.perm.of_eq (by cmems [P.rd]) (by cmems [P.wr])⟩, by cmems [P.rd], by cmems [P.wr], ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (cregs []; rw [P.saved _ (by decide)]; cregs [])
  · have f := P.frame
    rw [L.aW (o := c) (by omega_arith), L.aW (o := 384) (by omega_arith)] at f
    cmems []
    refine f.sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · refine ⟨below SP 60, by simp, ?_⟩
      have : (s.gpr .esi + BitVec.ofNat 32 384).setWidth 64 = (W + BitVec.ofNat 32 384).setWidth 64 := by rw [E.esi]
      simpa [gpr_setReg_of_ne, E.esp] using b32
  · have o := P.out
    rw [L.aW (o := c) (by omega_arith)] at o
    cmems []
    exact o
  · have o := P.ctr
    rw [L.aW (o := c) (by omega_arith)] at o
    cmems []
    exact o

/-! ## Constant time -/

/-- Calls of `vg_cmac_aes_update` with the same arguments are constant time. -/
theorem updCall_ct (v : Ctr32Impl) {K W SP : BitVec 32} (L : Lay K W SP) {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14)
    {y : Nat} (hy : y + 16 ≤ 384) {Q : BitVec 32} {n : Nat} (hn : 16 * n < 2 ^ 32) {I : State → Prop}
    (hI : ∀ s, I s → Env K W SP s ∧ Src W SP s Q (16 * n) ∧
      (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 y, 16⟩ ∧ s.gpr .eax = K ∧
      s.gpr .ecx = BitVec.ofNat 32 R ∧ s.gpr .edx = W + BitVec.ofNat 32 y ∧ s.gpr .ebx = Q ∧
      s.gpr .edi = BitVec.ofNat 32 n) :
    CT I (updCall v.callee v.suffix) := by
  have call : ∀ s, I s → ∀ s', runBlock isa [.alu .add .esi (imm scrO)] s = some s' →
      UArgsW .esi s' K (W + BitVec.ofNat 32 y) Q (W + BitVec.ofNat 32 384) R n ∧ s'.gpr .esp = SP := by
    intro s hs s' run
    obtain ⟨E, hq, hqy, eax, ecx, edx, ebx, edi⟩ := hI s hs
    obtain ⟨U, sp, -⟩ := uargs_add L E hR hy hq hqy hn eax ecx edx ebx edi run
    exact ⟨U, sp⟩
  refine CT.seq (J := fun s' => ∃ s, I s ∧ runBlock isa [.alu .add .esi (imm scrO)] s = some s')
    (CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(hI _ h₁).1.esi, (hI _ h₂).1.esi]) (by taint_decide))
    (fun s hs => WP.of_runBlock ⟨_, by crun [], s, hs, by crun []⟩) ?_
  refine CT.seq (J := fun s => s.gpr .esi = W + BitVec.ofNat 32 384)
    ((Proof.CmacAes.Stream.X86.upd_rel v (w := .esi) (E := SP) fun s₁ s₂ ⟨⟨a₁, h₁, r₁⟩, ⟨a₂, h₂, r₂⟩⟩ =>
      ⟨(call a₁ h₁ s₁ r₁).1, (call a₂ h₂ s₂ r₂).1, (call a₁ h₁ s₁ r₁).2, (call a₂ h₂ s₂ r₂).2⟩ :
        RelCT isa _ (.frame (.push [.esi, .edi, .ebx, .edx, .ecx, .eax])
          (.call ("vg_cmac_aes_update" ++ v.suffix) (Impl.CmacAes.X86.update v.callee)) (.pop .eax 6)) _).mono
      (fun _ _ h => h) fun _ _ _ => trivial)
    (fun s ⟨s₀, h₀, run⟩ => WP.mono (Proof.CmacAes.Stream.X86.upd_call v (call s₀ h₀ s run).1) fun s₁ g => by
      rw [g.saved .esi (by decide), (call s₀ h₀ s run).1.scr]) ?_
  exact CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [h₁, h₂]) (by taint_decide)

/-- Calls of `vg_aes_ctr32_to` in place with the same arguments are constant time. -/
theorem ctrCall_ct (v : Ctr32Impl) {K W SP : BitVec 32} (L : Lay K W SP) {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14)
    {c : Nat} (hc : c + 16 ≤ 384) {Q : BitVec 32} {n : Nat} {I : State → Prop}
    (hI : ∀ s, I s → Env K W SP s ∧ Src W SP s Q (16 * n) ∧ Covers [⟨w64 Q, 16 * n⟩] s.wr ∧
      (⟨w64 Q, 16 * n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 c, 16⟩ ∧
      (⟨w64 K, 240⟩ : Region).Disjoint ⟨w64 Q, 16 * n⟩ ∧ s.gpr .eax = K ∧
      s.gpr .ecx = BitVec.ofNat 32 R ∧ s.gpr .edx = W + BitVec.ofNat 32 c ∧ s.gpr .ebx = Q ∧
      s.gpr .edi = BitVec.ofNat 32 n) :
    CT I (ctrCall v.callee) := by
  have hsp := L.sp
  have b32 : Region.Sub (below SP 32) (below SP 60) := below_sub60 (by decide) hsp
  -- The state after `esi := W + 384`, as `CtrCall` needs it.
  have call : ∀ s, I s → ∀ s', runBlock isa [.alu .add .esi (imm scrO)] s = some s' →
      CtrCall 2048 s' K (W + BitVec.ofNat 32 c) Q (W + BitVec.ofNat 32 384) R n ∧ s'.gpr .esp = SP := by
    intro s hs s' run
    obtain ⟨E, hq, hqw, hqc, hqk, eax, ecx, edx, ebx, edi⟩ := hI s hs
    have e := run
    simp (disch := first | decide | omega_arith) only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
      imm, scrO, Option.bind_some, Option.some.injEq] at e
    subst e
    have e384 : s.gpr .esi + BitVec.ofNat 32 384 = W + BitVec.ofNat 32 384 := by rw [E.esi]
    refine ⟨⟨by cregs [eax], by cregs [ecx], by cregs [edx], by cregs [ebx], by cregs [edi], by cregs [e384], hR,
      by cregs [E.esp]; omega_arith, ?_, hqk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by cregs [E.esp]⟩
    · rw [L.aW (o := c) (by omega_arith)]; simpa using L.k_w' (a := 0) (n := 240) (d := c) (k := 16) (by decide) (by omega_arith)
    · rw [L.aW (o := 384) (by omega_arith)]
      simpa using L.k_w' (a := 0) (n := 240) (d := 384) (k := 2048) (by decide) (by decide)
    · rw [L.aW (o := c) (by omega_arith)]; exact hqc.symm
    · rw [L.aW (o := c) (by omega_arith), L.aW (o := 384) (by omega_arith)]; exact Lay.w_w (.inl (by omega_arith)) (by omega_arith) (by decide)
    · rw [L.aW (o := 384) (by omega_arith)]; exact hq.qs.sub_right (Region.sub_prefix (by decide))
    · cregs [E.esp]; exact L.stk_k.sub_left b32
    · cregs [E.esp]; rw [L.aW (o := c) (by omega_arith)]; exact (L.stk_w' (by omega_arith)).sub_left b32
    · cregs [E.esp]; exact hq.stk.sub_left b32
    · cregs [E.esp]; rw [L.aW (o := 384) (by omega_arith)]; exact (L.stk_w' (by decide)).sub_left b32
    · have := L.fk; omega_arith
    · rw [L.nW (by omega_arith)]; have := L.fw; omega_arith
    · exact hq.wrap
    · rw [L.nW (by omega_arith)]; have := L.fw; omega_arith
    · cmems []; exact covers_cons E.perm.k covers_nil
    · cmems []; rw [L.aW (o := c) (by omega_arith), L.aW (o := 384) (by omega_arith)]
      exact covers_cons (E.perm.wC (by omega_arith)) (covers_cons hqw (covers_cons (E.perm.wC (by decide)) covers_nil))
  refine CT.seq (J := fun s' => ∃ s, I s ∧ runBlock isa [.alu .add .esi (imm scrO)] s = some s')
    (CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(hI _ h₁).1.esi, (hI _ h₂).1.esi]) (by taint_decide))
    (fun s hs => WP.of_runBlock ⟨_, by crun [], s, hs, by crun []⟩) ?_
  refine CT.seq (J := fun s => s.gpr .esi = W + BitVec.ofNat 32 384)
    ((Proof.AesGcm.X86.ctrOnly_ct2048 v (E := SP) fun s ⟨s₀, h₀, run⟩ => call s₀ h₀ s run :
      CT _ (.frame (.push [.ebx, .esi, .edi, .ebx, .edx, .ecx, .eax]) (.call v.callee.name v.callee.code)
        (.pop .eax 7))))
    (fun s ⟨s₀, h₀, run⟩ => WP.mono (ctrFrame_ok v (call s₀ h₀ s run).1) fun s₁ g => by
      rw [g.saved .esi (by decide), (call s₀ h₀ s run).1.esi]) ?_
  exact CT.taint [.esi] (fun s₁ s₂ h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [h₁, h₂]) (by taint_decide)

end VG.Proof.AesCcm.X86
