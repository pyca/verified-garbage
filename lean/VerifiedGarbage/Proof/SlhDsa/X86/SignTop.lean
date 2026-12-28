module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignLoop
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.X86.Keccak
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Sha3.X86.Shared
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.SlhDsa.X86.SignLoop
meta import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
meta import VerifiedGarbage.Proof.MlKem.X86.Leaf
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.MlKem.X86.Keccak
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Sha3.X86.Shared
meta import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the whole function

Untrusted: everything here is checked by Lean. `sign` (`signWith`): the
comparison of `ctx_len` with 256, and either the body (`signBody`: the
prologue, `R`, the digest, FORS and the hypertree, `signBody_piece`) or 2
(`else_wp`), in the leaf's frame (`sign_piece`). The signature the body
writes is `slh_sign_internal`'s (`signInternal_val`, `lm_sig`). Which code
never writes `esp` (`signBody_nosp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (Arg kabs kpad ksqz zeroState hashM' setArgs)
open VG.Proof.MlKem.X86 (P0 E0 Piece frameR LeafEnd LeafPost P0_esp P0_wr P0_argAddr Only)
open VG.Proof.SlhDsa (layerTree forsAdrs treeAdrs)

/-! ## Code that never writes `esp` -/

theorem argSet_nosp {d : Reg} (hd : d ≠ .esp) (a : Arg) :
    ∀ i ∈ Arg.set d a, Taint.clobbers i .esp = false := by
  cases a <;> simp only [Arg.set] <;> (try split) <;> simp [Impl.SlhDsa.X86.scr, Taint.clobbers, Taint.dst, hd]

theorem setArgs_nosp : ∀ (as : List (Reg × Arg)), (as.all fun x => x.1 != .esp) = true →
    NoSp (.block (setArgs as))
  | [], _ => fun i hi => absurd hi (by simp [setArgs, VG.instrs])
  | (d, a) :: as, h => fun i hi => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [setArgs, List.flatMap_cons, VG.instrs, List.mem_append] at hi
    rcases hi with hi | hi
    · exact argSet_nosp h.1 a i hi
    · exact setArgs_nosp as h.2 i (by simpa [VG.instrs, setArgs] using hi)

theorem unKs_nosp : NoSp (.block Impl.SlhDsa.X86.Shake.unKs) := NoSp.of_all (by kernel_rfl)

theorem kabs_nosp (src len pos : Arg) : NoSp (kabs src len pos) := by
  refine NoSp.seq (NoSp.seq (setArgs_nosp _ rfl) fun i hi => ?_) unKs_nosp
  simp only [VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hi) | rfl
  · rfl
  · exact Proof.MlKem.X86.absorb_nosp i hi
  · rfl

theorem kpad_nosp (pos : Arg) : NoSp (kpad pos) :=
  NoSp.seq (setArgs_nosp _ rfl) (NoSp.callWith Proof.MlKem.X86.pad_nosp)

theorem ksqz_nosp (dst : Arg) (len : Nat) : NoSp (ksqz dst len) :=
  NoSp.seq (NoSp.seq (setArgs_nosp _ rfl) (NoSp.callWith Proof.MlKem.X86.squeeze_nosp)) unKs_nosp

theorem zero_nosp : NoSp (.block zeroState) := NoSp.of_all (by kernel_rfl)

theorem hashR_nosp (p : Params) : NoSp (hashM' p [.scr Layout.oSkPrf, .mem Impl.SlhDsa.X86.Shake.aRnd]
    (.mem Impl.SlhDsa.X86.Shake.aSig) p.n) := by
  rw [hashR_eq]
  exact NoSp.seq zero_nosp (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _)
    (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kpad_nosp _) (ksqz_nosp _ _)))))))

theorem hashD_nosp (p : Params) : NoSp (hashM' p [.mem Impl.SlhDsa.X86.Shake.aSig, .scr Layout.oPkSeed,
    .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m) := by
  rw [hashD_eq]
  exact NoSp.seq zero_nosp (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _)
    (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _)
      (NoSp.seq (kpad_nosp _) (ksqz_nosp _ _))))))))

theorem nospL {is : List Instr} (h : is.all (fun i => !Taint.clobbers i .esp) = true) : NoSp (.block is) :=
  fun i hi => by simpa using List.all_eq_true.mp h i hi

theorem argSet_fp {d : Reg} (hd : d ≠ .ebp) (a : Arg) :
    ∀ i ∈ Arg.set d a, Taint.clobbers i .ebp = false := by
  cases a <;> simp only [Arg.set] <;> (try split) <;> simp [Impl.SlhDsa.X86.scr, Taint.clobbers, Taint.dst, hd]

theorem setArgs_fp : ∀ (as : List (Reg × Arg)), (as.all fun x => x.1 != .ebp) = true →
    noFp (.block (setArgs as)) = true
  | [], _ => rfl
  | (d, a) :: as, h => noFp_of_instrs fun i hi => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [setArgs, List.flatMap_cons, VG.instrs, List.mem_append] at hi
    rcases hi with hi | hi
    · exact argSet_fp h.1 a i hi
    · exact noFp_instrs (setArgs_fp as h.2) i (by simpa [VG.instrs, setArgs] using hi)

theorem unKs_fp : noFp (.block Impl.SlhDsa.X86.Shake.unKs) = true := by kernel_rfl

theorem absorb_fp : noFp Impl.Sha3.X86.Stream.absorb = true := by lit_decide
theorem pad_fp : noFp Impl.Sha3.X86.Stream.pad = true := by lit_decide
theorem squeeze_fp : noFp Impl.Sha3.X86.Stream.squeeze = true := by lit_decide

theorem kabs_fp (src len pos : Arg) : noFp (kabs src len pos) = true :=
  noFp_seq (noFp_seq (setArgs_fp _ rfl) (noFp_frame rfl (noFp_call absorb_fp) rfl)) unKs_fp

theorem kpad_fp (pos : Arg) : noFp (kpad pos) = true :=
  noFp_seq (setArgs_fp _ rfl) (Fp.callWith pad_fp)

theorem ksqz_fp (dst : Arg) (len : Nat) : noFp (ksqz dst len) = true :=
  noFp_seq (noFp_seq (setArgs_fp _ rfl) (Fp.callWith squeeze_fp)) unKs_fp

theorem zero_fp : noFp (.block zeroState) = true := by kernel_rfl

theorem hashR_fp (p : Params) : noFp (hashM' p [.scr Layout.oSkPrf, .mem Impl.SlhDsa.X86.Shake.aRnd]
    (.mem Impl.SlhDsa.X86.Shake.aSig) p.n) = true := by
  rw [hashR_eq]
  exact noFp_seq zero_fp (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _)
    (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _) (noFp_seq (kpad_fp _) (ksqz_fp _ _)))))))

theorem hashD_fp (p : Params) : noFp (hashM' p [.mem Impl.SlhDsa.X86.Shake.aSig, .scr Layout.oPkSeed,
    .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m) = true := by
  rw [hashD_eq]
  exact noFp_seq zero_fp (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _)
    (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _)
      (noFp_seq (kpad_fp _) (ksqz_fp _ _))))))))

theorem fpL {is : List Instr} (h : is.all (fun i => !Taint.clobbers i .ebp) = true) : noFp (.block is) = true :=
  noFp_block h

/-- The blocks of `sign` that the kernel checks for each parameter set. -/
structure NB (p : Params) : Prop where
  pro : NoSp (.block (Impl.SlhDsa.X86.Shake.signPro p))
  a : NoSp (.block (blkA p))
  pre : NoSp (.block (preC p))
  la : NoSp (.block (laC p))
  lc : NoSp (.block (lcC p))
  fpPro : noFp (.block (Impl.SlhDsa.X86.Shake.signPro p)) = true
  fpA : noFp (.block (blkA p)) = true
  fpPre : noFp (.block (preC p)) = true
  fpLa : noFp (.block (laC p)) = true
  fpLc : noFp (.block (lcC p)) = true

theorem signTail_nosp {p : Params} (nb : NB p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (hspF : NoSp (Impl.SlhDsa.X86.Shake.forsCode p f)) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) :
    NoSp (Impl.SlhDsa.X86.Shake.signTail p f) :=
  NoSp.seq nb.a (NoSp.seq (NoSp.callWith hspF) (NoSp.seq nb.pre
    (NoSp.seq (NoSp.loop (NoSp.seq nb.la (NoSp.seq (NoSp.callWith hspX) nb.lc))) (nospL (by decide)))))

theorem signBody_nosp {p : Params} (nb : NB p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (hspF : NoSp (Impl.SlhDsa.X86.Shake.forsCode p f)) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) :
    NoSp (Impl.SlhDsa.X86.Shake.signBody p f) :=
  NoSp.seq nb.pro (NoSp.seq (hashR_nosp p) (NoSp.seq (hashD_nosp p) (signTail_nosp nb hspF hspX)))

theorem sign_nosp {p : Params} (nb : NB p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (hspF : NoSp (Impl.SlhDsa.X86.Shake.forsCode p f)) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) :
    NoSp (Impl.SlhDsa.X86.Shake.sign p f) :=
  NoSp.leaf (NoSp.seq (nospL (by decide)) (NoSp.ite (signBody_nosp nb hspF hspX) (nospL (by decide))))

theorem signTail_fp {p : Params} (nb : NB p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (hspF : noFp (Impl.SlhDsa.X86.Shake.forsCode p f) = true) (hspX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true) :
    noFp (Impl.SlhDsa.X86.Shake.signTail p f) = true :=
  noFp_seq nb.fpA (noFp_seq (Fp.callWith hspF) (noFp_seq nb.fpPre
    (noFp_seq (noFp_loop (noFp_seq nb.fpLa (noFp_seq (Fp.callWith hspX) nb.fpLc))) (fpL (by decide)))))

theorem signBody_fp {p : Params} (nb : NB p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (hspF : noFp (Impl.SlhDsa.X86.Shake.forsCode p f) = true) (hspX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true) :
    noFp (Impl.SlhDsa.X86.Shake.signBody p f) = true :=
  noFp_seq nb.fpPro (noFp_seq (hashR_fp p) (noFp_seq (hashD_fp p) (signTail_fp nb hspF hspX)))

/-- The leaf's body writes `ebp` only if its body for `ctx_len < 256` does. -/
theorem topB_fp {body : Prog isa} (h : noFp body = true) :
    noFp (.seq (.block [.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .alu .cmp .eax (.imm 256)])
      (.ite .b body (.block [.mov .eax (.imm 2)]))) = true :=
  noFp_seq (fpL (by decide)) (noFp_ite h (fpL (by decide)))


/-! ## The signature -/

theorem bytes_flat (m : Mem) (a : Addr) (x : Nat) (g : Nat → List Byte) : ∀ d,
    (∀ j < d, bytesAt m (a + BitVec.ofNat 64 (j * x)) x = g j) → bytesAt m a (d * x) = (List.range d).flatMap g
  | 0, _ => by simp [bytesAt]
  | d + 1, h => by
    rw [Nat.succ_mul, Proof.MlKem.bytesAt_add, bytes_flat m a x g d (fun j hj => h j (by omega_arith)),
      h d (by omega_arith), List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- The signature, after the `d` layers. -/
theorem lm_sig {p : Params} (hP : PF p) {s₀ : State} {m : Mem} (h : LM p s₀ p.d m) :
    bytesAt m (SIGA s₀) p.sigLen = Rv p s₀ ++ sigF p s₀ ++ (List.range p.d).flatMap (HS p s₀) := by
  rw [hP.sl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, h.r, h.sf,
    bytes_flat m (SIGA s₀ + BitVec.ofNat 64 (p.n + p.forsSigLen)) p.xmssSigLen (HS p s₀) p.d
    fun j hj => by rw [ofNat_add']; exact h.hs j hj]

/-- `slh_sign_internal`, in the terms of the code. -/
theorem signInternal_val {p : Params} (hP : PF p) (s₀ : State) :
    signInternal p (Mp s₀) (SKb p s₀) (rndB p s₀) =
      Rv p s₀ ++ sigF p s₀ ++ (List.range p.d).flatMap (HS p s₀) := by
  rw [X86_64.SignTop.signInternal_eq hP.par]


/-! ## The entry state, for any `ctx_len` -/

/-- The precondition, with the bounds on `stack` the proofs take. -/
def TP (p : Params) (stack : Nat) (s₀ : State) : Prop := SPre p stack s₀ ∧ 64 ≤ stack ∧ stack ≤ 2 ^ 16

/-- What the body may change. -/
abbrev WB (p : Params) (stack : Nat) (s₀ : State) : List Region := [SC s₀, STK stack s₀, SIG p s₀]

section
variable {p : Params} {stack : Nat} {s₀ : State} (h : TP p stack s₀)
include h

theorem TP.ent (hc : (arg s₀ 4).toNat < 256) : Ent p stack s₀ := ⟨h.1, hc, h.2.1, h.2.2⟩

theorem TP.frame_sub : Region.Sub (frameR s₀) (sStk s₀ stack) := by
  have := h.1.sp; have := h.2.1
  rw [show sStk s₀ stack = below (s₀.gpr .esp) stack by simp only [sStk, below]; rw [Taint.sub_setWidth h.1.sp]]
  exact below_sub (by omega_arith) h.1.sp

theorem TP.arg_in {i : Nat} (hi : i < 8) : (sArgs s₀ 32).Contains (argAddr s₀ i) 4 := by
  have := h.1.spA
  show Region.Contains ⟨(s₀.gpr .esp + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64, 32⟩
    ((s₀.gpr .esp + BitVec.ofNat 32 (4 + 4 * i)).setWidth 64) 4
  rw [Proof.MlKem.X86.ea_off (x := s₀.gpr .esp) (d := 4 + 4 * 0) (by omega_arith),
    Proof.MlKem.X86.ea_off (x := s₀.gpr .esp) (d := 4 + 4 * i) (by omega_using [hi, this])]
  exact Offset.contains _ (by omega_using []) (by omega_using [hi]) (by omega_using [this])

theorem TP.p0_frame : Frame [frameR s₀] s₀.mem (P0 s₀).mem :=
  pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by show 16 ≤ _; have := h.1.sp; have := h.2.1; omega_arith)

theorem TP.p0_arg {i : Nat} (hi : i < 8) : (P0 s₀).mem.readW (argAddr s₀ i) 32 = arg s₀ i := by
  rw [readW_frame h.p0_frame fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((h.1.kArgs.sub_left h.frame_sub).sub_right (Ent.sub_of_contains (h.arg_in hi))).symm]
  rfl

theorem TP.W : ∀ r ∈ WB p stack s₀, (frameR s₀).Disjoint r ∧ (Proof.MlKem.X86.retR s₀).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hsp := h.1.sp
  have hst := h.2.1
  have hA := h.1.spA
  have := (s₀.gpr .esp).isLt
  rcases hr with rfl | rfl | rfl
  · exact ⟨(h.1.kScr.sub_left h.frame_sub), h.1.rScr⟩
  · refine ⟨fun x h₁ h₂ => ?_, fun x h₁ h₂ => ?_⟩ <;>
      simp only [Region.Contains] at h₁ h₂ <;> bv_omega
  · exact ⟨(h.1.kSig.sub_left h.frame_sub), h.1.rSig⟩

end

/-! ## The comparison, and 2 -/

/-- After the comparison of `ctx_len` with 256. -/
def C0 (s₀ s : State) : Prop := Only [.eax] (P0 s₀) s ∧ s.cf = some (decide ((arg s₀ 4).toNat < 256))

/-- What `sign` leaves, in the leaf's body. -/
def TopB (p : Params) (s₀ s : State) : Prop :=
  ((arg s₀ 4).toNat < 256 → s.gpr .eax = 1 ∧
      bytesAt s.mem (SIGA s₀) p.sigLen = signInternal p (Mp s₀) (SKb p s₀) (rndB p s₀)) ∧
    (¬ (arg s₀ 4).toNat < 256 → s.gpr .eax = 2 ∧ bytesAt s.mem (SIGA s₀) p.sigLen = bytesAt s₀.mem (SIGA s₀) p.sigLen)

abbrev cmpC : List Instr := [.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .alu .cmp .eax (.imm 256)]

theorem cmp_wp {p : Params} {stack : Nat} {s₀ : State} (h : TP p stack s₀) :
    WP isa (.block cmpC) (P0 s₀) (C0 s₀) := by
  have ea : addr ((P0 s₀).gpr .esp) (20 + 4 * 4) = argAddr s₀ 4 := P0_argAddr s₀ 4
  refine wp_ldm rfl ?_ fun s₁ u₁ => wp_cmpi fun s₂ u₂ c₂ _ => WP.block_nil ⟨⟨fun r hr => ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ea, pushed_rd, P0_wr]
    exact ⟨sArgs s₀ 32, List.mem_append_right _ (List.mem_cons_of_mem _ (by rw [h.1.wr]; simp)), h.arg_in (by decide)⟩
  · rw [u₂.gpr, u₁.other _ (by simpa using hr)]
  · rw [u₂.mem, u₁.mem]
  · rw [u₂.rd, u₁.rd]
  · rw [u₂.wr, u₁.wr]
  · rw [c₂, u₁.gpr, ea, h.p0_arg (by decide)]; rfl

theorem else_wp {p : Params} {stack : Nat} {s₀ s : State} (h : TP p stack s₀) (hc : C0 s₀ s)
    (hn : ¬ (arg s₀ 4).toNat < 256) :
    WP isa (.block [.mov .eax (.imm 2)]) s fun s' => LeafEnd s₀ (WB p stack s₀) s' ∧ TopB p s₀ s' := by
  refine wp_movi fun s₁ u₁ => WP.block_nil ⟨⟨?_, ?_, ?_, ?_⟩, fun h' => absurd h' hn, fun _ => ⟨u₁.gpr, ?_⟩⟩
  · rw [u₁.mem, hc.1.mem]; exact Frame.refl _ _
  · rw [u₁.other _ (by decide), hc.1.gpr _ (by decide)]
  · rw [u₁.rd, hc.1.rd]
  · rw [u₁.wr, hc.1.wr]
  · rw [u₁.mem, hc.1.mem]
    exact bytesAt_frame h.p0_frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (h.1.kSig.sub_left h.frame_sub).symm) (by have := h.1.nSig; omega_arith)

/-- A piece of the code that runs under a condition on the entry state,
which both runs satisfy. -/
theorem Piece.cond {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece (fun s₀ => Pre s₀ ∧ φ s₀) Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) B c where
  wp s₀ s h₀ ha := h.wp s₀ s ⟨h₀, ha.2⟩ ha.1
  ct s₀ s₀' h₀ h₀' hp := by
    by_cases hφ : φ s₀ ∧ φ s₀'
    · exact (h.ct s₀ s₀' ⟨h₀, hφ.1⟩ ⟨h₀', hφ.2⟩ hp).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, a'⟩ => hφ ⟨a.2, a'.2⟩


/-! ## The whole function -/

/-- The taint checks of the moves of the sponge's arguments. -/
structure TH (p : Params) : Prop where
  r₁ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (absArgs (.scr Layout.oSkPrf) (.imm p.n) (.imm (p.n * 0))))) (.block [] 1024)).isSome = true
  r₂ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (absArgs (.mem Impl.SlhDsa.X86.Shake.aRnd) (.imm p.n) (.imm (p.n * 1))))) (.block [] 1024)).isSome = true
  r₃ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (absArgs (.scr Impl.SlhDsa.X86.Shake.oHdr) (.imm 2) (.imm (p.n * 2))))) (.block [] 1024)).isSome = true
  r₄ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (sqzArgs (.mem Impl.SlhDsa.X86.Shake.aSig) p.n))) (.block [] 1024)).isSome = true
  d₁ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (absArgs (.mem Impl.SlhDsa.X86.Shake.aSig) (.imm p.n) (.imm (p.n * 0))))) (.block [] 1024)).isSome = true
  d₂ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (absArgs (.scr Layout.oPkSeed) (.imm p.n) (.imm (p.n * 1))))) (.block [] 1024)).isSome = true
  d₃ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (absArgs (.scr Layout.oPkRoot) (.imm p.n) (.imm (p.n * 2))))) (.block [] 1024)).isSome = true
  d₄ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (absArgs (.scr Impl.SlhDsa.X86.Shake.oHdr) (.imm 2) (.imm (p.n * 3))))) (.block [] 1024)).isSome = true
  d₅ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs
    (sqzArgs (.scr Layout.oDigest) p.m))) (.block [] 1024)).isSome = true

/-- What the body leaves, from what the tail leaves. -/
theorem tail_top {p : Params} {stack : Nat} {s₀ s : State} (hP : PF p) (he : Ent p stack s₀)
    (h : Fin p stack s₀ s) : LeafEnd s₀ (WB p stack s₀) s ∧ TopB p s₀ s :=
  ⟨⟨h.ctx.fr, by rw [h.ctx.esp, P0_esp], by rw [h.ctx.rd, pushed_rd], by rw [h.ctx.wr, P0_wr]⟩,
    fun _ => ⟨h.eax, by rw [lm_sig hP h.lm, signInternal_val hP]⟩, fun hn => absurd he.ctx hn⟩

/-- What the proofs of `sign` need of a parameter set and the callees. -/
structure Hyp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (stkF stkX : Nat) : Prop where
  pf : PF p
  fam : p.family = .shake
  tt : TT p
  th : TH p
  nb : NB p
  vF : Verified X86.target (Impl.SlhDsa.X86.Shake.forsCode p f) (forsContract p stkF)
  spF : NoSp (Impl.SlhDsa.X86.Shake.forsCode p f)
  suF : stackUse (Impl.SlhDsa.X86.Shake.forsCode p f) ≤ stkF
  vX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX)
  spX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)
  suX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX
  fpF : noFp (Impl.SlhDsa.X86.Shake.forsCode p f) = true
  fpX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true

section
variable {p : Params} {f : Impl.SlhDsa.X86.Shake.Fns} {stkF stkX stack : Nat}

/-- The body, for `ctx_len < 256`. -/
theorem body_piece (H : Hyp p f stkF stkX) (hF : stkF + 28 ≤ stack) (hX : stkX + 28 ≤ stack) :
    Piece (Ent p stack) (SPub p) (fun s₀ s => Only [.eax] (P0 s₀) s)
      (fun s₀ s => LeafEnd s₀ (WB p stack s₀) s ∧ TopB p s₀ s) (Impl.SlhDsa.X86.Shake.signBody p f) :=
  (Piece.seq ((pro_piece H.pf).mono (fun _ _ _ h => h) fun _ _ _ h => h.ctx H.fam)
    (Piece.seq (hashR_piece H.pf H.fam H.th.r₁ H.th.r₂ H.th.r₃ H.th.r₄)
    (Piece.seq (hashD_piece H.pf H.fam H.th.d₁ H.th.d₂ H.th.d₃ H.th.d₄ H.th.d₅)
      (signTail_piece H.pf H.tt H.vF H.spF H.suF hF H.vX H.spX H.suX hX)))).mono (fun _ _ _ h => h)
    fun _ _ he h => tail_top H.pf he h

end

/-- `signWith body`, in the leaf's frame, from its body's piece for `ctx_len < 256`. -/
theorem signWith_piece {p : Params} {stack : Nat} {body : Prog isa}
    (hb : Piece (Ent p stack) (SPub p) (fun s₀ s => Only [.eax] (P0 s₀) s)
      (fun s₀ s => LeafEnd s₀ (WB p stack s₀) s ∧ TopB p s₀ s) body) (hsp : NoSp body)
    (hfp : noFp body = true) :
    Piece (TP p stack) (SPub p) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (TopB p s₀) s₀ s')
      (Impl.SlhDsa.X86.Shake.signWith body) := by
  have hb := Piece.cond (fun s₀ => (arg s₀ 4).toNat < 256)
    (hb.pre_mono (Pre' := fun s₀ => TP p stack s₀ ∧ (arg s₀ 4).toNat < 256)
      (fun _ h => h.1.ent h.2) fun _ _ _ _ h => h)
  refine Piece.leaf (WB p stack) (NoSp.seq (nospL (by decide)) (NoSp.ite hsp (nospL (by decide)))) (topB_fp hfp)
    (fun s₀ h => ⟨by show 16 ≤ (s₀.gpr .esp).toNat; have := h.1.sp; have := h.2.1; omega_arith,
      by show (s₀.gpr .esp).toNat + 4 ≤ 2 ^ 32; have := h.1.spA; omega_arith⟩)
    (fun s₀ h => h.W) (fun _ _ _ _ hq => hq.esp) ?_
  refine Piece.seq (B := C0) (pieceSse [.esp] (fun s₀ s h e => by subst e; exact cmp_wp h)
    (fun s₀ s₀' s s' _ _ hq e e' r hr => by
      simp only [List.mem_singleton] at hr; subst hr; subst e; subst e'
      rw [P0_esp, P0_esp, E0, E0, hq.esp]) (by taint_decide)) ?_
  refine Piece.ite (fun s₀ => decide ((arg s₀ 4).toNat < 256)) (fun _ _ _ c => c.2)
    (fun _ _ _ _ hq => by rw [hq.args 4 (by decide)])
    (hb.mono (fun _ _ _ ⟨c, e⟩ => ⟨c.1, of_decide_eq_true e⟩) fun _ _ _ h => h)
    (pieceSse [.esp] (fun s₀ s h ⟨c, e⟩ => else_wp h c (of_decide_eq_false e))
      (fun s₀ s₀' s s' _ _ hq c c' r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [c.1.1.gpr _ (by decide), c'.1.1.gpr _ (by decide), P0_esp, P0_esp, E0, E0, hq.esp])
      (by taint_decide))

section
variable {p : Params} {f : Impl.SlhDsa.X86.Shake.Fns} {stkF stkX stack : Nat}

/-- `sign`, in the leaf's frame. -/
theorem sign_piece (H : Hyp p f stkF stkX) (hF : stkF + 28 ≤ stack) (hX : stkX + 28 ≤ stack) :
    Piece (TP p stack) (SPub p) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (TopB p s₀) s₀ s')
      (Impl.SlhDsa.X86.Shake.sign p f) :=
  signWith_piece (body_piece H hF hX) (signBody_nosp H.nb H.spF H.spX) (signBody_fp H.nb H.fpF H.fpX)

end


theorem fmt_some {ctx M : List Byte} (h : ctx.length ≤ 255) :
    formatMessage ctx M = some ([0, BitVec.ofNat 8 ctx.length] ++ ctx ++ M) := by
  simp only [formatMessage, show ¬ ctx.length > 255 by omega_arith, ite_false]
  simp [toByte]

theorem fmt_none {ctx M : List Byte} (h : 255 < ctx.length) : formatMessage ctx M = none := by
  simp only [formatMessage, h, ite_true]

/-- `signWith body` meets `signContract` with `stack` bytes, from its
piece, for a `stack` the precondition can hold with. -/
theorem signWith_verified {p : Params} {body : Prog isa} {stack : Nat}
    (hpc : Piece (TP p stack) (SPub p) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (TopB p s₀) s₀ s')
      (Impl.SlhDsa.X86.Shake.signWith body)) (h64 : 64 ≤ stack)
    (hs : stack ≤ 2 ^ 16) (hsat : ∃ s, (signContract p X86.abi stack).pre s) :
    Verified X86.target (Impl.SlhDsa.X86.Shake.signWith body) (signContract p X86.abi stack) := by
  refine Piece.verified ((hpc.pre_mono
    (fun _ h => ⟨sPre_of (by omega_arith) h, by omega_arith, hs⟩) fun _ _ _ _ h => spub_of h).mono
      (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) hsat
  have hp : TP p stack s₀ := ⟨sPre_of (by omega_arith) h₀, by omega_arith, hs⟩
  obtain ⟨habi, -, -, s, hb, hm, hax⟩ := hq
  refine ⟨habi, ?_⟩
  have hsig : bytesAt s'.mem (SIGA s₀) p.sigLen = bytesAt s.mem (SIGA s₀) p.sigLen :=
    bytesAt_frame hm (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hp.1.kSig.sub_left hp.frame_sub).symm) (by have := hp.1.nSig; omega_arith)
  obtain ⟨k, rfl⟩ : ∃ k, stack = k + 1 := ⟨stack - 1, by omega_arith⟩
  sig_post [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [Proof.Sha3.X86.Shared.setWidth_append32, hax]
  by_cases hc : (arg s₀ 4).toNat < 256
  · rw [fmt_some (by rw [Proof.MlKem.bytesAt_length]; omega_arith), Proof.MlKem.bytesAt_length]
    exact ⟨(hb.1 hc).1, hsig.trans (hb.1 hc).2⟩
  · rw [fmt_none (by rw [Proof.MlKem.bytesAt_length]; omega_arith)]
    exact ⟨(hb.2 hc).1, hsig.trans (hb.2 hc).2⟩

/-- `sign` meets `signContract` with `stack` bytes, for a `stack` the precondition can hold with. -/
theorem sign_verified_of {p : Params} {f : Impl.SlhDsa.X86.Shake.Fns} {stkF stkX stack : Nat}
    (H : Hyp p f stkF stkX) (hF : stkF + 28 ≤ stack) (hX : stkX + 28 ≤ stack) (h64 : 64 ≤ stack)
    (hs : stack ≤ 2 ^ 16) (hsat : ∃ s, (signContract p X86.abi stack).pre s) :
    Verified X86.target (Impl.SlhDsa.X86.Shake.sign p f) (signContract p X86.abi stack) :=
  signWith_verified (sign_piece H hF hX) h64 hs hsat

end VG.Proof.SlhDsa.X86.Sign
