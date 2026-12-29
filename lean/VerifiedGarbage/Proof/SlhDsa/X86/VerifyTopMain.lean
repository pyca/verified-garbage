module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopTail
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopTail
meta import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy

-- separate module: verify's Verified, NoSp and stack use, whose blocks the kernel evaluates; apart from the cleanup's module, whose side conditions the kernel evaluates on the stub's whole code

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): verification, `Verified`

`verify` (`Impl.SlhDsa.X86.Verify.verify`) as pieces (`Piece`): the checks
of `ctx_len` and `sig_len` (`chk1_piece`, `chk2_piece`), 0 if either fails,
and otherwise the body (`body_piece`): the prologue (`VerifyTopPro.lean`),
the digest (`VerifyTopHash.lean`) and the rest (`VerifyTopTail.lean`), in
the leaf's frame (`leaf_piece`). Its result is `slh_verify`'s (`res_spec`,
by `VerifyTopSpec.lean`'s form of `slh_verify_internal`). For any `forsPk`
and `xmssPk` verified against `forsPkContract` and `xmssPkContract` with 64
bytes of stack, `verify` meets `verifyContract` with 92 (`verify_verified`);
it writes `esp` only by frames and calls (`verify_nosp`) and uses at most 92
bytes of stack (`verify_stackUse`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyTop

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd LeafPost)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)

variable {p : Params} {s₀ : State}

/-! ## The result -/

/-- What `verify` returns: whether `ctx_len < 256`, the signature has its
length, and the last root is `PK.root`. -/
def res (p : Params) (s₀ : State) : Bool :=
  decide ((arg s₀ 4).toNat < 256) && decide ((arg s₀ 6).toNat = p.sigLen) && vOk p s₀

theorem PS3.s6 (hP : PS3 p) : VG.Proof.SlhDsa.X86_64.VerifyTop.S6 p := by
  rcases hP with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inr (.inl rfl))))

/-- What the specification's form of `slh_verify_internal` needs of the parameter set. -/
theorem PSV.par (hP : PSV p) : VG.Proof.SlhDsa.X86_64.VerifyTop.VPar p := by
  rcases hP with hP | rfl
  · exact hP.s6.par
  · exact ⟨by decide, .inr rfl, rfl, by unfold VG.Proof.SlhDsa.X86_64.ForsCT.P6; decide, ⟨by decide, .inr rfl,
      by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The digest is `H_msg` of the formatted message. -/
theorem dig_spec (he : Ent p s₀) (hs : (arg s₀ 6).toNat = p.sigLen) :
    hMsg p ((sigB s₀).take p.n) (seedB p s₀) (rootB p s₀)
      (toByte 0 1 ++ toByte (ctxB s₀).length 1 ++ ctxB s₀ ++ msgB s₀) = digOf p s₀ := by
  have hl : (ctxB s₀).length = (arg s₀ 4).toNat := bytesAt_len _ _ _
  have rb : rB p s₀ = (sigB s₀).take p.n := by
    rw [rB, sigB, bytesAt_take' _ _ (by rw [hs]; exact he.ps.sigLe)]
  rw [digOf, rb, hl, toByte1, toByte1]
  rfl

/-- `verify`'s result is `slh_verify`'s. -/
theorem res_spec (he : Ent p s₀) :
    verify p (msgB s₀) (sigB s₀) (ctxB s₀) (pkB p s₀) = res p s₀ := by
  have hl : (ctxB s₀).length = (arg s₀ 4).toNat := bytesAt_len _ _ _
  have hsl : (sigB s₀).length = (arg s₀ 6).toNat := bytesAt_len _ _ _
  unfold verify formatMessage
  by_cases hc : (arg s₀ 4).toNat < 256
  · simp only [gt_iff_lt, show ¬ 255 < (ctxB s₀).length by omega, ↓reduceIte]
    by_cases hs : (arg s₀ 6).toNat = p.sigLen
    · rw [VG.Proof.SlhDsa.X86_64.VerifyTop.verifyInternal_eq (he.ps.par) _ _ _ (by rw [hsl, hs]), chunk0,
        chunk1]
      dsimp only
      rw [dig_spec he hs]
      simp only [res, hc, hs, decide_true, Bool.true_and]
      rfl
    · simp only [verifyInternal, hsl, ne_eq, hs, not_false_eq_true, ite_true, res, decide_false,
        Bool.and_false, Bool.false_and]
  · simp only [gt_iff_lt, show 255 < (ctxB s₀).length by omega, ↓reduceIte]
    simp only [res, hc, decide_false, Bool.false_and]

theorem res_of (h : (arg s₀ 4).toNat < 256 ∧ (arg s₀ 6).toNat = p.sigLen) : res p s₀ = vOk p s₀ := by
  simp [res, h.1, h.2]

/-! ## The pieces -/

/-- The body's end. -/
def Out (p : Params) (s₀ s : State) : Prop := Ctx p s₀ s ∧ s.gpr .eax = if res p s₀ then 1 else 0

theorem body_piece (hP : PS3 p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    {stk : Nat} (hstk : stk ≤ 64)
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk p f) (forsPkContract p stk))
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) ≤ stk)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p stk))
    (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ stk) :
    Piece (BPre p) (VPub p) (fun s₀ s => Ctx p s₀ s) (Out p) (Impl.SlhDsa.X86.Verify.verifyBody p f g) :=
  (Piece.seq (pro_piece hP) (Piece.seq (hash_piece hP) (tail_piece hP.psv (by rw [vstk_shake hP.fam]; omega) hvF
    hspF hsuF hvX hspX hsuX))).mono (fun _ _ _ h => h) fun _ _ h₀ h => ⟨h.1.ctx, by rw [h.2, res_of h₀.2]⟩

/-- `eax ← 0`, when the result is false. -/
theorem zero_piece {A : State → State → Prop} (hA : ∀ s₀ s, Ent p s₀ → A s₀ s → Ctx p s₀ s ∧ res p s₀ = false) :
    Piece (Ent p) (VPub p) A (Out p) (.block [.mov .eax (.imm 0)]) :=
  pieceSse [] (hc := .block [] 1024) (fun s₀ s h₀ h => wp_movi fun t u => WP.block_nil
    ⟨(hA s₀ s h₀ h).1.regs (u.other _ (by decide)) u.rd u.wr u.mem, by rw [u.gpr, (hA s₀ s h₀ h).2]; rfl⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr) (by taint_decide)

theorem esp_regs {s₀ s₀' s s' : State} (hq : VPub p s₀ s₀') (hc : Ctx p s₀ s) (hc' : Ctx p s₀' s') :
    ∀ r ∈ [Reg.esp], s.gpr r = s'.gpr r := by
  intro r hr
  simp only [List.mem_singleton] at hr; subst hr
  rw [hc.sp, hc'.sp, hq.esp]

theorem chk1_piece :
    Piece (Ent p) (VPub p) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => Ctx p s₀ s ∧ s.cf = some (decide ((arg s₀ 4).toNat < 256)))
      (.block [.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .alu .cmp .eax (.imm 256)]) :=
  pieceSse [.esp] (hc := .block [] 1024) (fun s₀ s h₀ e => by
      subst e
      have hc := Ctx.init p s₀
      exact wp_ldarg h₀ hc (i := 4) (by decide) fun t₁ u₁ => wp_cmpi fun t₂ u₂ hcf _ => WP.block_nil
        ⟨(hc.regs (u₁.other _ (by decide)) u₁.rd u₁.wr u₁.mem).regs (congrFun u₂.gpr _) u₂.rd u₂.wr u₂.mem,
          by rw [hcf, u₁.gpr]; rfl⟩)
    (fun _ _ _ _ _ _ hq e e' => by subst e; subst e'; exact esp_regs hq (Ctx.init _ _) (Ctx.init _ _))
    (by taint_decide)

theorem eq_cmp {x : BitVec 32} {n : Nat} (hn : n < 2 ^ 32) :
    (x - BitVec.ofNat 32 n == 0) = decide (x.toNat = n) := by
  by_cases h : x.toNat = n
  · have : x = BitVec.ofNat 32 n := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h
    subst this; simp [h]
  · have hne : x - BitVec.ofNat 32 n ≠ 0 := by
      intro e
      rw [BitVec.sub_eq_iff_eq_add] at e
      have := congrArg BitVec.toNat (e.trans (BitVec.zero_add _))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
      exact h this
    simpa [h] using hne

theorem PSV.sig32 (hP : PSV p) : p.sigLen < 2 ^ 32 := by rcases hP with (rfl | rfl | rfl) | rfl <;> decide

theorem chk2_piece (hP : PSV p) :
    Piece (Ent p) (VPub p)
      (fun s₀ s => (Ctx p s₀ s ∧ s.cf = some (decide ((arg s₀ 4).toNat < 256))) ∧
        decide ((arg s₀ 4).toNat < 256) = true)
      (fun s₀ s => (Ctx p s₀ s ∧ (arg s₀ 4).toNat < 256) ∧ s.zf = some (decide ((arg s₀ 6).toNat = p.sigLen)))
      (.block [.mov .eax (.mem Impl.SlhDsa.X86.Verify.vSigLen),
        .alu .cmp .eax (.imm (BitVec.ofNat 32 p.sigLen))]) := by
  refine pieceSse [.esp] (hc := .block [] 1024) (fun s₀ s h₀ ⟨⟨hc, _⟩, hb⟩ => ?_)
    (fun _ _ _ _ _ _ hq h h' => esp_regs hq h.1.1 h'.1.1) ?_
  · exact wp_ldarg h₀ hc (i := 6) (by decide) fun t₁ u₁ => wp_cmpi fun t₂ u₂ _ hz => WP.block_nil
      ⟨⟨(hc.regs (u₁.other _ (by decide)) u₁.rd u₁.wr u₁.mem).regs (congrFun u₂.gpr _) u₂.rd u₂.wr u₂.mem,
        of_decide_eq_true hb⟩, by rw [hz, u₁.gpr, eq_cmp hP.sig32]⟩
  · rcases hP with (rfl | rfl | rfl) | rfl <;> taint_decide

/-- The code `verify` runs around its body `b`, but the leaf's frame. -/
abbrev innerB (p : Params) (b : Prog isa) : Prog isa :=
  .seq (.block [.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .alu .cmp .eax (.imm 256)])
    (.ite .b
      (.seq (.block [.mov .eax (.mem Impl.SlhDsa.X86.Verify.vSigLen),
          .alu .cmp .eax (.imm (BitVec.ofNat 32 p.sigLen))])
        (.ite .e b (.block [.mov .eax (.imm 0)])))
      (.block [.mov .eax (.imm 0)]))

theorem verifyWith_eq (p : Params) (b : Prog isa) :
    Impl.SlhDsa.X86.Verify.verifyWith p b = Impl.MlKem.X86.leaf (innerB p b) := rfl

/-- The function's code but the leaf's frame, around any body that computes the result. -/
theorem inner_piece {b : Prog isa} (hP : PSV p)
    (hb : Piece (BPre p) (VPub p) (fun s₀ s => Ctx p s₀ s) (Out p) b) :
    Piece (Ent p) (VPub p) (fun s₀ s => s = P0 s₀) (Out p) (innerB p b) := by
  refine Piece.seq chk1_piece (Piece.ite (fun s₀ => decide ((arg s₀ 4).toNat < 256)) (fun _ _ _ h => h.2)
    (fun _ _ _ _ hq => by rw [hq.args 4 (by decide)]) (Piece.seq (chk2_piece hP) ?_)
    (zero_piece fun s₀ _ _ h => ⟨h.1.1, by simp [res, of_decide_eq_false h.2]⟩))
  refine Piece.ite (fun s₀ => decide ((arg s₀ 6).toNat = p.sigLen)) (fun _ _ _ h => h.2)
    (fun _ _ _ _ hq => by rw [hq.args 6 (by decide)]) ?_
    (zero_piece fun s₀ _ _ h => ⟨h.1.1.1, by simp [res, of_decide_eq_false h.2]⟩)
  exact (Piece.cond (fun s₀ => (arg s₀ 4).toNat < 256 ∧ (arg s₀ 6).toNat = p.sigLen) hb).mono
    (fun _ _ _ h => ⟨h.1.1.1, h.1.1.2, of_decide_eq_true h.2⟩) fun _ _ _ h => h

/-! ## `NoSp` and the stack -/

theorem nosp_list {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .esp) = true) :
    NoSp (.block is) :=
  fun i hi => by simpa using List.all_eq_true.mp h i hi

theorem nosp_frame {rs : List Reg} {nm : String} {c : Prog isa} {k : Nat} (hc : NoSp c) :
    NoSp (.frame (.push rs) (.call nm c) (.pop .ecx k)) := fun i hi => by
  simp only [VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hi) | rfl
  · rfl
  · exact hc i hi
  · rfl

theorem set_nosp {d : Reg} (hd : d ≠ .esp) (a : Impl.SlhDsa.X86.Shake.Arg) :
    ∀ i ∈ a.set d, VG.X86.Taint.clobbers i .esp = false := by
  cases a <;> simp only [Impl.SlhDsa.X86.Shake.Arg.set] <;> (try split) <;>
    simp [Impl.SlhDsa.X86.scr, VG.X86.Taint.clobbers, VG.X86.Taint.dst, hd]

theorem setArgs_nosp (as : List (Reg × Impl.SlhDsa.X86.Shake.Arg)) (h : ∀ x ∈ as, x.1 ≠ .esp) :
    NoSp (.block (Impl.SlhDsa.X86.Shake.setArgs as)) := fun i hi => by
  simp only [VG.instrs, Impl.SlhDsa.X86.Shake.setArgs, List.mem_flatMap] at hi
  obtain ⟨⟨d, a⟩, hm, hi⟩ := hi
  exact set_nosp (h _ hm) a i hi

theorem unKs_nosp : NoSp (.block Impl.SlhDsa.X86.Shake.unKs) := NoSp.of_all (by kernel_rfl)

theorem kabs_nosp (a b c : Impl.SlhDsa.X86.Shake.Arg) : NoSp (Impl.SlhDsa.X86.Shake.kabs a b c) :=
  NoSp.seq (NoSp.seq (setArgs_nosp _ (by simp)) (nosp_frame Proof.MlKem.X86.absorb_nosp)) unKs_nosp

theorem kpad_nosp (a : Impl.SlhDsa.X86.Shake.Arg) : NoSp (Impl.SlhDsa.X86.Shake.kpad a) :=
  NoSp.seq (setArgs_nosp _ (by simp)) (NoSp.callWith Proof.MlKem.X86.pad_nosp)

theorem ksqz_nosp (a : Impl.SlhDsa.X86.Shake.Arg) (n : Nat) : NoSp (Impl.SlhDsa.X86.Shake.ksqz a n) :=
  NoSp.seq (NoSp.seq (setArgs_nosp _ (by simp)) (NoSp.callWith Proof.MlKem.X86.squeeze_nosp)) unKs_nosp

theorem kabs_su (a b c : Impl.SlhDsa.X86.Shake.Arg) : stackUse (Impl.SlhDsa.X86.Shake.kabs a b c) = 40 := by
  simp only [Impl.SlhDsa.X86.Shake.kabs, stackUse, frameBytes, Proof.MlKem.X86.absorb_stack, List.length_cons,
    List.length_nil]
  rfl

theorem kpad_su (a : Impl.SlhDsa.X86.Shake.Arg) : stackUse (Impl.SlhDsa.X86.Shake.kpad a) = 36 := by
  simp only [Impl.SlhDsa.X86.Shake.kpad, Impl.MlKem.X86.callWith, stackUse, frameBytes,
    Proof.MlKem.X86.pad_stack, List.length_cons, List.length_nil]
  rfl

theorem ksqz_su (a : Impl.SlhDsa.X86.Shake.Arg) (n : Nat) : stackUse (Impl.SlhDsa.X86.Shake.ksqz a n) = 40 := by
  simp only [Impl.SlhDsa.X86.Shake.ksqz, Impl.MlKem.X86.callWith, stackUse, frameBytes,
    Proof.MlKem.X86.squeeze_stack, List.length_cons, List.length_nil]
  rfl

theorem fold_ok {base : Prog isa} (hb : NoSp base) (hs : stackUse base ≤ 40) :
    ∀ l : List (Impl.SlhDsa.X86.Shake.Arg × Nat),
      NoSp (l.foldr (fun (x, i) c => .seq (Impl.SlhDsa.X86.Shake.kabs x (.imm p.n) (.imm (p.n * i))) c) base) ∧
      stackUse (l.foldr (fun (x, i) c => .seq (Impl.SlhDsa.X86.Shake.kabs x (.imm p.n) (.imm (p.n * i))) c) base) ≤ 40
  | [] => ⟨hb, hs⟩
  | (x, i) :: l => by
    obtain ⟨h₁, h₂⟩ := fold_ok hb hs l
    refine ⟨NoSp.seq (kabs_nosp _ _ _) h₁, ?_⟩
    simp only [List.foldr_cons, stackUse, kabs_su]
    exact Nat.max_le.mpr ⟨Nat.le_refl _, h₂⟩

theorem hash_ok (xs : List Impl.SlhDsa.X86.Shake.Arg) (dst : Impl.SlhDsa.X86.Shake.Arg) (len : Nat) :
    NoSp (Impl.SlhDsa.X86.Shake.hashM' p xs dst len) ∧ stackUse (Impl.SlhDsa.X86.Shake.hashM' p xs dst len) ≤ 40 := by
  have z : NoSp (.block Impl.SlhDsa.X86.Shake.zeroState) := nosp_list (by kernel_rfl)
  obtain ⟨h₁, h₂⟩ := fold_ok (p := p)
    (base := .seq (Impl.SlhDsa.X86.Shake.kabs (.scr Impl.SlhDsa.X86.Shake.oHdr) (.imm 2) (.imm (p.n * xs.length)))
      (.seq (Impl.SlhDsa.X86.Shake.kabs (.mem Impl.SlhDsa.X86.Shake.aCtx) (.mem Impl.SlhDsa.X86.Shake.aCtxLen) .ret)
        (.seq (Impl.SlhDsa.X86.Shake.kabs (.mem Impl.SlhDsa.X86.Shake.aMsg) (.mem Impl.SlhDsa.X86.Shake.aLen) .ret)
          (.seq (Impl.SlhDsa.X86.Shake.kpad .ret) (Impl.SlhDsa.X86.Shake.ksqz dst len)))))
    (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _) (NoSp.seq (kabs_nosp _ _ _)
      (NoSp.seq (kpad_nosp _) (ksqz_nosp _ _)))))
    (by simp only [stackUse, kabs_su, kpad_su, ksqz_su]; decide) xs.zipIdx
  refine ⟨NoSp.seq z h₁, ?_⟩
  dsimp only [Impl.SlhDsa.X86.Shake.hashM', stackUse]
  exact Nat.max_le.mpr ⟨Nat.zero_le _, h₂⟩

theorem fp_list {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .ebp) = true) :
    noFp (.block is) = true :=
  noFp_block h

theorem set_fp {d : Reg} (hd : d ≠ .ebp) (a : Impl.SlhDsa.X86.Shake.Arg) :
    ∀ i ∈ a.set d, VG.X86.Taint.clobbers i .ebp = false := by
  cases a <;> simp only [Impl.SlhDsa.X86.Shake.Arg.set] <;> (try split) <;>
    simp [Impl.SlhDsa.X86.scr, VG.X86.Taint.clobbers, VG.X86.Taint.dst, hd]

theorem setArgs_fp (as : List (Reg × Impl.SlhDsa.X86.Shake.Arg)) (h : ∀ x ∈ as, x.1 ≠ .ebp) :
    noFp (.block (Impl.SlhDsa.X86.Shake.setArgs as)) = true := noFp_of_instrs fun i hi => by
  simp only [VG.instrs, Impl.SlhDsa.X86.Shake.setArgs, List.mem_flatMap] at hi
  obtain ⟨⟨d, a⟩, hm, hi⟩ := hi
  exact set_fp (h _ hm) a i hi

theorem absorb_fp : noFp Impl.Sha3.X86.Stream.absorb = true := by lit_decide
theorem pad_fp : noFp Impl.Sha3.X86.Stream.pad = true := by lit_decide
theorem squeeze_fp : noFp Impl.Sha3.X86.Stream.squeeze = true := by lit_decide

theorem kabs_fp (a b c : Impl.SlhDsa.X86.Shake.Arg) : noFp (Impl.SlhDsa.X86.Shake.kabs a b c) = true :=
  noFp_seq (noFp_seq (setArgs_fp _ (by simp)) (noFp_frame rfl (noFp_call absorb_fp) rfl)) (by kernel_rfl)

theorem kpad_fp (a : Impl.SlhDsa.X86.Shake.Arg) : noFp (Impl.SlhDsa.X86.Shake.kpad a) = true :=
  noFp_seq (setArgs_fp _ (by simp)) (Fp.callWith pad_fp)

theorem ksqz_fp (a : Impl.SlhDsa.X86.Shake.Arg) (n : Nat) : noFp (Impl.SlhDsa.X86.Shake.ksqz a n) = true :=
  noFp_seq (noFp_seq (setArgs_fp _ (by simp)) (Fp.callWith squeeze_fp)) (by kernel_rfl)

theorem fold_fp {base : Prog isa} (hb : noFp base = true) :
    ∀ l : List (Impl.SlhDsa.X86.Shake.Arg × Nat),
      noFp (l.foldr (fun (x, i) c => .seq (Impl.SlhDsa.X86.Shake.kabs x (.imm p.n) (.imm (p.n * i))) c) base) = true
  | [] => hb
  | (_, _) :: l => noFp_seq (kabs_fp _ _ _) (fold_fp hb l)

theorem hash_fp (xs : List Impl.SlhDsa.X86.Shake.Arg) (dst : Impl.SlhDsa.X86.Shake.Arg) (len : Nat) :
    noFp (Impl.SlhDsa.X86.Shake.hashM' p xs dst len) = true :=
  noFp_seq (fp_list (by kernel_rfl)) (fold_fp (p := p) (noFp_seq (kabs_fp _ _ _) (noFp_seq (kabs_fp _ _ _)
    (noFp_seq (kabs_fp _ _ _) (noFp_seq (kpad_fp _) (ksqz_fp _ _))))) xs.zipIdx)

/-- The blocks of `verify`, each of which writes no `esp`. -/
structure Blocks (p : Params) : Prop where
  pro : NoSp (.block (Impl.SlhDsa.X86.Verify.verifyPro p))
  d1 : NoSp (.block (d1I p))
  d3 : NoSp (.block (d3I p))
  l1 : NoSp (.block (l1I p))
  l3 : NoSp (.block (l3I p))
  cmp : NoSp (.block (cmpI p))
  fpPro : noFp (.block (Impl.SlhDsa.X86.Verify.verifyPro p)) = true
  fpD1 : noFp (.block (d1I p)) = true
  fpD3 : noFp (.block (d3I p)) = true
  fpL1 : noFp (.block (l1I p)) = true
  fpL3 : noFp (.block (l3I p)) = true
  fpCmp : noFp (.block (cmpI p)) = true

theorem blocks (hP : PSV p) : Blocks p := by
  rcases hP with (rfl | rfl | rfl) | rfl <;>
    exact ⟨nosp_list (by kernel_rfl), nosp_list (by kernel_rfl), nosp_list (by kernel_rfl),
      nosp_list (by kernel_rfl), nosp_list (by kernel_rfl), nosp_list (by kernel_rfl), by kernel_rfl, by kernel_rfl,
      by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem tail_nosp (hP : PSV p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) :
    NoSp (Impl.SlhDsa.X86.Verify.verifyTail p f g) := by
  have hb := blocks hP
  exact NoSp.seq hb.d1 (NoSp.seq (NoSp.callWith hspF)
    (NoSp.seq hb.d3 (NoSp.seq (NoSp.loop (NoSp.seq hb.l1 (NoSp.seq (NoSp.callWith hspX) hb.l3)))
      (NoSp.seq hb.cmp (NoSp.ite (nosp_list (by kernel_rfl)) (nosp_list (by kernel_rfl)))))))

theorem body_nosp (hP : PS3 p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) :
    NoSp (Impl.SlhDsa.X86.Verify.verifyBody p f g) :=
  NoSp.seq (blocks hP.psv).pro (NoSp.seq (hash_ok _ _ _).1 (tail_nosp hP.psv hspF hspX))

theorem tail_fp (hP : PSV p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hspF : noFp (Impl.SlhDsa.X86.Verify.forsPk p f) = true) (hspX : noFp (Impl.SlhDsa.X86.Verify.xmssPk p f) = true) :
    noFp (Impl.SlhDsa.X86.Verify.verifyTail p f g) = true := by
  have hb := blocks hP
  exact noFp_seq hb.fpD1 (noFp_seq (Fp.callWith hspF)
    (noFp_seq hb.fpD3 (noFp_seq (noFp_loop (noFp_seq hb.fpL1 (noFp_seq (Fp.callWith hspX) hb.fpL3)))
      (noFp_seq hb.fpCmp (noFp_ite (fp_list (by kernel_rfl)) (fp_list (by kernel_rfl)))))))

theorem body_fp (hP : PS3 p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hspF : noFp (Impl.SlhDsa.X86.Verify.forsPk p f) = true) (hspX : noFp (Impl.SlhDsa.X86.Verify.xmssPk p f) = true) :
    noFp (Impl.SlhDsa.X86.Verify.verifyBody p f g) = true :=
  noFp_seq (blocks hP.psv).fpPro (noFp_seq (hash_fp _ _ _) (tail_fp hP.psv hspF hspX))

theorem body_su {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) ≤ 64)
    (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ 64) :
    stackUse (Impl.SlhDsa.X86.Verify.verifyBody p f g) ≤ 76 := by
  have hh := (hash_ok (p := p) [.mem Impl.SlhDsa.X86.Verify.vSig, .scr Layout.oPkSeed, .scr Layout.oPkRoot]
    (.scr Layout.oDigest) p.m).2
  simp only [Impl.SlhDsa.X86.Verify.verifyBody, Impl.SlhDsa.X86.Verify.verifyTail,
    Impl.SlhDsa.X86.Verify.layerBody, Impl.MlKem.X86.callWith, stackUse, frameBytes, List.length_cons,
    List.length_nil, Nat.max_le]
  omega

/-- The code `verify` runs, but the leaf's frame. -/
abbrev inner (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (g : Impl.SlhDsa.X86.Verify.VFns) : Prog isa :=
  .seq (.block [.mov .eax (.mem Impl.SlhDsa.X86.Shake.aCtxLen), .alu .cmp .eax (.imm 256)])
    (.ite .b
      (.seq (.block [.mov .eax (.mem Impl.SlhDsa.X86.Verify.vSigLen),
          .alu .cmp .eax (.imm (BitVec.ofNat 32 p.sigLen))])
        (.ite .e (Impl.SlhDsa.X86.Verify.verifyBody p f g) (.block [.mov .eax (.imm 0)])))
      (.block [.mov .eax (.imm 0)]))

theorem verify_eq (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (g : Impl.SlhDsa.X86.Verify.VFns) :
    Impl.SlhDsa.X86.Verify.verify p f g = Impl.MlKem.X86.leaf (inner p f g) := rfl

theorem innerB_nosp {b : Prog isa} (hb : NoSp b) : NoSp (innerB p b) :=
  NoSp.seq (nosp_list (by kernel_rfl)) (NoSp.ite (NoSp.seq (nosp_list (by kernel_rfl))
    (NoSp.ite hb (nosp_list (by kernel_rfl)))) (nosp_list (by kernel_rfl)))

theorem innerB_fp {b : Prog isa} (hb : noFp b = true) : noFp (innerB p b) = true :=
  noFp_seq (fp_list (by kernel_rfl)) (noFp_ite (noFp_seq (fp_list (by kernel_rfl))
    (noFp_ite hb (fp_list (by kernel_rfl)))) (fp_list (by kernel_rfl)))

theorem inner_nosp (hP : PS3 p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) :
    NoSp (inner p f g) :=
  innerB_nosp (body_nosp hP hspF hspX)

/-- `verifyWith` writes `esp` only by frames, calls and its body. -/
theorem verifyWith_nosp {b : Prog isa} (hb : NoSp b) : NoSp (Impl.SlhDsa.X86.Verify.verifyWith p b) := by
  rw [verifyWith_eq]; exact NoSp.leaf (innerB_nosp hb)

/-- `verify` writes `esp` only by frames and calls. -/
theorem verify_nosp (hP : PS3 p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) :
    NoSp (Impl.SlhDsa.X86.Verify.verify p f g) :=
  verifyWith_nosp (body_nosp hP hspF hspX)

set_option linter.unusedSimpArgs false in
/-- The stack `verify` uses: its frame, and the calls' below it. -/
theorem verify_stackUse {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) ≤ 64)
    (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ 64) :
    stackUse (Impl.SlhDsa.X86.Verify.verify p f g) ≤ 92 := by
  have hb := body_su (g := g) hsuF hsuX
  rw [verify_eq]
  simp only [inner, Impl.MlKem.X86.leaf, Impl.MlKem.X86.saveRegs, stackUse, frameBytes, List.length_cons,
    List.length_nil, Nat.max_le]
  omega

/-! ## `Verified` -/

theorem Ctx.leafEnd {s₀ s : State} (hc : Ctx p s₀ s) : LeafEnd s₀ (W p s₀) s :=
  ⟨hc.fr, by rw [hc.sp, Proof.MlKem.X86.P0_esp], by rw [hc.rd]; exact (pushed_rd _ _).symm,
    by rw [hc.wr, Proof.MlKem.X86.P0_wr]⟩

theorem leaf_piece {b : Prog isa} (hP : PSV p) (hsp : NoSp b) (hfp : noFp b = true)
    (hb : Piece (BPre p) (VPub p) (fun s₀ s => Ctx p s₀ s) (Out p) b) :
    Piece (Ent p) (VPub p) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (Out p s₀) s₀ s')
      (Impl.MlKem.X86.leaf (innerB p b)) :=
  Piece.leaf (W p) (innerB_nosp hsp) (innerB_fp hfp) (fun s₀ h => ⟨by have := h.sp; have := vstk_ge p; show 16 ≤ (s₀.gpr .esp).toNat; omega,
      by have := h.spA; show (s₀.gpr .esp).toNat + 4 ≤ 2 ^ 32; omega⟩)
    (fun _ h => h.wApart) (fun _ _ _ _ hq => hq.esp)
    ((inner_piece hP hb).mono (fun _ _ _ h => h) fun _ _ _ h => ⟨h.1.leafEnd, h⟩)

/-- Memory with the arguments `0x100`, `0`, `0`, `0`, `0`, `0`, `0` and
`0x10000` at `0x5004`. -/
def satMem : Mem := fun a => if a = 0x5005 then 1 else if a = 0x5022 then 1 else 0

/-- A state satisfying the precondition. -/
def vSat (p : Params) : State :=
  Proof.MlKem.X86.satState satMem [⟨0x100, p.pkLen⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
    [⟨0x10000, scratchWords * 8⟩, ⟨0x5004, 32⟩]

theorem sat (hP : PSV p) : ∃ s, (verifyContract p X86.abi (vstk p)).pre s := by
  refine ⟨vSat p, ?_⟩
  rcases hP with (rfl | rfl | rfl) | rfl <;>
    sig_sat_check [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, vSat,
      Proof.MlKem.X86.satState, satMem, vstk]

/-- `verifyWith` around any body that computes the result meets
`verifyContract` with `vstk p` bytes of stack. -/
theorem verifyWith_verified {b : Prog isa} (hP : PSV p) (hsp : NoSp b) (hfp : noFp b = true)
    (hb : Piece (BPre p) (VPub p) (fun s₀ s => Ctx p s₀ s) (Out p) b) :
    Verified X86.target (Impl.SlhDsa.X86.Verify.verifyWith p b) (verifyContract p X86.abi (vstk p)) := by
  rw [verifyWith_eq]
  have h92 := vstk_ge p
  refine Piece.verified (((leaf_piece hP hsp hfp hb).pre_mono
    (fun _ h => ⟨vPre_of (by omega) h, hP⟩) fun _ _ _ _ h => vpub_of h).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ hq => ?_) (sat hP)
  have he : Ent p s₀ := ⟨vPre_of (by omega) h₀, hP⟩
  obtain ⟨habi, -, -, s, ⟨-, hr⟩, -, heax⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [heax, hr]
  have e := res_spec he
  simp only [msgB, sigB, ctxB, pkB] at e
  rw [e]
  exact BitVec.setWidth_append_eq_right

/-- `vg_slhdsa_shake_*_verify` for SHAKE-128s, SHAKE-128f and SHAKE-256s,
for any `forsPk` and `xmssPk` verified against `forsPkContract` and
`xmssPkContract` with 64 bytes of stack, meets `verifyContract` with 92. -/
theorem verify_verified (hP : PS3 p) {f : Impl.SlhDsa.X86.Shake.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}
    {stk : Nat} (hstk : stk ≤ 64)
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk p f) (forsPkContract p stk))
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) ≤ stk)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p stk))
    (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ stk)
    (hfpF : noFp (Impl.SlhDsa.X86.Verify.forsPk p f) = true) (hfpX : noFp (Impl.SlhDsa.X86.Verify.xmssPk p f) = true) :
    Verified X86.target (Impl.SlhDsa.X86.Verify.verify p f g) (verifyContract p X86.abi 92) := by
  rw [← vstk_shake hP.fam]
  exact verifyWith_verified hP.psv (body_nosp hP hspF hspX) (body_fp hP hfpF hfpX) (body_piece hP hstk hvF hspF hsuF hvX hspX hsuX)

end VG.Proof.SlhDsa.X86.VerifyTop
