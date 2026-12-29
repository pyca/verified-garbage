module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkForsGroup
public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkForsIdx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `forsPk`: `Verified`

`forsPk` (`Impl/SlhDsa/X86/Verify.lean`) computes `fors_pkFromSig`
(Algorithm 17): the indices, the groups of trees, the FORS public key, `T_k`
of the roots (`pkFors_piece`), within its leaf's frame (`forsPk_piece`).
`T_k` is by `thash1` (lane 0 alone). It never writes `esp` itself
(`forsPk_nosp`), its calls take `36` bytes and the most of `thash4`'s and
`thash1`'s below its stack pointer (`forsPk_stackUse`), and it is
`Verified` for the stack `stk4 + 36` (`forsPk_verified`).
-/

-- separate module: `forsPk`'s own result, which `xmssPk`'s proof reuses lemmas of without rebuilding with it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR retR LeafEnd LeafPost)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords mulN)
open VG.Proof.SlhDsa (adrsOf path)

/-! ## `T_k` of the roots -/

def pkFields (p : Params) : List Instr :=
  setField .ebx (Layout.laneB 0 + p.n + 16) 4 ++
    (setFieldM .ebx (Layout.laneB 0 + p.n + 20) .esp (20 + 4 * 1) ++
    (setField .ebx (Layout.laneB 0 + p.n + 24) 0 ++ setField .ebx (Layout.laneB 0 + p.n + 28) 0))

def pkCopy (p : Params) : List Instr := copyWords .ebx Layout.oMsg .ebx (Layout.laneB 0 + (p.n + 32)) (p.n / 4)

theorem pkFors_eq (p : Params) (name : String) (t : Prog isa) :
    Impl.SlhDsa.X86.Fors.pkFors (Impl.SlhDsa.X86.Shake.layout p) p.k name t =
      .seq (.block (pkFields p)) (.seq (Impl.SlhDsa.X86.thashCall name t Layout.oB Layout.strideB
        (p.n + 32 + p.k * p.n)) (.block (pkCopy p))) := rfl

theorem pkFields_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx, .esp]) (.block (pkFields p)) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem copy_ebx_ebx1 (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx])
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .ebx d₁)), .store (Impl.MlKem.X86.at_ .ebx d₂) .eax] = some (τr [.ebx]) := by
  kernel_rfl

theorem copy_ebx_ebx1_x (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx])
      [.movdquLoad .xmm1 (Impl.MlKem.X86.at_ .ebx d₁), .movdquStore (Impl.MlKem.X86.at_ .ebx d₂) .xmm1] = some (τr [.ebx]) := by
  kernel_rfl

theorem pkCopy_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (pkCopy p)) (.block [] 1)).isSome = true := by
  rw [check_block, pkCopy, ← List.append_nil (copyWords _ _ _ _ _)]
  exact congrArg Option.isSome (checkBlock_copy copy_ebx_ebx1 copy_ebx_ebx1_x _ _ _ [])

/-- The fields of lane 0 of `B`: `FORS_ROOTS`, the key pair, two zero words. -/
theorem pkFields_ok {p : Params} {stk4 SL : Nat} (hp : FP p) {s₀ s : State} (h : Base p stk4 SL s₀)
    (hb : Body p stk4 s₀ s) :
    WP isa (.block (pkFields p)) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 4 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte 0 4 ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneB 0 + p.n + 16 ∨ Layout.laneB 0 + p.n + 16 + 16 ≤ x))) := by
  have hn := hp.n32
  have eB := laneB_eq 0
  simp only [pkFields]
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) (by decide)
    (addr_ebx h hb (by omega)) (inS h hb (by omega)) fun s₁ f₁ => ?_
  have b₁ : Body p stk4 s₀ s₁ := hb.write f₁.rd f₁.wr (f₁.gpr _ (by decide)) (f₁.gpr _ (by decide)) f₁.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega)
  refine setFieldM_ok (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 20))
    (addr_ebx h b₁ (by omega)) (inS h b₁ (by omega)) (by rw [addr_arg b₁]; exact inArg h b₁ (by decide))
    fun s₂ f₂ => ?_
  rw [addr_arg b₁, h.keepArg hn b₁ (by decide)] at f₂
  have b₂ : Body p stk4 s₀ s₂ := b₁.write f₂.rd f₂.wr (f₂.gpr _ (by decide)) (f₂.gpr _ (by decide)) f₂.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega)
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 24)) (by decide)
    (addr_ebx h b₂ (by omega)) (inS h b₂ (by omega)) fun s₃ f₃ => ?_
  have b₃ : Body p stk4 s₀ s₃ := b₂.write f₃.rd f₃.wr (f₃.gpr _ (by decide)) (f₃.gpr _ (by decide)) f₃.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega)
  have h := setField_ok (s := s₃) (is := []) (Q := fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 4 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte 0 4 ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneB 0 + p.n + 16 ∨ Layout.laneB 0 + p.n + 16 + 16 ≤ x)))
    (by decide) (a := at' (scrA s₀) (Layout.laneB 0 + p.n + 28)) (v := 0) (d := Layout.laneB 0 + p.n + 28) (by decide)
    (addr_ebx h b₃ (by omega)) (inS h b₃ (by omega)) fun s₄ f₄ => WP.block_nil ?_
  · rwa [List.append_nil] at h
  have a₁ := agree_frame1 f₁.frame (by omega)
  have a₂ := agree_frame1 f₂.frame (by omega)
  have a₃ := agree_frame1 f₃.frame (by omega)
  have a₄ := agree_frame1 f₄.frame (by omega)
  refine ⟨b₃.write f₄.rd f₄.wr (f₄.gpr _ (by decide)) (f₄.gpr _ (by decide)) f₄.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by omega) (by rw [strideB_eq]; omega), ?_,
    (((a₁.trans a₂).trans a₃).trans a₄).mono fun x ⟨hx, h'⟩ => ⟨⟨⟨⟨hx, by omega⟩, hx, by omega⟩, hx, by omega⟩, hx,
      by omega⟩⟩
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_add, bytesAt_add, bytesAt_add]
  simp only [at', ofNat_add']
  rw [show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega,
    show Layout.laneB 0 + p.n + 20 + 4 = Layout.laneB 0 + p.n + 24 by omega,
    show Layout.laneB 0 + p.n + 24 + 4 = Layout.laneB 0 + p.n + 28 by omega]
  have g₁ := (((a₂.trans a₃).trans a₄).bytes (o := Layout.laneB 0 + p.n + 16) (l := 4) fun i hi => by omega)
  have g₂ := ((a₃.trans a₄).bytes (o := Layout.laneB 0 + p.n + 20) (l := 4) fun i hi => by omega)
  have g₃ := (a₄.bytes (o := Layout.laneB 0 + p.n + 24) (l := 4) fun i hi => by omega)
  simp only [at'] at g₁ g₂ g₃
  have e₄ := f₄.bytes; have e₃ := f₃.bytes; have e₂ := f₂.bytes; have e₁ := f₁.bytes
  simp only [at'] at e₁ e₂ e₃ e₄
  rw [g₁, g₂, g₃, e₁, e₂, e₃, e₄]
  simp only [List.append_assoc, kpN]


theorem bytesAt_chunks (m : Mem) (S : Addr) (o n : Nat) :
    ∀ k, bytesAt m (at' S o) (k * n) = (List.range k).flatMap fun t => bytesAt m (at' S (o + t * n)) n
  | 0 => by simp [bytesAt]
  | k + 1 => by
    rw [Nat.succ_mul, bytesAt_add, bytesAt_chunks m S o n k, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, at', ofNat_add']

/-- The FORS public key, from the roots. -/
theorem pk_eq {p : Params} (hp : FP p) (s₀ : State) :
    T p (pkS p s₀) (a16S p s₀ ++ (toByte 4 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte 0 4))
      ((List.range p.k).flatMap fun t => nodeF p s₀ t p.a) =
    forsPkFromSig p (sigF p s₀) (mdOf p s₀) (pkS p s₀) (forsAdrs (a16S p s₀) (kpN s₀)) := by
  have hk : p.k * 2 ^ p.a ≤ 2 ^ 32 := Nat.le_trans (k2a hp) (by decide)
  rw [Proof.SlhDsa.forsPkFromSig_eq p (a16S_length p s₀) (show kpN s₀ < 2 ^ 32 from (arg s₀ 1).isLt) hk]
  simp only [adrsOf, List.append_assoc]
  rfl

theorem pkFors_piece {p : Params} {stk4 : Nat} (hp : FP p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (ht1 : T4 p stk4 f.t1 1) :
    Piece (FPre p stk4) (FPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ GOk p s₀ s.mem (nGroups p))
      (fun s₀ s => Body p stk4 s₀ s ∧ bytesAt s.mem (at' (scrA s₀) Layout.oMsg) p.n =
        forsPkFromSig p (sigF p s₀) (mdOf p s₀) (pkS p s₀) (forsAdrs (a16S p s₀) (kpN s₀)))
      (Impl.SlhDsa.X86.Fors.pkFors (Impl.SlhDsa.X86.Shake.layout p) p.k f.t1name f.t1) := by
  have hn := hp.n32; have hk := hp.k
  have hkn : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul hk hn
  have hG : min (4 * nGroups p) p.k = p.k := by simp only [nGroups]; omega
  rw [pkFors_eq]
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ (RootsOk p s₀ s.mem p.k ∧
      bytesAt s.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 4 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte 0 4))
    (pieceSse [.ebx, .esp] (fun s₀ s h₀ ⟨hb, _, _, hro⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ag_ebx hpb hb hb'
        · exact ag_esp hpb hb hb') (pkFields_taint p)) ?_
  · rw [hG] at hro
    refine (pkFields_ok hp h₀.base hb).mono fun s' ⟨hb', hf, ha⟩ => ⟨hb', fun t ht => ?_, hf⟩
    have : (t + 1) * p.n ≤ p.k * p.n := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at this
    rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact hro t ht
  have hgeo : Geo (famOf p) p.n Layout.oB Layout.strideB (p.n + 32 + p.k * p.n) := by
    refine ⟨by decide, by decide, by rw [strideB_eq]; omega, by omega, ?_, by rw [strideB_eq]; omega, hp.fam.lenK⟩
    rcases hp.n with e | e <;> rw [e] <;> omega
  refine Piece.seq (thash_piece ht1.v ht1.sp ht1.su hn (.inr ⟨rfl, rfl⟩) hgeo (fun s₀ h₀ => h₀.base)
    (fun _ _ h₀ h₀' hpb => fpub_regs h₀ h₀' hpb) (fun s₀ m => RootsOk p s₀ m p.k ∧
      bytesAt m (at' (scrA s₀) (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 4 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte 0 4)) ?_
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, m, ⟨hro, hf⟩, he, _, ho⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact ag_ebx hpb hb hb') (pkCopy_taint p)
  have h := h₀.base
  refine WP.mono (copyWords_ok (t := .ebx) (src := .ebx) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) Layout.oMsg) (S := at' (scrA s₀) (Layout.laneB 0 + (p.n + 32)))
    (fun j hj => by rw [addr_ebx h hb (by lo), at', at', ofNat_add'])
    (fun j hj => by rw [addr_ebx h hb (by lo), at', at', ofNat_add'])
    (by exact inS h hb (by lo))
    (by exact inS' h hb (by lo))
    (Offset.disjoint _ (by lo) (by lo) (by lo)) (by omega)) fun s' c => ?_
  rw [n4 hp] at c
  refine ⟨hb.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact sub_msg _ (Nat.le_refl _) (by omega), ?_⟩
  have e := ho 0 (by decide)
  rw [show p.n + 32 + p.k * p.n = p.n + 32 + p.k * p.n from rfl,
    lane_msg he (.inr ⟨rfl, rfl⟩) (by decide)
      (f16 := toByte 4 4 ++ toByte (kpN s₀) 4 ++ toByte 0 4 ++ toByte 0 4)
      (M := (List.range p.k).flatMap fun t => nodeF p s₀ t p.a)
      (by rw [← laneB_oB]; exact hf)
      (by rw [← laneB_oB, bytesAt_chunks]; exact Proof.SlhDsa.flatMap_range_congr fun t ht => hro t ht),
    hp.fam.tw.T _ _ _ (pkS_length _ _) (by simp [a16S_length, toByte]), pk_eq hp s₀] at e
  rw [c.bytes, ← e, ← laneB_oB, show Layout.laneB 0 + (p.n + 32) = Layout.laneB 0 + p.n + 32 by omega]


/-! ## `forsPk` -/

theorem forsPk_eq (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) :
    Impl.SlhDsa.X86.Verify.forsPk p f = Impl.MlKem.X86.leaf (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k ++
      ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr)))
      (.seq (.loop (Impl.SlhDsa.X86.Verify.forsGroup p f) .b)
        (Impl.SlhDsa.X86.Fors.pkFors (Impl.SlhDsa.X86.Shake.layout p) p.k f.t1name f.t1))) := rfl

/-- The FORS public key `forsPk` computes. -/
abbrev fpkV (p : Params) (s₀ : State) : List Byte :=
  forsPkFromSig p (sigF p s₀) (mdOf p s₀) (pkS p s₀) (forsAdrs (a16S p s₀) (kpN s₀))

theorem forsPk_piece {p : Params} {stk4 : Nat} (hp : FP p) {f : Impl.SlhDsa.X86.Shake.Fns} (ht4 : T4 p stk4 f.t4)
    (ht1 : T4 p stk4 f.t1 1)
    (hsp : NoSp (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k ++
      ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr)))
      (.seq (.loop (Impl.SlhDsa.X86.Verify.forsGroup p f) .b)
        (Impl.SlhDsa.X86.Fors.pkFors (Impl.SlhDsa.X86.Shake.layout p) p.k f.t1name f.t1))))
    (hfp : noFp (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k ++
      ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr)))
      (.seq (.loop (Impl.SlhDsa.X86.Verify.forsGroup p f) .b)
        (Impl.SlhDsa.X86.Fors.pkFors (Impl.SlhDsa.X86.Shake.layout p) p.k f.t1name f.t1))) = true) :
    Piece (FPre p stk4) (FPub p stk4) (fun s₀ s => s = s₀)
      (fun s₀ s' => LeafPost (fun s => Body p stk4 s₀ s ∧ bytesAt s.mem (at' (scrA s₀) Layout.oMsg) p.n = fpkV p s₀)
        s₀ s')
      (Impl.SlhDsa.X86.Verify.forsPk p f) := by
  have hk := hp.k1
  rw [forsPk_eq]
  refine Piece.leaf (W p stk4) hsp hfp (fun s₀ h₀ => h₀.base.hE) (fun s₀ h₀ => h₀.base.leafW hp.n32)
    (fun _ _ _ _ hpb => by simp only [E0, hpb.2.1]) ?_
  refine Piece.seq (fpro_piece hp) (Piece.seq (Piece.loop (fun g s₀ s => Body p stk4 s₀ s ∧ GOk p s₀ s.mem g)
    (N := nGroups p) (by simp only [nGroups]; omega)
    fun g hg => forsGroup_piece hp ht4 g (by simp only [nGroups] at hg; omega)) ?_)
  exact (pkFors_piece hp ht1).mono (fun _ _ _ h => h) fun s₀ s _ ⟨hb, hv⟩ =>
    ⟨⟨hb.frame, by rw [hb.esp, Proof.MlKem.X86.P0_esp], by rw [hb.rd, pushed_rd], by rw [hb.wr, Proof.MlKem.X86.P0_wr]⟩, hb, hv⟩

/-! ## No write of `esp`, and the stack -/

theorem nosp_all {l : List Instr} (h : l.all (fun i => !Taint.clobbers i .esp) = true) : NoSp (.block l) :=
  fun i hi => by
    have := List.all_eq_true.mp h i hi
    simpa using this

theorem fp_all {l : List Instr} (h : l.all (fun i => !Taint.clobbers i .ebp) = true) : noFp (.block l) = true :=
  noFp_of_instrs fun i hi => by
    have := List.all_eq_true.mp h i hi
    simpa using this

theorem all_copy (t : Reg) (d₂ : Nat) (sr : Reg) (d₁ w : Nat) :
    (copyWords t d₂ sr d₁ w).all (fun i => !Taint.clobbers i .esp) = true := by
  rw [Copy.copyWords_split, List.all_append, List.all_flatMap, List.all_flatMap]
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun _ _ => rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem all_copyB (t : Reg) (d₂ : Nat) (sr : Reg) (d₁ w : Nat) :
    (copyWords t d₂ sr d₁ w).all (fun i => !Taint.clobbers i .ebp) = true := by
  rw [Copy.copyWords_split, List.all_append, List.all_flatMap, List.all_flatMap]
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun _ _ => rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem treeOf_nosp (p : Params) (k' : Nat) : NoSp (Impl.SlhDsa.X86.Verify.treeOf p k') :=
  NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (NoSp.ite (nosp_all (by kernel_rfl)) (nosp_all (by kernel_rfl)))
    (nosp_all (by kernel_rfl)))

theorem treeOf_fp (p : Params) (k' : Nat) : noFp (Impl.SlhDsa.X86.Verify.treeOf p k') = true :=
  noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (noFp_ite (fp_all (by kernel_rfl)) (fp_all (by kernel_rfl)))
    (fp_all (by kernel_rfl)))

theorem forsGroup_nosp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : NoSp f.t4) :
    NoSp (Impl.SlhDsa.X86.Verify.forsGroup p f) := by
  have hl : ∀ k', NoSp (Impl.SlhDsa.X86.Verify.leafLane p k') := fun k' => by
    rw [leafLane_eq]
    refine NoSp.seq (treeOf_nosp p k') (nosp_all ?_)
    have e : leafBody p k' = ([.mov .eax (.reg .ecx), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx),
        .mov .edx (.mem (Impl.MlKem.X86.at_ .eax Layout.oFidx)), .mov .eax (.reg .ecx),
        .imul3 .eax .eax (BitVec.ofNat 32 (2 ^ p.a)), .alu .add .edx (.reg .eax),
        .store (Impl.SlhDsa.X86.Fors.var (2 + k')) .edx] ++
      (setField .ebx (Layout.laneA k' + p.n + 16) 3 ++
      (setFieldM .ebx (Layout.laneA k' + p.n + 20) .esp (20 + 4 * 1) ++
      (setField .ebx (Layout.laneA k' + p.n + 24) 0 ++
      setFieldR .ebx (Layout.laneA k' + p.n + 28) .edx)))) ++
      copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4) := by simp only [leafBody, List.append_assoc]
    rw [e, List.all_append, all_copy, Bool.and_true]
    rfl
  have hu : ∀ k', NoSp (Impl.SlhDsa.X86.Verify.forsUpLane p k') := fun k' => by
    rw [forsUpLane_eq]
    refine NoSp.seq (treeOf_nosp p k') (NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (NoSp.ite
      (nosp_all (by rw [upC1, all_copy])) (nosp_all (by rw [upC2, List.all_append, all_copy, all_copy]; rfl)))
      (nosp_all (by kernel_rfl))))
  have hr : ∀ k', NoSp (Impl.SlhDsa.X86.Verify.rootOut p k') := fun k' => by
    rw [rootOut_eq]
    refine NoSp.seq (treeOf_nosp p k') (nosp_all ?_)
    have e : rootBody p k' = ([.mov .edx (.reg .ecx)] ++ (mulN p.n .edx ++ [.alu .add .edx (.reg .ebx)])) ++
        copyWords .edx (Layout.laneB 0 + (p.n + 32)) .ebx (Layout.laneA k' + (p.n + 32)) (p.n / 4) := by
      simp only [rootBody, List.append_assoc]
    rw [e, List.all_append, all_copy, Bool.and_true]
    rfl
  have ht := thashCall_nosp (name := f.t4name) (t4 := f.t4)
  exact NoSp.seq (NoSp.seq (hl 0) (NoSp.seq (hl 1) (NoSp.seq (hl 2) (NoSp.seq (hl 3) (ht _ _ _ hsp)))))
    (NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (NoSp.loop (NoSp.seq (hu 0) (NoSp.seq (hu 1) (NoSp.seq (hu 2)
      (NoSp.seq (hu 3) (NoSp.seq (ht _ _ _ hsp) (nosp_all (by kernel_rfl))))))))
      (NoSp.seq (hr 0) (NoSp.seq (hr 1) (NoSp.seq (hr 2) (NoSp.seq (hr 3) (nosp_all (by kernel_rfl))))))))

theorem forsGroup_fp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : noFp f.t4 = true) :
    noFp (Impl.SlhDsa.X86.Verify.forsGroup p f) = true := by
  have hl : ∀ k', noFp (Impl.SlhDsa.X86.Verify.leafLane p k') = true := fun k' => by
    rw [leafLane_eq]
    refine noFp_seq (treeOf_fp p k') (fp_all ?_)
    have e : leafBody p k' = ([.mov .eax (.reg .ecx), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx),
        .mov .edx (.mem (Impl.MlKem.X86.at_ .eax Layout.oFidx)), .mov .eax (.reg .ecx),
        .imul3 .eax .eax (BitVec.ofNat 32 (2 ^ p.a)), .alu .add .edx (.reg .eax),
        .store (Impl.SlhDsa.X86.Fors.var (2 + k')) .edx] ++
      (setField .ebx (Layout.laneA k' + p.n + 16) 3 ++
      (setFieldM .ebx (Layout.laneA k' + p.n + 20) .esp (20 + 4 * 1) ++
      (setField .ebx (Layout.laneA k' + p.n + 24) 0 ++
      setFieldR .ebx (Layout.laneA k' + p.n + 28) .edx)))) ++
      copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4) := by simp only [leafBody, List.append_assoc]
    rw [e, List.all_append, all_copyB, Bool.and_true]
    rfl
  have hu : ∀ k', noFp (Impl.SlhDsa.X86.Verify.forsUpLane p k') = true := fun k' => by
    rw [forsUpLane_eq]
    refine noFp_seq (treeOf_fp p k') (noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (noFp_ite
      (fp_all (by rw [upC1, all_copyB])) (fp_all (by rw [upC2, List.all_append, all_copyB, all_copyB]; rfl)))
      (fp_all (by kernel_rfl))))
  have hr : ∀ k', noFp (Impl.SlhDsa.X86.Verify.rootOut p k') = true := fun k' => by
    rw [rootOut_eq]
    refine noFp_seq (treeOf_fp p k') (fp_all ?_)
    have e : rootBody p k' = ([.mov .edx (.reg .ecx)] ++ (mulN p.n .edx ++ [.alu .add .edx (.reg .ebx)])) ++
        copyWords .edx (Layout.laneB 0 + (p.n + 32)) .ebx (Layout.laneA k' + (p.n + 32)) (p.n / 4) := by
      simp only [rootBody, List.append_assoc]
    rw [e, List.all_append, all_copyB, Bool.and_true]
    rfl
  have ht := thashCall_fp (name := f.t4name) (t4 := f.t4)
  exact noFp_seq (noFp_seq (hl 0) (noFp_seq (hl 1) (noFp_seq (hl 2) (noFp_seq (hl 3) (ht _ _ _ hsp)))))
    (noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (noFp_loop (noFp_seq (hu 0) (noFp_seq (hu 1) (noFp_seq (hu 2)
      (noFp_seq (hu 3) (noFp_seq (ht _ _ _ hsp) (fp_all (by kernel_rfl))))))))
      (noFp_seq (hr 0) (noFp_seq (hr 1) (noFp_seq (hr 2) (noFp_seq (hr 3) (fp_all (by kernel_rfl))))))))

theorem forsPk_body_nosp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : NoSp f.t4) (hsp1 : NoSp f.t1) :
    NoSp (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k ++
      ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr)))
      (.seq (.loop (Impl.SlhDsa.X86.Verify.forsGroup p f) .b)
        (Impl.SlhDsa.X86.Fors.pkFors (Impl.SlhDsa.X86.Shake.layout p) p.k f.t1name f.t1))) := by
  refine NoSp.seq (nosp_all ?_) (NoSp.seq (NoSp.loop (forsGroup_nosp p f hsp)) ?_)
  · have hi : ((List.range p.k).all fun a => (Impl.SlhDsa.X86.Fors.index p.a a).all fun i =>
        !Taint.clobbers i .esp) = true := List.all_eq_true.mpr fun _ _ => rfl
    rw [Impl.SlhDsa.X86.Fors.indices, List.all_append, List.all_append, List.all_flatMap, hi]
    rfl
  · rw [pkFors_eq]
    exact NoSp.seq (nosp_all (by kernel_rfl)) (NoSp.seq (thashCall_nosp _ _ _ hsp1) (nosp_all (all_copy _ _ _ _ _)))

theorem forsPk_body_fp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : noFp f.t4 = true) (hsp1 : noFp f.t1 = true) :
    noFp (.seq (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k ++
      ([.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 0) .eax] : List Instr)))
      (.seq (.loop (Impl.SlhDsa.X86.Verify.forsGroup p f) .b)
        (Impl.SlhDsa.X86.Fors.pkFors (Impl.SlhDsa.X86.Shake.layout p) p.k f.t1name f.t1))) = true := by
  refine noFp_seq (fp_all ?_) (noFp_seq (noFp_loop (forsGroup_fp p f hsp)) ?_)
  · have hi : ((List.range p.k).all fun a => (Impl.SlhDsa.X86.Fors.index p.a a).all fun i =>
        !Taint.clobbers i .ebp) = true := List.all_eq_true.mpr fun _ _ => rfl
    rw [Impl.SlhDsa.X86.Fors.indices, List.all_append, List.all_append, List.all_flatMap, hi]
    rfl
  · rw [pkFors_eq]
    exact noFp_seq (fp_all (by kernel_rfl)) (noFp_seq (thashCall_fp _ _ _ hsp1) (fp_all (all_copyB _ _ _ _ _)))

theorem forsPk_nosp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : NoSp f.t4) (hsp1 : NoSp f.t1) :
    NoSp (Impl.SlhDsa.X86.Verify.forsPk p f) := by
  rw [forsPk_eq]; exact NoSp.leaf (forsPk_body_nosp p f hsp hsp1)

theorem forsPk_fp (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) (hsp : noFp f.t4 = true) (hsp1 : noFp f.t1 = true) :
    noFp (Impl.SlhDsa.X86.Verify.forsPk p f) = true := by
  rw [forsPk_eq]; exact Fp.leaf (forsPk_body_fp p f hsp hsp1)


theorem thashCall_su (name : String) (t4 : Prog isa) (o st len : Nat) :
    stackUse (Impl.SlhDsa.X86.thashCall name t4 o st len) = stackUse t4 + 20 := by
  simp only [Impl.SlhDsa.X86.thashCall, Impl.MlKem.X86.callWith, stackUse, frameBytes, List.length_cons,
    List.length_nil, Nat.zero_max, Nat.zero_add, Nat.add_assoc]

theorem forsPk_stackUse (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) :
    stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) = max (stackUse f.t4) (stackUse f.t1) + 36 := by
  simp only [Impl.SlhDsa.X86.Verify.forsPk, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Verify.forsGroup,
    Impl.SlhDsa.X86.Verify.forsLeaves, Impl.SlhDsa.X86.Verify.leafLane, Impl.SlhDsa.X86.Verify.treeOf,
    Impl.SlhDsa.X86.Verify.forsUp, Impl.SlhDsa.X86.Verify.forsUpLane, Impl.SlhDsa.X86.Verify.rootOut,
    Impl.SlhDsa.X86.Fors.pkFors, thashCall_su, stackUse, frameBytes, Impl.MlKem.X86.saveRegs, List.length_cons,
    List.length_nil, Nat.zero_max, Nat.max_zero, Nat.max_self, Nat.add_assoc, Nat.add_max_add_right, Nat.reduceAdd, Nat.reduceMul, Nat.zero_add]


/-! ## `Verified` -/

theorem forsSigLen_le {p : Params} (hp : FP p) : p.forsSigLen ≤ 16800 :=
  Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hp.k (show 1 + p.a ≤ 15 by have := hp.a; omega)) hp.n32)
    (by decide)

/-- `forsPk` meets its contract, for the stack `thash4`'s and 36 bytes. -/
theorem forsPk_verified {p : Params} (hp : FP p) (hf : Proof.SlhDsa.Fam7 p) {stk4 : Nat} (hs : stk4 ≤ 4096)
    {f : Impl.SlhDsa.X86.Shake.Fns} (ht4 : T4 p stk4 f.t4) (ht1 : T4 p stk4 f.t1 1) :
    Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk p f) (forsPkContract p (stk4 + 36)) := by
  refine Piece.verified ((forsPk_piece hp ht4 ht1 (forsPk_body_nosp p f ht4.sp ht1.sp) (forsPk_body_fp p f ht4.fp ht1.fp)).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ hl => ?_) ⟨vsat p.forsSigLen, vsat_regions hs (forsSigLen_le hp), _, _, vsat_env hf hp.n32 _⟩
  obtain ⟨habi, henv, hv, fr⟩ := h₀.base.post hp.n32 hl
  refine ⟨habi, fun pk a16 he => ⟨henv pk a16 he, ?_, fr⟩⟩
  have e₁ : pkS p s₀ = pk := he.seedA 0 (by decide)
  have e₂ : a16S p s₀ = a16 := he.adrsA 0 (by decide)
  rw [hv, ← e₁, ← e₂]; rfl

end VG.Proof.SlhDsa.X86.VerifyPk
